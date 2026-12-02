import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127577__k13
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
def w0 : Nat := 0x55505550
def w1 : Nat := 0xaaaaaaaa
def w2 : Nat := 0xfafafafa
def w3 : Nat := 0xff00ff00
def w4 : Nat := 0x545400005454
def w5 : Nat := 0xaaaa0000aaaa
def w6 : Nat := 0xaaff0000aaaa
def w7 : Nat := 0xdcdc0000dcdc
def w8 : Nat := 0xfaf00000faf0
def w9 : Nat := 0xfafa0000fafa
def w10 : Nat := 0xfcfc0000fcfc
def w11 : Nat := 0xfff00000aaa0
def w12 : Nat := 0xfff00000faf0
def w13 : Nat := 0xfff00000fff0
def w14 : Nat := 0xfffa0000fafa
def w15 : Nat := 0xffff0000aaaa
def w16 : Nat := 0xa000a000a000a
def w17 : Nat := 0xa000a0a0a0a0a
def w18 : Nat := 0xf000f000a000a
def w19 : Nat := 0x55005500000000
def w20 : Nat := 0xaa00aa00aa00aa
def w21 : Nat := 0xaa00aaaaaaaaaa
def w22 : Nat := 0xcc00cc00cc00cc
def w23 : Nat := 0xee00ee00ee00ee
def w24 : Nat := 0xf000f050f050f0
def w25 : Nat := 0xf400f400f400f4
def w26 : Nat := 0xfa00fa00fa00fa
def w27 : Nat := 0xfa00fa50fa50fa
def w28 : Nat := 0xfa00fafafafafa
def w29 : Nat := 0xfc00a800fc00a8
def w30 : Nat := 0xfc00fc00fc00fc
def w31 : Nat := 0xff00aa00ff00aa
def w32 : Nat := 0xff00cc00ff00cc
def w33 : Nat := 0xff00ff00000000
def w34 : Nat := 0xff00ff000a000a
def w35 : Nat := 0xff00ff00aa00aa
def w36 : Nat := 0xff00ff00f000f0
def w37 : Nat := 0xff00ff00fa00fa
def w38 : Nat := 0x202020202020202
def w39 : Nat := 0x202222202022222
def w40 : Nat := 0x2aa02aa02aa02aa
def w41 : Nat := 0x500050005000500
def w42 : Nat := 0x505050500000000
def w43 : Nat := 0x50f050f000a000a
def w44 : Nat := 0x5fa05fa05fa05fa
def w45 : Nat := 0x5ff05ff00000000
def w46 : Nat := 0xa0a0a0a0a0a0a0a
def w47 : Nat := 0xa0aaaaa0a0aaaaa
def w48 : Nat := 0xa0f0a0f0a0a0a0a
def w49 : Nat := 0xaaa0aaa0aaa0aaa
def w50 : Nat := 0xaff0aff0a0a0a0a
def w51 : Nat := 0xc0c0c0c0c0c0c0c
def w52 : Nat := 0xc0ccccc0c0ccccc
def w53 : Nat := 0xe000e000e000e00
def w54 : Nat := 0xe0e0a0a0e0e0a0a
def w55 : Nat := 0xe0e0e0e0e0e0e0e
def w56 : Nat := 0xe0eeeee0e0eeeee
def w57 : Nat := 0xf000f000f000f00
def w58 : Nat := 0xf0a0f0a0a0a0a0a
def w59 : Nat := 0xf0a0f0a0f0a0f0a
def w60 : Nat := 0xf0f00000f0f0000
def w61 : Nat := 0xf0f0f0f00000000
def w62 : Nat := 0xf0f0f0f0a0a0a0a
def w63 : Nat := 0x1010101010101010
def w64 : Nat := 0x10f010f010f010f0
def w65 : Nat := 0x1111000011110000
def w66 : Nat := 0x11ff000011ff0000
def w67 : Nat := 0x1e1e1e1e1e1e1e1e
def w68 : Nat := 0x1f1f00001f1f0000
def w69 : Nat := 0x1fff00001fff0000
def w70 : Nat := 0x2222222222222222
def w71 : Nat := 0x2222aaaa2222aaaa
def w72 : Nat := 0x22aa22aa22aa22aa
def w73 : Nat := 0x2323222223232222
def w74 : Nat := 0x2a2a2a2a2a2a2a2a
def w75 : Nat := 0x3030303030303030
def w76 : Nat := 0x3232222232322222
def w77 : Nat := 0x3232323232323232
def w78 : Nat := 0x32fa32fa32fa32fa
def w79 : Nat := 0x3300330033003300
def w80 : Nat := 0x3330333033303330
def w81 : Nat := 0x3333000033330000
def w82 : Nat := 0x3f3f00003f3f0000
def w83 : Nat := 0x4444444444444444
def w84 : Nat := 0x44cc44cc44cc44cc
def w85 : Nat := 0x4c4c4c4c4c4c4c4c
def w86 : Nat := 0x5050505050505050
def w87 : Nat := 0x5150515051505150
def w88 : Nat := 0x5400540054005400
def w89 : Nat := 0x5450545054505450
def w90 : Nat := 0x5454000054540000
def w91 : Nat := 0x5454444454544444
def w92 : Nat := 0x5454545454545454
def w93 : Nat := 0x5500550055005500
def w94 : Nat := 0x5544554455445544
def w95 : Nat := 0x5550555050505050
def w96 : Nat := 0x5550555055505550
def w97 : Nat := 0x5555000055550000
def w98 : Nat := 0x5555444455554444
def w99 : Nat := 0x5555555500000000
def w100 : Nat := 0x5555555550505050
def w101 : Nat := 0x55aa55aa55aa55aa
def w102 : Nat := 0x55ff55ff00000000
def w103 : Nat := 0x55ff55ff00aa00aa
def w104 : Nat := 0x5a5a5a5a5a5a5a5a
def w105 : Nat := 0x5f005f005f005f00
def w106 : Nat := 0x5f5f00005f5f0000
def w107 : Nat := 0x5f5f0a0a5f5f0a0a
def w108 : Nat := 0x5f5f5f5f0a0a0a0a
def w109 : Nat := 0x6666666666666666
def w110 : Nat := 0x7070707070707070
def w111 : Nat := 0x7777000077770000
def w112 : Nat := 0x8888888888888888
def w113 : Nat := 0x8888cccc8888cccc
def w114 : Nat := 0x88aa88aa88aa88aa
def w115 : Nat := 0x88cc88cc88cc88cc
def w116 : Nat := 0x8a8a8a8a8a8a8a8a
def w117 : Nat := 0x8c8c8c8c8c8c8c8c
def w118 : Nat := 0xa0a0a0a0a0a0a0a0
def w119 : Nat := 0xa0a0a0a0aaaaaaaa
def w120 : Nat := 0xa0a0aaaaa0a0aaaa
def w121 : Nat := 0xa0aaa0aaa0aaa0aa
def w122 : Nat := 0xa2a2a2a2a2a2a2a2
def w123 : Nat := 0xa800a800a800a800
def w124 : Nat := 0xa8a0a8a0a8a0a8a0
def w125 : Nat := 0xa8a88888a8a88888
def w126 : Nat := 0xa8a8a8a8a8a8a8a8
def w127 : Nat := 0xa8a8fcfca8a8fcfc
def w128 : Nat := 0xaa00aa00aa00aa00
def w129 : Nat := 0xaa00aa00aaaaaaaa
def w130 : Nat := 0xaa22aa22aa22aa22
def w131 : Nat := 0xaaa0aaa0aaa0aaa0
def w132 : Nat := 0xaaaa0000aaaa0000
def w133 : Nat := 0xaaaa8888aaaa8888
def w134 : Nat := 0xaaaaaaaa00000000
def w135 : Nat := 0xaaaaaaaa00aa00aa
def w136 : Nat := 0xaaaaaaaaa0a0a0a0
def w137 : Nat := 0xaaaaaaaaaaaaaaaa
def w138 : Nat := 0xaaaaaaaaffaaffaa
def w139 : Nat := 0xaaafaaafaaaaaaaa
def w140 : Nat := 0xaaeeaaeeaaeeaaee
def w141 : Nat := 0xaaf0aaf0aaa0aaa0
def w142 : Nat := 0xaaffaaffaaaaaaaa
def w143 : Nat := 0xaaffaaffaafaaafa
def w144 : Nat := 0xac00ac00ac00ac00
def w145 : Nat := 0xacacacacacacacac
def w146 : Nat := 0xae00ae00ae00ae00
def w147 : Nat := 0xaeaeaeaeaeaeaeae
def w148 : Nat := 0xaf00af00af00af00
def w149 : Nat := 0xafaaafaaafaaafaa
def w150 : Nat := 0xafafaaaaafafaaaa
def w151 : Nat := 0xafafafafaaaaaaaa
def w152 : Nat := 0xb0b0b0b0b0b0b0b0
def w153 : Nat := 0xbabababababababa
def w154 : Nat := 0xbbaabbaabbaabbaa
def w155 : Nat := 0xc0c0c0c0c0c0c0c0
def w156 : Nat := 0xc4c4c4c4c4c4c4c4
def w157 : Nat := 0xc8c8c8c8c8c8c8c8
def w158 : Nat := 0xcc00cc00cc00cc00
def w159 : Nat := 0xcc44cc44cc44cc44
def w160 : Nat := 0xcc88cc88cc88cc88
def w161 : Nat := 0xccc0ccc0ccc0ccc0
def w162 : Nat := 0xcccc0000cccc0000
def w163 : Nat := 0xcccccccccccccccc
def w164 : Nat := 0xcdcfcdcfccceccce
def w165 : Nat := 0xce00ce00ce00ce00
def w166 : Nat := 0xce0ace0ace0ace0a
def w167 : Nat := 0xcececececececece
def w168 : Nat := 0xceceeeeececeeeee
def w169 : Nat := 0xcfcfcccccfcfcccc
def w170 : Nat := 0xd0d0d0d0d0d0d0d0
def w171 : Nat := 0xd8d8d8d8d8d8d8d8
def w172 : Nat := 0xdcdcdcdcdcdcdcdc
def w173 : Nat := 0xddccddccddccddcc
def w174 : Nat := 0xddd0ddd0ddd0ddd0
def w175 : Nat := 0xdddd0000dddd0000
def w176 : Nat := 0xdddd8888dddd8888
def w177 : Nat := 0xddddccccddddcccc
def w178 : Nat := 0xe000e000e000e000
def w179 : Nat := 0xe0e0e0e0e0e0e0e0
def w180 : Nat := 0xe2e2e2e2e2e2e2e2
def w181 : Nat := 0xe4e4e4e4e4e4e4e4
def w182 : Nat := 0xeaeaeaeaeaeaeaea
def w183 : Nat := 0xec00ec00ec00ec00
def w184 : Nat := 0xecececececececec
def w185 : Nat := 0xececeeeeececeeee
def w186 : Nat := 0xee000000ee000000
def w187 : Nat := 0xee00aa00ee00aa00
def w188 : Nat := 0xee00ee00ee00ee00
def w189 : Nat := 0xee00ff00ee00ff00
def w190 : Nat := 0xeeaaeeaaeeaaeeaa
def w191 : Nat := 0xeee0eee0eee0eee0
def w192 : Nat := 0xeeee0000eeee0000
def w193 : Nat := 0xeeeeaaaaeeeeaaaa
def w194 : Nat := 0xeeeecccceeeecccc
def w195 : Nat := 0xeeeeeeeeeeeeeeee
def w196 : Nat := 0xef00ef00ef00ef00
def w197 : Nat := 0xf000f000f000f000
def w198 : Nat := 0xf0f00000f0f00000
def w199 : Nat := 0xf0f0f0f0f0f0f0f0
def w200 : Nat := 0xf0f0f0f0fafafafa
def w201 : Nat := 0xf0f0f0f0fff0fff0
def w202 : Nat := 0xf0faf0faf0faf0fa
def w203 : Nat := 0xf0faf0fafafafafa
def w204 : Nat := 0xf0fff0ffa0aaa0aa
def w205 : Nat := 0xf0fff0fff0f0f0f0
def w206 : Nat := 0xf0fff0fff0faf0fa
def w207 : Nat := 0xf2f22222f2f22222
def w208 : Nat := 0xf2f2f2f2f2f2f2f2
def w209 : Nat := 0xf3f0f3f0f3f0f3f0
def w210 : Nat := 0xf4f4f4f4f4f4f4f4
def w211 : Nat := 0xf500f500f500f500
def w212 : Nat := 0xf5f0f5f0f5f0f5f0
def w213 : Nat := 0xf5f50000f5f50000
def w214 : Nat := 0xf5f5f4f4f5f5f4f4
def w215 : Nat := 0xf5f5f5f500000000
def w216 : Nat := 0xf5f5f5f5a0a0a0a0
def w217 : Nat := 0xf5f5f5f5f0f0f0f0
def w218 : Nat := 0xf8f8f8f8f8f8f8f8
def w219 : Nat := 0xf8f8fcfcf8f8fcfc
def w220 : Nat := 0xfa00fa00fa00fa00
def w221 : Nat := 0xfa00fa00fafafafa
def w222 : Nat := 0xfaaafaaafaaafaaa
def w223 : Nat := 0xfaf0faf0faf0faf0
def w224 : Nat := 0xfaf0faf0fafafafa
def w225 : Nat := 0xfafaaaaafafaaaaa
def w226 : Nat := 0xfafac8c8fafac8c8
def w227 : Nat := 0xfafafafa00000000
def w228 : Nat := 0xfafafafaf0f0f0f0
def w229 : Nat := 0xfafafafafafafafa
def w230 : Nat := 0xfaffc8ccfaffc8cc
def w231 : Nat := 0xfafffafffafafafa
def w232 : Nat := 0xfc00a800fc00a800
def w233 : Nat := 0xfc00fc00fc00fc00
def w234 : Nat := 0xfcccfcccfcccfccc
def w235 : Nat := 0xfcf0fcf0fcf0fcf0
def w236 : Nat := 0xfcf4fcf4fcf4fcf4
def w237 : Nat := 0xfcfc0000fcfc0000
def w238 : Nat := 0xfcfca8a8fcfca8a8
def w239 : Nat := 0xfcfcccccfcfccccc
def w240 : Nat := 0xfcfcfcfcfcfcfcfc
def w241 : Nat := 0xfe00aa00fe00aa00
def w242 : Nat := 0xfe00ee00fe00ee00
def w243 : Nat := 0xfe00fe00fe00fe00
def w244 : Nat := 0xfeaafeaafeaafeaa
def w245 : Nat := 0xfef00000fef00000
def w246 : Nat := 0xfef0fef0fef0fef0
def w247 : Nat := 0xfefe0000fefe0000
def w248 : Nat := 0xfefeaaaafefeaaaa
def w249 : Nat := 0xfefeeeeefefeeeee
def w250 : Nat := 0xfefefefefefefefe
def w251 : Nat := 0xff00ff0000000000
def w252 : Nat := 0xff00ff000a000a00
def w253 : Nat := 0xff00ff00aa00aa00
def w254 : Nat := 0xff00ff00fa00fa00
def w255 : Nat := 0xff00ff00ff00ff00
def w256 : Nat := 0xff00ff00ffaaffaa
def w257 : Nat := 0xff0aff0a0a0a0a0a
def w258 : Nat := 0xff0aff0aff0aff0a
def w259 : Nat := 0xff22ff22ff22ff22
def w260 : Nat := 0xff55ff5500000000
def w261 : Nat := 0xffaaffaaaaaaaaaa
def w262 : Nat := 0xffaaffaaffaaffaa
def w263 : Nat := 0xffccffccffccffcc
def w264 : Nat := 0xfff0ccc0fff0ccc0
def w265 : Nat := 0xfff0fff055505550
def w266 : Nat := 0xfff0fff0aaa0aaa0
def w267 : Nat := 0xfff0fff0f0f0f0f0
def w268 : Nat := 0xfff0fff0faf0faf0
def w269 : Nat := 0xfff0fff0fff0fff0
def w270 : Nat := 0xfff4fff4fff4fff4
def w271 : Nat := 0xfffaccc8fafac8c8
def w272 : Nat := 0xfffafffafafafafa
def w273 : Nat := 0xfffafffafffafffa
def w274 : Nat := 0xfffcfffcfcfcfcfc
def w275 : Nat := 0xffff0000ffff0000
def w276 : Nat := 0xffff050faaaa000a
def w277 : Nat := 0xffff0a0affff0a0a
def w278 : Nat := 0xffff2222ffff2222
def w279 : Nat := 0xffffaaaaffffaaaa
def w280 : Nat := 0xffffccccffffcccc
def w281 : Nat := 0xffffcdcfeeeeccce
def w282 : Nat := 0xffffffff00000000
def w283 : Nat := 0xffffffff00aa00aa
def w284 : Nat := 0xffffffff0a0a0a0a
def w285 : Nat := 0xffffffff55505550
def w286 : Nat := 0xffffffffaa00aa00
def w287 : Nat := 0xffffffffaaa0aaa0
def w288 : Nat := 0xffffffffaaaaaaaa
def w289 : Nat := 0xfffffffff0f0f0f0
def w290 : Nat := 0xfffffffffa00fa00
def w291 : Nat := 0xfffffffffafafafa
def w292 : Nat := 0xffffffffff00ff00

def s0_T : Nat := 14612714913291487946
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 14891942350861029034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,7,9,10,11,14,15],[0,2,4,6,8,12,13])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w137,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 5642533481369980494
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 2748926567846913574
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 355226840940283118
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,7,10],[0,4,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 16493559407081481444
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 17649313296860247278
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,10,12,13,14,15],[0,4,8,9,11])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[3,0,1,2]]
def s9_d_3 : List (List Nat) := [[w57,w137,w163,w255],[w137,w195,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [0x3210]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 16350004978492302054
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,5,6,7,9,13,14,15],[0,3,4,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x5e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 15625477333024561368
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 17362765173432315630
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,18,20,21,22,23,28,29,30,31],[0,4,8,12,16,17,19,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x9e0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8246779703540740722
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 7089336938131513954
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 7957419012188434030
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 8825501086245354106
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1e0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 7938278421709876778
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,9,10,11,13,14],[0,2,4,6,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 4195730024608447034
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 3345662623943110254
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,9,10,11,13],[0,4,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8536140394893047414
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x1e0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 6799976246779207262
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 5063812098665367110
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x1e0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 5931894172722287186
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1e0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 4774451407313060418
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14106333703424951235,3,[0,1],false) := mkEqSlice (src := 1) (dst := 2) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(14106333703424951235,3,[0,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s24_s_0
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,6],[0,2,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,3,6,5,2,4,8,9,7,10]]
def s24_d_2 : List (List Nat) := [[w46,w86,w163],[w55,w137,w163],[w70,w83,w199],[w77,w137,w199],[w85,w137,w199],[w110,w137,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 6 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w46,w137,w163,w199],[w70,w137,w163,w199],[w83,w137,w163,w199],[w86,w137,w163,w199],[w112,w137,w163,w199],[w118,w137,w163,w199],[w137,w155,w163,w199],[w137,w163,w195,w199],[w137,w163,w199,w229],[w137,w163,w199,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 6) (nx := s24_x_2) (decHints s24_P 14 [0x6050040301221]) s24_cfg (s24_l_2) s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 10 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 10) (nx := s24_x_3) (decHints s24_P 12 [0xa961832574]) s24_cfg (s24_l_3) s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 6221254864074593878
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x2e0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 5928516421461365318
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3674993371882992384,3,[0,2],false),(4222189076152335,3,[0,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,6,9,12,14],[0,3,4,5,7,8,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,0,2,6,10,9,7,8,12,3,11,4,5]]
def s26_d_4 : List (List Nat) := [[w55,w137,w163,w199,w255],[w77,w137,w163,w199,w255],[w92,w137,w163,w199,w255],[w93,w137,w163,w195,w199],[w137,w163,w167,w199,w255],[w137,w163,w199,w208,w255],[w137,w163,w199,w229,w262],[w137,w163,w199,w250,w255],[w137,w163,w229,w240,w255],[w137,w195,w199,w240,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 6 [0x100101]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 10 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w46,w137,w163,w199,w255],[w70,w137,w163,w199,w255],[w93,w137,w163,w199],[w137,w163,w195,w199,w255],[w137,w163,w199,w229,w255],[w137,w163,w199,w240,w255],[w137,w163,w199,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 10) (nx := s26_x_4) (decHints s26_P 109 [0x1e10e021120260e2,0x1127100e21122122,0x13e02000e21121e0,0x31e02005e102306e,0x12110e0119410820,0x1e1220b0401a150e,0xe100e101b2421a08,0x2e12515e01e10e03,0xae0]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 7 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 7) (nx := s26_x_5) (decHints s26_P 23 [0x1b10501196100b30,0x1e10e011071]) s26_cfg (s26_l_5) s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 1 = s26_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 5111100616318273262
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9,10,14],[0,4,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 5980308607462167294
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s23_B s23_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(1,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,12,14],[0,8,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,5,2,3,4,1,6]]
def s28_d_3 : List (List Nat) := [[w137,w199,w233,w240],[w137,w229,w240,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w46,w137,w163,w199,w255],[w137,w163,w199,w229,w255],[w137,w199,w240,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 9 [0x343302211]) s28_cfg (s28_l_3) s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 3 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 3) (nx := s28_x_4) (decHints s28_P 15 [0x4e06001e524121e0,0x1e5]) s28_cfg (s28_l_4) s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 5353172790017673802
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x1e0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 1030777093124656718
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,6,9,10,11],[0,4,5,7,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 6216751195726698054
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(4222189076152335,3,[0,1],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s31_s_0
  · exact s31_s_1
  · exact s31_s_2
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,6,9,10,12,14],[0,3,4,5,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 3 3 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,2]]
def s31_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 12 [0x7e10e00e23e01e1,0x3e]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 1 = s31_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 8243401952279818854
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,3,[0,1,2],false),(4222189076152335,3,[0,1],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
  · exact s32_s_3
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,5,6,9,12,13,14],[0,3,4,7,8,10,11,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,3,5,4,2,6]]
def s32_d_4 : List (List Nat) := [[w83,w137,w163,w199,w255],[w137,w163,w195,w199,w255],[w137,w163,w199,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 4 [0xe20e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 3 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 3) (nx := s32_x_4) (decHints s32_P 12 [0xee160e11e504030]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 4822865842052940526
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,5,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(0,0,1)]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,1,0)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,9,14],[0,4,8,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 6 6 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,0,2,3,4,5]]
def s33_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 16 [0x102201e102205431,0x7e]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 1 = s33_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 5975804939114271470
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (3472328296227680304,3,[0,3],false) := mkSlice (w := 4) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (12273903644374837845,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s34_B s22_B s22_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(3472328296227680304,3,[0,3],false),(3674993371882992384,3,[0,2],false),(12273903644374837845,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
  · exact s34_s_3
  · exact s34_s_4
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(4,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9,12,14],[0,4,8,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 5 5 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2,3,6,5,4,7,10,11,9,13,8,12]]
def s34_d_3 : List (List Nat) := [[w137,w197,w233,w234],[w137,w222,w234,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0x0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 2 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w49,w137,w163,w197,w255],[w105,w137,w163,w199,w255],[w137,w148,w163,w199,w255],[w137,w163,w197,w222,w255],[w137,w163,w199,w222,w255],[w137,w173,w199,w255],[w137,w184,w199,w255],[w137,w197,w234,w255],[w137,w199,w234,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 2) (nx := s34_x_3) (decHints s34_P 26 [0x22412330e0420202,0x110e0221150e1]) s34_cfg (s34_l_3) s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 9 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w57,w137,w163,w255],[w70,w137,w163,w199,w255],[w86,w137,w163,w199,w255],[w93,w137,w163,w199,w255],[w118,w137,w163,w199,w255],[w128,w137,w163,w199,w255],[w137,w163,w195,w199,w255],[w137,w163,w197,w199,w255],[w137,w163,w197,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 9) (nx := s34_x_4) (decHints s34_P 125 [0x32e02e10e3ae07e1,0x7000e23e13e00e13,0x8060e0121e12211,0x3001e6003321121e,0x2e14000e21e1911e,0x32e06621123e0122,0x100e130e02e131e0,0x202211223a23e01e,0x21e011221e19e00b,0x117e02b3e0251b]) s34_cfg (s34_l_4) s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 9 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 9) (nx := s34_x_5) (decHints s34_P 23 [0xe101b008711a0490,0x51000b2b0e01]) s34_cfg (s34_l_5) s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 1 = s34_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 5980295344603154158
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s35_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s35_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (12273903644374837845,6,[0,1,2,4],false) := mkEqSlice (src := 0) (dst := 3) s35_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (12297735558912431445,5,[0,1,2,3],false) := mkEqSlice (src := 0) (dst := 4) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (14714328930390887475,6,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (14757226376558555955,6,[0,1,2,3],false) := mkEqSlice (src := 1) (dst := 4) s35_B s33_B s33_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(18374966859414961920,7,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(6124988953138320640,3,[1,2,4],false),(3472328296227680304,3,[0,3,4],false),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,4,[0,1,4],false),(16557098929935,4,[0,1,3],false),(1085086035472220160,3,[0,1,3],false),(264913582878960,3,[0,1,3],false),(280375465148160,4,[0,1,2],false),(12273903644374837845,6,[0,1,2,4],false),(12297735558912431445,5,[0,1,2,3],false),(14714328930390887475,6,[0,1,2,4],false),(14757226376558555955,6,[0,1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
  · exact s35_s_3
  · exact s35_s_4
  · exact s35_s_5
  · exact s35_s_6
  · exact s35_s_7
  · exact s35_s_8
  · exact s35_s_9
  · exact s35_s_10
  · exact s35_s_11
  · exact s35_s_12
  · exact s35_s_13
  · exact s35_s_14
  · exact s35_s_15
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(6,[]),(11,[]),(7,[]),(10,[]),(0,[]),(5,[]),(4,[]),(9,[]),(3,[]),(2,[(1,0,1)]),(2,[(1,1,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(2,[(1,0,2)]),(2,[(2,0,1)]),(3,[(1,1,2),(0,3,4)]),(3,[(1,1,2)]),(3,[(1,0,1),(0,3,4)]),(2,[(2,1,0)]),(8,[(0,1,2)]),(2,[]),(2,[(2,0,2)]),(15,[]),(2,[(1,0,1),(2,3,0)]),(2,[(2,3,0)]),(14,[(1,0,1)]),(1,[(0,0,2)]),(2,[(2,1,2)]),(2,[(0,0,1)]),(12,[]),(2,[(1,1,2),(1,0,1)]),(2,[(1,1,2),(2,4,0)]),(2,[(1,0,1),(1,0,3)]),(6,[(0,0,2)]),(2,[(0,0,1),(1,2,4)]),(2,[(1,0,3)]),(6,[(0,1,2)]),(2,[(1,0,1),(1,2,4)]),(14,[]),(2,[(1,1,2),(2,4,3)]),(2,[(1,1,2),(0,3,4)]),(2,[(2,3,0),(1,1,2)]),(2,[(1,1,2),(1,0,3)]),(2,[(1,0,2),(1,0,3)]),(2,[(2,1,2),(1,0,4)]),(3,[(2,2,0)]),(2,[(2,3,0),(1,0,2)]),(2,[(2,1,0),(1,2,4)]),(2,[(2,0,1),(1,2,4)]),(2,[(1,1,2),(2,3,2)]),(2,[(1,0,1),(2,1,2)]),(2,[(1,1,2),(1,0,2)]),(2,[(1,1,2),(2,1,0)]),(14,[(2,1,0)]),(2,[(1,0,3),(2,2,1)]),(2,[(2,3,0),(2,1,0)]),(2,[(1,0,3),(2,2,0)]),(2,[(1,0,2),(2,4,1)]),(2,[(1,0,1),(2,4,2)]),(2,[(2,3,2),(2,0,2)]),(2,[(2,3,0),(2,1,2)]),(2,[(2,0,2),(1,1,4)]),(12,[(1,1,2)]),(12,[(2,0,1)]),(12,[(1,0,1)]),(12,[(2,3,0)]),(13,[]),(12,[(1,0,3)]),(14,[(1,0,3)]),(14,[(1,0,2)]),(2,[(1,0,1),(1,3,4)]),(12,[(1,1,2),(1,0,1)]),(8,[(0,0,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,9,10,14,17,18,19,20,21,22,23,25,28,30],[0,4,8,11,12,13,15,16,24,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 74 74 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,4,5,2,6,3,7,8,9,10,16,74,26,18,12],[20,13,27,11,76,75,77,24,78,84,87,111,31,91,92,99],[130,135,32,116,80,88,93,97,98,108,105,107,104,86,133,134],[126,136,127,137,14,15,83,82,37,140,38,85,115,90,89,110],[109,94,112,95,113,96,100,34,106,132,119,125,123,122,120,121],[114,139,102,131,23,17,81,79,124,129,128,185,19,33,240,169],[30,22,101,103,117,118,39,187,149,184,143,144,146,142,159,167],[168,231,25,21,40,54,138,161,163,150,188,189,51,170,50,235],[236,165,192,245,190,186,53,166,182,183,147,145,156,148,158,152],[153,154,178,42,155,162,177,174,175,176,173,179,244,230,253,251],[35,44,234,171,41,43,52,172,36,196,213,59,255,220,221,55],[56,191,57,180,151,157,164,246,252,198,241,199,242,160,45,181],[46,237,195,194,204,243,209,203,206,210,207,205,250,214,215,232],[218,48,247,223,222,248,233,225,249,141,28,29,73,72,71,67],[64,66,63,69,70,68,65,60,61,238,212,211,219,58,47,200],[62,197,193,208,201,202,216,217,49,224,228,229,226,227,239,254]]
def s35_d_2 : List (List Nat) := [[w148,w195,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_2 : LevelN true s35_T 2 s35_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 1) rfl rfl (by decide +kernel)
def s35_x_2 := toC16 s35_d_2
theorem s35_n_2 : 1 = s35_d_2.length := rfl
def s35_d_3 : List (List Nat) := [[w86,w195,w233,w279],[w86,w195,w238,w255],[w137,w148,w163,w238],[w148,w195,w240,w279],[w150,w195,w233,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 1) (nx := s35_x_2) (decHints s35_P 2 [0xe1b]) s35_cfg (s35_l_2) s35_n_2 rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 5 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w10,w86,w137,w163,w233],[w10,w137,w148,w163,w240],[w10,w137,w195,w199,w233],[w29,w137,w163,w199,w238],[w30,w137,w163,w199,w238],[w54,w137,w163,w248,w255],[w56,w137,w240,w255,w275],[w57,w137,w163,w238,w255],[w60,w137,w195,w233,w275],[w67,w137,w163,w255,w275],[w68,w137,w163,w188,w199],[w68,w137,w195,w240,w255],[w69,w137,w163,w188,w199],[w70,w148,w163,w199,w279],[w83,w86,w137,w233,w275],[w83,w97,w137,w199,w233],[w83,w127,w137,w199,w255],[w83,w137,w148,w240,w275],[w86,w137,w163,w233,w279],[w86,w137,w163,w238,w255],[w86,w137,w195,w233,w275],[w86,w195,w240,w255,w279],[w88,w195,w199,w233,w275],[w92,w163,w199,w248,w255],[w92,w195,w199,w233,w275],[w97,w137,w195,w199,w233],[w97,w137,w195,w219,w255],[w106,w137,w163,w188,w199],[w109,w137,w188,w199,w275],[w123,w195,w199,w233,w275],[w126,w163,w199,w248,w255],[w126,w163,w225,w255,w275],[w126,w195,w199,w233,w275],[w126,w195,w199,w237,w255],[w127,w137,w195,w199,w255],[w137,w144,w163,w240,w275],[w137,w148,w163,w210,w275],[w137,w148,w163,w218,w275],[w137,w148,w163,w240,w279],[w137,w148,w195,w240,w275],[w137,w150,w163,w233,w275],[w137,w163,w175,w188,w199],[w137,w163,w188,w199,w213],[w137,w163,w188,w199,w237],[w137,w163,w188,w199,w245],[w137,w163,w188,w199,w247],[w137,w163,w197,w238,w255],[w137,w163,w199,w232,w238],[w137,w163,w199,w233,w238],[w137,w163,w199,w233,w248],[w137,w163,w199,w241,w248],[w137,w163,w225,w233,w275],[w137,w163,w229,w233,w279],[w137,w163,w229,w238,w255],[w137,w183,w184,w199,w279],[w137,w183,w184,w229,w275],[w137,w184,w188,w199,w275],[w137,w188,w195,w218,w275],[w137,w188,w199,w239,w275],[w137,w195,w198,w233,w275],[w137,w195,w199,w233,w237],[w137,w195,w199,w233,w279],[w137,w195,w199,w238,w255],[w137,w195,w229,w233,w275],[w137,w199,w239,w242,w275],[w148,w163,w195,w199,w279],[w150,w195,w240,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 5) (nx := s35_x_3) (decHints s35_P 25 [0xb1bbb1bab9b1b1db,0xb0b2dbbb9bbb5ba,0xb2afbbab1b21af5b,0xd]) s35_cfg (s35_l_3) s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxHeartbeats 0 in
theorem s35_n_4 : 67 = s35_d_4.length := by decide +kernel
def s35_d_5_0 : List (List Nat) := [[w4,w92,w137,w163,w199,w255],[w7,w137,w163,w172,w199,w255],[w10,w86,w137,w163,w240,w255],[w10,w92,w137,w163,w199,w255],[w10,w126,w137,w163,w199,w255],[w10,w137,w163,w197,w240,w255],[w10,w137,w163,w199,w233],[w10,w137,w195,w199,w240,w255],[w39,w137,w199,w239,w255,w275],[w40,w137,w163,w199,w233,w275],[w46,w137,w150,w163,w255,w275],[w46,w137,w163,w188,w199,w275],[w46,w137,w163,w225,w255,w275],[w51,w97,w137,w195,w199,w255],[w51,w137,w188,w195,w199,w275],[w53,w137,w163,w188,w199,w275],[w55,w63,w137,w163,w255,w275],[w55,w86,w137,w163,w255,w275],[w55,w137,w163,w188,w199,w275],[w55,w137,w163,w199,w255,w279],[w55,w137,w195,w240,w255,w275],[w56,w137,w163,w199,w255,w275],[w60,w126,w137,w163,w255,w275],[w60,w137,w163,w188,w199,w275],[w60,w137,w163,w233,w275],[w60,w137,w195,w240,w255,w275],[w63,w137,w163,w188,w199,w275],[w64,w137,w163,w188,w199,w275],[w65,w137,w163,w188,w199,w275],[w66,w137,w163,w188,w199,w275],[w68,w137,w163,w195,w199,w255],[w70,w86,w163,w199,w255,w279],[w70,w92,w163,w199,w255,w275],[w70,w137,w148,w163,w199,w275],[w70,w137,w163,w188,w199,w275],[w70,w137,w163,w199,w233,w275],[w70,w137,w163,w199,w237,w255],[w70,w137,w188,w195,w199,w275],[w70,w137,w199,w239,w255,w275],[w70,w150,w163,w199,w255,w275],[w73,w137,w163,w199,w255,w275],[w75,w137,w163,w188,w199,w275],[w75,w137,w163,w229,w255,w279],[w76,w137,w163,w199,w255,w275],[w77,w97,w137,w163,w199,w255],[w77,w137,w163,w199,w255,w279],[w77,w137,w195,w199,w255,w275],[w83,w86,w137,w240,w255,w275],[w83,w97,w137,w177,w199,w255],[w83,w97,w137,w199,w240,w255],[w83,w106,w137,w163,w199,w255],[w83,w137,w148,w163,w199,w275],[w83,w137,w172,w199,w255,w275],[w83,w137,w184,w199,w255,w275],[w83,w137,w199,w233,w275],[w86,w137,w163,w167,w255,w275],[w86,w137,w163,w188,w199,w275],[w86,w137,w163,w210,w255,w275],[w86,w137,w163,w218,w255,w275],[w86,w137,w163,w233,w240,w275],[w86,w137,w163,w233,w275],[w86,w137,w163,w240,w255,w279],[w86,w137,w195,w240,w255,w275],[w86,w163,w195,w199,w255,w279],[w88,w137,w163,w199,w233,w275],[w90,w92,w137,w163,w199,w255],[w91,w137,w163,w199,w255,w275],[w91,w137,w199,w239,w255,w275],[w92,w97,w137,w163,w199,w255],[w92,w137,w163,w199,w233,w275],[w92,w137,w163,w199,w237,w255],[w92,w137,w163,w199,w255,w279],[w92,w163,w195,w199,w255,w275],[w92,w195,w199,w240,w255,w275],[w97,w113,w137,w195,w199,w255],[w97,w137,w147,w163,w199,w255],[w97,w137,w163,w167,w199,w255],[w97,w137,w163,w176,w199,w255],[w97,w137,w163,w188,w195,w199],[w97,w137,w163,w188,w199],[w97,w137,w163,w188,w199,w275],[w97,w137,w163,w199,w233],[w97,w137,w163,w218,w255],[w97,w137,w163,w219,w255],[w97,w137,w177,w195,w199,w255],[w97,w137,w195,w199,w240,w255],[w104,w137,w163,w229,w255,w275],[w104,w137,w163,w255,w275],[w106,w137,w163,w195,w199,w255],[w107,w137,w163,w199,w255],[w109,w137,w195,w199,w255,w275],[w109,w137,w199,w255,w275],[w112,w137,w148,w163,w199,w275],[w112,w137,w188,w195,w199,w275],[w118,w137,w163,w188,w199,w275],[w118,w163,w195,w199,w255,w279],[w120,w163,w195,w199,w255,w275],[w123,w137,w163,w199,w233,w275],[w125,w137,w199,w239,w255,w275],[w126,w137,w163,w198,w255,w275],[w126,w137,w163,w199,w233,w275],[w126,w137,w163,w199,w237,w255],[w126,w163,w195,w199,w255,w275],[w126,w195,w199,w240,w255,w275],[w127,w137,w163,w199,w255],[w132,w137,w163,w188,w199,w275],[w137,w145,w163,w240,w255,w275],[w137,w146,w147,w163,w199,w275],[w137,w148,w163,w195,w199,w275],[w137,w148,w163,w199,w279],[w137,w148,w163,w240,w275],[w137,w150,w163,w240,w255,w275],[w137,w153,w163,w199,w255,w279],[w137,w163,w167,w198,w255,w275],[w137,w163,w167,w199,w255,w279],[w137,w163,w168,w199,w255,w275],[w137,w163,w171,w199,w255,w275],[w137,w163,w172,w199,w255,w279],[w137,w163,w175,w195,w199,w255],[w137,w163,w178,w188,w199,w275],[w137,w163,w179,w188,w199,w275],[w137,w163,w179,w250,w255,w275],[w137,w163,w181,w199,w255,w275],[w137,w163,w183,w184,w199,w275],[w137,w163,w184,w199,w255,w279],[w137,w163,w184,w229,w255,w275],[w137,w163,w185,w199,w255,w275],[w137,w163,w186,w188,w199,w275],[w137,w163,w187,w193,w199,w275],[w137,w163,w188,w192,w199,w275],[w137,w163,w188,w195,w199,w279],[w137,w163,w188,w198,w199,w275],[w137,w163,w188,w199,w229,w275],[w137,w163,w188,w199,w240,w275],[w137,w163,w188,w199,w246,w275],[w137,w163,w188,w199,w250,w275],[w137,w163,w188,w199,w279],[w137,w163,w189,w195,w199,w275],[w137,w163,w195,w196,w199,w275],[w137,w163,w195,w199,w213,w255],[w137,w163,w195,w199,w233,w275],[w137,w163,w195,w199,w237,w255],[w137,w163,w195,w199,w243,w275],[w137,w163,w195,w199,w247,w255],[w137,w163,w198,w233,w275],[w137,w163,w199,w207,w255,w275],[w137,w163,w199,w208,w255,w278],[w137,w163,w199,w208,w255,w279],[w137,w163,w199,w233,w237],[w137,w163,w199,w233,w240,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 67) (nx := s35_x_4) (decHints s35_P 366 [0x2202102211bab022,0xb559b0e0b293f93f,0x20b622b2b019b01,0xf889c01bd008c3b0,0xed552ddddcd0e251,0x4eb00f13affdcd88,0xb622b10f3bfb08fb,0x15af0088a04af20,0x40f30f20fac2c01,0x30fddac52b5a3f2c,0xf0c740f7bfddddd,0xac60f1e5b221b5b5,0xfbc3c80f70f5b3c,0xf80f61f160f080f9,0x5b5b51010e0cc1a0,0xfdc010cc102dc0b,0xb0b0e3b4046af14b,0x133115b230f4c220,0x4c33ec441b0f221e,0x771f0220e0472f33,0xf5c81f71f0880c33,0x2a3fa3f172fc0fc0,0x6fc10088182f20b6,0xd0d0110d0f20b655,0x220fec22110dd0f1,0x7b61f4c0f050fcb0,0xf881e0fb61f90f6,0xf66070f2c90f0e87,0x7af0edab0e00e650,0xf2b410f191f151f8,0xbdeb3b5c2dc0fc0,0x3b0e42b9af48af40,0x2f3b92f667be0f44,0xa2e3bcb3bf0f63ba,0xaa492f2076548c1e,0xb601fdd3d4f0f20,0x4d330e10b20e51e2,0x5b0e25b5b11f5b55,0xb21f40e2]) s35_cfg (s35_l_4) s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w137,w163,w199,w233,w244,w275],[w137,w163,w199,w233,w279],[w137,w163,w199,w238,w240,w255],[w137,w163,w199,w238,w255],[w137,w163,w199,w240,w248,w255],[w137,w163,w199,w248,w255],[w137,w163,w199,w249,w255,w275],[w137,w163,w199,w250,w255,w279],[w137,w163,w225,w240,w255,w275],[w137,w163,w229,w233,w275],[w137,w163,w229,w240,w255,w279],[w137,w172,w195,w199,w255,w275],[w137,w177,w195,w199,w255,w275],[w137,w179,w195,w240,w255,w275],[w137,w180,w195,w199,w255,w275],[w137,w183,w184,w199,w275],[w137,w184,w195,w199,w255,w275],[w137,w184,w199,w255,w279],[w137,w184,w229,w255,w275],[w137,w188,w195,w199,w240,w275],[w137,w195,w198,w240,w255,w275],[w137,w195,w199,w208,w255,w275],[w137,w195,w199,w218,w255,w275],[w137,w195,w199,w233,w240,w275],[w137,w195,w199,w233,w275],[w137,w195,w199,w237,w240,w255],[w137,w195,w199,w239,w255,w275],[w137,w195,w199,w240,w255,w279],[w137,w195,w218,w255,w275],[w137,w195,w229,w240,w255,w275],[w137,w199,w239,w249,w255,w275],[w150,w163,w195,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 67) (nx := s35_x_4) (decHints s35_P 153 [0x111e0b223c5ddd6c,0x1100bc7d16ddb21f,0xb41fb1f31f10ea1f,0x41e0411f11cc1d0b,0x442b04d1f40c1f04,0x8d01f110fc144aaf,0x407d5d330e25d665,0xf1f6e1fa3f2b00f4,0xe365c2b5b0e65b,0x6e1f33001e87f1f,0x6dcd0f3d09c5c2b0,0xf82f60f8d559b4d,0xd00dcd3d72b4c6ca,0xd6c080f144e0f224,0x8d0e3781f1e7116,0xedbaf0144b3f2]) s35_cfg (s35_l_4) s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ s35_d_5_1)
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 s35_l_5_1)
def s35_x_5 := toC16 s35_d_5
set_option maxHeartbeats 0 in
theorem s35_n_5 : 182 = s35_d_5.length := by decide +kernel
def s35_d_6 : List (List Nat) := [[w10,w137,w163,w199,w240,w255],[w38,w137,w163,w199,w255,w275],[w46,w60,w137,w163,w255,w275],[w46,w86,w137,w163,w255,w275],[w46,w97,w137,w163,w199,w255],[w46,w137,w163,w195,w199,w255,w275],[w46,w137,w163,w198,w255,w275],[w46,w137,w163,w199,w213,w255],[w46,w137,w163,w199,w255,w277],[w46,w137,w163,w199,w255,w279],[w46,w137,w163,w229,w255,w275],[w47,w137,w163,w199,w255,w275],[w51,w97,w137,w163,w199,w255],[w51,w137,w195,w199,w255,w275],[w52,w137,w199,w255,w275],[w55,w137,w163,w195,w199,w255,w275],[w55,w137,w163,w199,w255,w275],[w60,w70,w137,w163,w199,w255,w275],[w60,w137,w163,w195,w199,w255,w275],[w60,w137,w163,w240,w255,w275],[w63,w137,w163,w195,w199,w255,w275],[w65,w137,w163,w195,w199,w255,w275],[w70,w75,w137,w163,w199,w255,w275],[w70,w83,w137,w199,w255,w275],[w70,w86,w137,w163,w199,w255,w275],[w70,w97,w137,w163,w199,w255],[w70,w97,w137,w163,w199,w255,w275],[w70,w137,w163,w170,w199,w255,w275],[w70,w137,w163,w175,w199,w255],[w70,w137,w163,w175,w199,w255,w275],[w70,w137,w163,w195,w199,w255,w275],[w70,w137,w163,w198,w199,w255,w275],[w70,w137,w163,w199,w208,w255,w275],[w70,w137,w163,w199,w229,w255,w275],[w70,w137,w163,w199,w240,w255,w275],[w70,w137,w163,w199,w255,w278],[w70,w137,w163,w199,w255,w279],[w70,w137,w195,w199,w255,w275],[w71,w137,w163,w199,w255,w275],[w74,w137,w163,w199,w255,w275],[w75,w137,w163,w195,w199,w255,w275],[w75,w137,w163,w199,w255,w279],[w75,w137,w163,w229,w255,w275],[w77,w137,w163,w199,w255,w275],[w82,w137,w163,w199,w255],[w83,w86,w137,w163,w199,w255,w275],[w83,w97,w137,w163,w199,w255],[w83,w118,w137,w163,w199,w255,w275],[w83,w137,w199,w240,w255,w275],[w85,w137,w199,w255,w275],[w86,w112,w137,w163,w199,w255,w275],[w86,w137,w163,w195,w199,w255,w275],[w86,w137,w163,w199,w255,w279],[w86,w137,w163,w240,w255,w275],[w92,w137,w163,w199,w240,w255,w275],[w92,w137,w163,w199,w255,w275],[w97,w112,w137,w163,w199,w255],[w97,w113,w137,w163,w199,w255],[w97,w137,w163,w177,w199,w255],[w97,w137,w163,w195,w199,w255],[w97,w137,w163,w195,w199,w255,w275],[w97,w137,w163,w199,w229,w255],[w97,w137,w163,w199,w240,w255],[w106,w137,w163,w199,w255],[w110,w137,w163,w255,w275],[w111,w137,w163,w199,w255],[w112,w137,w195,w199,w255,w275],[w116,w137,w163,w199,w255,w275],[w118,w137,w163,w195,w199,w255,w275],[w118,w137,w163,w199,w255,w279],[w118,w137,w163,w229,w255,w275],[w120,w137,w163,w199,w255,w275],[w122,w137,w163,w199,w255,w275],[w126,w137,w163,w199,w240,w255,w275],[w126,w137,w163,w199,w255,w275],[w132,w137,w163,w195,w199,w255,w275],[w137,w147,w163,w199,w255,w275],[w137,w148,w163,w199,w275],[w137,w150,w163,w199,w255,w275],[w137,w153,w163,w199,w255,w275],[w137,w163,w167,w199,w255,w275],[w137,w163,w169,w199,w255,w275],[w137,w163,w172,w199,w255,w275],[w137,w163,w175,w199,w255],[w137,w163,w177,w199,w255,w275],[w137,w163,w179,w195,w199,w255,w275],[w137,w163,w182,w199,w255,w275],[w137,w163,w184,w199,w255,w275],[w137,w163,w188,w195,w199,w275],[w137,w163,w188,w199,w275],[w137,w163,w192,w195,w199,w255,w275],[w137,w163,w193,w199,w255,w275],[w137,w163,w194,w199,w255,w275],[w137,w163,w195,w198,w199,w255,w275],[w137,w163,w195,w199,w229,w255,w275],[w137,w163,w195,w199,w240,w255,w275],[w137,w163,w195,w199,w250,w255,w275],[w137,w163,w195,w199,w255,w279],[w137,w163,w198,w240,w255,w275],[w137,w163,w199,w208,w255,w275],[w137,w163,w199,w210,w255,w275],[w137,w163,w199,w213,w255],[w137,w163,w199,w218,w255,w275],[w137,w163,w199,w225,w255,w275],[w137,w163,w199,w229,w255,w279],[w137,w163,w199,w233,w240,w275],[w137,w163,w199,w233,w275],[w137,w163,w199,w237,w240,w255],[w137,w163,w199,w237,w255],[w137,w163,w199,w239,w255,w275],[w137,w163,w199,w240,w255,w279],[w137,w163,w199,w250,w255,w275],[w137,w163,w218,w255,w275],[w137,w163,w229,w240,w255,w275],[w137,w184,w199,w255,w275],[w137,w195,w199,w240,w255,w275],[w137,w199,w239,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 182) (nx := s35_x_5) (decHints s35_P 1995 [0x5db9b55b1f003e12,0x9c93f55c1f5e5bb5,0x770e42e50e32e93f,0x223e3022110e2b2f,0x2e2caf0e50e01e6b,0xc3f035506b1e2eb,0x22331e0222e7e1f0,0xe70e213e3f332d3f,0x1e6f33001e26b6b0,0x61e2c2f00600ff6f,0xe51e06b02d01e6b,0x4e76b6b3e50e366,0xe01e73e50e30033,0x313f3f0e32233033,0x6b0e70330e02e74b,0x3302e701e5002e,0x2e6b4e611304f0e3,0x132d2f2e202e72e0,0x1fb0011daf44220e,0xf14f1c1eaf13301e,0xc00fb114f14f1114,0x2e15e602fe114fa,0x7f3c20f260f031ae,0xe207f443e5001100,0xf308022522bc2c2,0x808024f17f012039,0x16e502f014cc284c,0x12a0f14c0034f34f,0xfdc34f221ea1f0e0,0xafa544f51e234f34,0xfa154f16b0f20f0f,0x885055014471f0b,0x311e7551164f1355,0x32e1fc0d7083350e,0x71330e11e70220cb,0xf0e3083321011017,0xe7114e7022011374,0x7ec0e174f1e1010,0x84f170f0120031bf,0xc04b94f33227f033,0x50fd0f3010220021,0x78327f310e3140f7,0xe3111e710e3012e,0xe391f12e70337f01,0xe784f7e1773fc310,0xe71e03e170c1e713,0x102e700110e00e13,0x1e6110e02e15e63e,0x610f5050201c5533,0x47f4400e1030a4f0,0x47f47f112e08c1e1,0x1108c1e61e5331e1,0x5442b4e50010066,0xf55a2ff0f531f011,0xe61e1be01e12bf2b,0xd081f017c2e05e17,0x1099041f01f12f15,0x1157f4410220e1cb,0x57f1111f130e121f,0x3e51c1d1f117de6f,0x4f1111f13341f511,0xb4ff1fb4f511b4fb,0xe02e15e6de155b4f,0x4f088e0fc4f794fa,0xc06d8dd4fa102114,0x1e01067f04b065c2,0xd1e8e4f77f00e22f,0x77f006c0e0388fc8,0xe087f010e0221e8,0x6c3341f6d06e2f6,0x10019b0664d63d2e,0x3f7cf2f0e2f4f103,0xe7c01101000e5bb0,0xf13f0111b10061f1,0x7f7c7c23f05f22d0,0x5f20e1330e191f19,0x2e100e12e700121,0x1e0a7f01e139911e,0xe0114400125f1e4,0x31121f35f40e00e1,0x5f111e41e0441e09,0xcb0e1313901125f3,0x220cbcbfb33f33cb,0x54f2ecb55fcb45f0,0x4b4b0114465f3e1,0x22a2f2210200225e,0x3f75f27e0113e3bf,0x220023f2230211f3,0x5f85f285f85f10e0,0xa5f3ce01002e85f9,0x1e1de001fe63d1f3,0x1e1be0de101e12e7,0xf0e31e05e11e41e0,0x70e3d7fc7f364fb7,0x6e50e3743f1e711e,0x1e50e00e1332e6,0x42fa5f15132f0033,0x133f7fe7f1e3653f,0x3342fd3f81e70e01,0x318f08f0e30e83e0,0x332e63c3f28f0e,0xe12e72e8134bf0e3,0x1e3001e8324f0e00,0x30e13e702202e1,0x11030e10e70e50e3,0xf7c5f0e2b5f017c0,0xe133130e01e3dbd5,0xe5f30030e13e7030,0xb1a0ff5f0e3220e3,0xe138f38f3e5406fc,0x2f48f02201e1d2f1,0xf1e63e12e38f52f5,0xf001e601f0dd4fc4,0xe00e6e2fbe60e0e4,0xe0800eb0090f17f7,0x858f58f3e851f810,0x1e58f3e452f52f,0x4f1e50e01e48002f,0x10e364e01e65e50a,0xf2e5e3ff3fe1f550,0xc2f01102b442e55b,0xd44f7e48e0158835,0x1e68e067f7c1555,0xe1374f160010ab1e,0x54fde41e05e44e01,0xe41e0111e42e03e1,0x1268f132f0e41e15,0x1e61e1688f078f1d,0xf30e02e18e62e101,0xe7f008f55137d332,0xfb2f6bf5e01e64e0,0xb0c7b43f3e02e6b2,0xc2ba45f98f0e7ba7,0x8f88f0eaaca8f0ce,0x71f3b3bc8fb0f3cb,0xf53f1e52f7beca7b,0xbe8f3b06f5c00fd8,0x8f7b1eb2f55f65f3,0x7bf0ec0f7b10f7bf,0xfc0f9bf72f30f8bf,0xccc0fc0f09f82fc0,0x10e4001e1014c8f1,0xf52fabf1e03e10e0,0xe10e31e01e13e452,0x19f5e41e01e42e01,0x9f20080f26f016f1,0x2202031f136f1440,0x201113fe5f16d8f0,0x139fa29f6f8f0220,0xfdb8f0278f31f13f,0xf0e130e1cbffdbbf,0xf311cb22f22f8d42,0xbc63f01122f1146,0xe12e22fe8f22f98f,0xe012f5f049f116f5,0x6220e61e10e01e10,0x3584f6611e26659f,0xdbf4e52237f0220e,0x1217c22081f2e23e,0x21e69f1169f69f5e,0x413e053f6f32e102,0xf2231c7fde45e04e,0x1e56f7e1210223e0,0x2d001e11e56f1e1,0xf1049f0e04b0e40e,0x602d03e4b092f126,0xf0e03031e42e4b4e,0x63f18c76f0066f66,0x4b4b66f66f33f0f1,0x3d5579f3e4b1e66f,0x23e5289ff2f55c5f,0xe299f220e62e28b2,0xf550fa9f29f529c0,0xbf86f4d62b9f26f1,0xf20bc9f0b2b3fbde,0x8b1edd0eb2f2e595,0xb0b2dc0e259f220e,0x2d5f0fbf055d9f20,0x6f96f14e01e503f2,0x2e96f99f96f20e19,0xe00cf3e0140f39f1,0x19f100fe47e01e40,0x44e01ed326f3170f,0x44e91f6e64ea1f5e,0xf363f36c76f146f4,0xfa6f112e80e10005,0xa6fc9fa6f89f11a6,0xf27c4e12cf11cf2e,0x2f52f2fdfd1e5263,0xf11010e20222efd5,0xe12e7e0f2230e1d7,0xf5e11e56f9e115f1,0x3e5276f0e2300536,0xf0e2b6fb6f2211e2,0x2f322b6fb6fb9fb6,0x2e70e018f037d33,0xfe01e63cf64e0f7f,0x4f3b5f36d36f1100,0xf068f33f46f1c1cf,0x11ca8f030032f060,0x1c79f4c16f1c1c1e,0x1e0b1fd9f1c1ca9f,0x1f3e4e9fcd4cfc6f,0xe43e91f8e67e00ea,0x3]) s35_cfg (s35_l_5) s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
set_option maxHeartbeats 0 in
theorem s35_n_6 : 117 = s35_d_6.length := by decide +kernel
def s35_d_7 : List (List Nat) := [[w46,w137,w163,w199,w255,w275],[w51,w137,w163,w199,w255,w275],[w60,w137,w163,w199,w255,w275],[w70,w137,w163,w199,w255,w275],[w75,w137,w163,w199,w255,w275],[w81,w137,w163,w199,w255,w275],[w83,w137,w163,w199,w255,w275],[w86,w137,w163,w199,w255,w275],[w97,w137,w163,w199,w255],[w97,w137,w163,w199,w255,w275],[w112,w137,w163,w199,w255,w275],[w118,w137,w163,w199,w255,w275],[w132,w137,w163,w199,w255,w275],[w137,w155,w163,w199,w255,w275],[w137,w162,w163,w199,w255,w275],[w137,w163,w195,w199,w255,w275],[w137,w163,w198,w199,w255,w275],[w137,w163,w199,w229,w255,w275],[w137,w163,w199,w240,w255,w275],[w137,w163,w199,w255,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 117) (nx := s35_x_6) (decHints s35_P 809 [0xb215ab565f5130e0,0xb99cd2005e62f9de,0x3c1f3d5f0b1f06b6,0xd6b2e70bb0eb2005,0xe62f1e50db06bb,0x9b0e09c1e6006b6b,0xf0e1e3f0e10e62f0,0xb7e15ef9f8b2e113,0x2e11ef9f02200e1f,0x4e12e67e103e12d,0x5f0e005f0e045f0e,0x12c3c18e41e10e09,0xc0e00e93e409b1e0,0x3e09e40e93e40e0b,0xf5fd0f03a0c1d0e1,0xf1035ead072fab3,0x1a7f071f82f11915,0x3dc30d31cc10c1d1,0x14cb0f140f132ead,0xad1e10ead1a0f1ec,0xf0e01ead2c11fc1e,0xbe68b00e9f0e055,0xe08c001a0f51f12e,0x2e615e010f001e60,0x2e100115e03e66e0,0x13e41e01e15e47e0,0x1a1e1be08e12e00e,0xe15e12f00e1c5f3e,0xe12ff0f5541f1cca,0xf5e121f1131f2e11,0xd005e11e12f1e112,0x6a5e610e015f0e09,0x1fd1f2e00e697f2e,0x1e60bb2e0f0fdc0,0xe01e60e07d2e05d0,0x81f0e0f00e96e66,0xc031f4c3d5c0e42e,0xf02d6d01e73f0db6,0x10e035f02e15e73,0x41e01b0f4d15e48e,0xe01e94e41e03e94e,0x4fe5f4e1ad112e4d,0x2e15e0afb3f01e1a,0x5532e1ed161f2e19,0xaf9e15c1e12e7d1f,0x3f1e062f005e11e0,0x99ce611f11e0f3fc,0x3f041f323f38d2e0,0xe64e0f2f02e72e00,0xe0c4f02e100fe01,0x13d2f173f5e48e01,0x2fe42e02e92e41e0,0x1e10090f028f0e00,0x9ae60e10e02e15e6,0x1fe06e610a2f2e09,0x1e01e10070f064f0,0x45e01e10e00e13e4,0xc1d1ed1be0ce15e,0xa01fc1f53f23f2e1,0x1d3d4d186f1d2f3e,0x1ffb104f42f10cad,0xf24f033f1e12ea15,0xa5fa060f20f30f02,0xf1e10b7f5ead3fa,0x11ea3c1143f1ea08,0xf0b5f0e01fc43f,0xf1e00e93e409c3e0,0x6f1e0ac01094f0e4,0xfe42e95e40e0c,0x3f050d53f5447e,0x75f4b01e9d2e0eb2,0x158c02c2f206c04b,0xe9d592f51202f2,0x3e9deb62f224b4b,0xd0e01e4b005e9d1e,0x21f1ec04f42f10e9,0x225ff4f7d02c2f20,0x1e8be1ff1fab202f,0xe0110106d01e2f10,0xb1e10ea1f111e8b2,0x6f8bbc0e0c6f03e8,0xf048f05e8b87f8b0,0xe8b0e0911b0e1d4,0xbd75ff2f140f86f1,0xe2f1973f91ed6f5d,0xd6f1e10ed6f110f1,0x9e91e]) s35_cfg (s35_l_6) s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 20 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 20) (nx := s35_x_7) (decHints s35_P 34 [0x1b2c00f9cbb30feb,0xbd9bc92d1e83fb1f,0xc1e83fdbab3cfbcd,0x9920f1e83fc1f99a,0x1e83f9b]) s35_cfg (s35_l_7) s35_n_7 rfl (by decide +kernel)
def s35_x_8 := toC16 s35_d_8
theorem s35_n_8 : 1 = s35_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 10995706271387654296
def s36_R : List Nat := [0,1,2]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s36_s_0
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x1e0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 12513442504628546984
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s37_B s36_B s36_L (by decide +kernel)
def s37_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s37_s_0
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,5,7,8,10,11,13,15],[0,1,2,4,6,9,12,14])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := s37_t.mts.map (Nat.pow 2)
def s37_QM : List Nat := s37_t.xts.map (Nat.pow 2)
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x5e0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 1 = s37_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 9114861777597660798
def s38_R : List Nat := [0,1,2]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (11068046444225730969,3,[0,2],false) := mkEqSlice (src := 0) (dst := 1) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (11936128518282651045,3,[0,1],false) := mkEqSlice (src := 0) (dst := 2) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (14106333703424951235,3,[0,1],false) := mkEqSlice (src := 1) (dst := 2) s38_B s3_B s3_L (by decide +kernel)
def s38_Z : List SliceD := [(11068046444225730969,3,[0,2],false),(11936128518282651045,3,[0,1],false),(14106333703424951235,3,[0,1],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s38_s_0
  · exact s38_s_1
  · exact s38_s_2
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := s38_t.mts.map (Nat.pow 2)
def s38_QM : List Nat := s38_t.xts.map (Nat.pow 2)
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 3 3 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,2,3,6,4,7,5,8]]
def s38_d_3 : List (List Nat) := [[w112,w137,w163,w199],[w118,w137,w163,w199],[w137,w155,w163,w199],[w137,w163,w195,w199],[w137,w163,w199,w229],[w137,w163,w199,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 6 [0x210210]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 6 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w137,w163,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 6) (nx := s38_x_3) (decHints s38_P 12 [0x228711650043]) s38_cfg (s38_l_3) s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 1 = s38_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 8822123334984432238
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (14699973487531969536,3,[0,2],false) := mkSlice (w := 10) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (67555025218437360,3,[0,1],false) := mkSlice (w := 4) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (11068046444225730969,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s39_B s14_B s14_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14699973487531969536,3,[0,2],false),(67555025218437360,3,[0,1],false),(11068046444225730969,4,[0,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s39_s_0
  · exact s39_s_1
  · exact s39_s_2
  · exact s39_s_3
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,5,6,9,11,12,13,14],[0,4,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := s39_t.mts.map (Nat.pow 2)
def s39_QM : List Nat := s39_t.xts.map (Nat.pow 2)
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,1,2,3,4,5,8,7,10,9,6,11,12]]
def s39_d_4 : List (List Nat) := [[w83,w93,w137,w163,w199],[w83,w137,w155,w199,w255],[w85,w137,w163,w199,w255],[w86,w137,w155,w163,w255],[w86,w137,w163,w199,w262],[w110,w137,w163,w199,w255],[w117,w137,w163,w199,w255],[w137,w152,w163,w199,w255],[w137,w163,w182,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 4 [0x112]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 9 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w83,w137,w163,w199,w255],[w86,w137,w163,w199,w255],[w93,w137,w163,w199],[w112,w137,w163,w199,w255],[w118,w137,w163,w199,w255],[w137,w155,w163,w199,w255],[w137,w163,w199,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 9) (nx := s39_x_4) (decHints s39_P 104 [0x1e30e100b0032211,0x21e0228113001541,0x1127e00e107060e0,0x21e1090021e35e04,0xa110e2110e20e100,0x2000e23e00e12002,0x4e10e017051321b,0xbe10e060026e13e]) s39_cfg (s39_l_4) s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 7 = s39_d_5.length := rfl
def s39_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 7) (nx := s39_x_5) (decHints s39_P 21 [0x9a0181050064117,0x1e02e10]) s39_cfg (s39_l_5) s39_n_5 rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 1 = s39_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 6507237804165978702
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s40_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s40_B s3_B s3_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],true),(3674993371882992384,3,[0,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  simp only [s40_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s40_s_0
  · exact s40_s_1
  · exact s40_s_2
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(2,2,0)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,6,9,11,12,14],[0,4,5,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := s40_t.mts.map (Nat.pow 2)
def s40_QM : List Nat := s40_t.xts.map (Nat.pow 2)
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,2,3,1,6,4,5]]
def s40_d_4 : List (List Nat) := [[w86,w137,w163,w199,w255],[w93,w137,w163,w199],[w137,w163,w199,w229,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 6 [0x110200]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 3 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 3) (nx := s40_x_4) (decHints s40_P 13 [0xbe061e01514102e3]) s40_cfg (s40_l_4) s40_n_4 rfl (by decide +kernel)
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 1 = s40_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 5651540818065772142
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s41_B s22_B s22_L (by decide +kernel)
def s41_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  simp only [s41_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s41_s_0
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,2,3,5,6,9,10,11,14],[0,4,7,8,12,13,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := s41_t.mts.map (Nat.pow 2)
def s41_QM : List Nat := s41_t.xts.map (Nat.pow 2)
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x5e0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 1 = s41_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 5362180126713465450
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s42_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s42_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (57421771435671756,3,[0,2],false) := mkSlice (w := 2) s42_B s3_B s3_L (by decide +kernel)
def s42_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(57421771435671756,3,[0,2],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  simp only [s42_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s42_s_0
  · exact s42_s_1
  · exact s42_s_2
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,3,5,6,9,11,14],[0,2,4,7,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := s42_t.mts.map (Nat.pow 2)
def s42_QM : List Nat := s42_t.xts.map (Nat.pow 2)
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 3 3 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0,1,2]]
def s42_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 14 [0xe03e1221e01e11e0,0x117]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 1 = s42_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T : Nat := 6808983583474998910
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s43_B s38_B s38_L (by decide +kernel)
def s43_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  simp only [s43_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s43_s_0
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,14],[0,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := s43_t.mts.map (Nat.pow 2)
def s43_QM : List Nat := s43_t.xts.map (Nat.pow 2)
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0xcfe0]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 1 = s43_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T : Nat := 6516245140861770350
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s44_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s44_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (67555025218437360,3,[0,1],false) := mkSlice (w := 4) s44_B s3_B s3_L (by decide +kernel)
def s44_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],true),(3674993371882992384,3,[0,2],false),(67555025218437360,3,[0,1],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  simp only [s44_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s44_s_0
  · exact s44_s_1
  · exact s44_s_2
  · exact s44_s_3
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,2,3,5,6,9,11,12,14],[0,4,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := s44_t.mts.map (Nat.pow 2)
def s44_QM : List Nat := s44_t.xts.map (Nat.pow 2)
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[1,0,2,3,6,5,7,4]]
def s44_d_5 : List (List Nat) := [[w22,w137,w199,w255],[w86,w137,w163,w199,w255],[w118,w137,w163,w199,w255],[w137,w199,w255,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 35 [0x21e1220330de18e0,0xe125e120330e22e1,0x5e0116e010e07]) s44_cfg (LevelN_nil true s44_T 4) rfl rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 4 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 4) (nx := s44_x_5) (decHints s44_P 24 [0x3110100151140330,0x1e1070600]) s44_cfg (s44_l_5) s44_n_5 rfl (by decide +kernel)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 1 = s44_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def s45_T : Nat := 6519609646443548270
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s45_B s39_B s39_L (by decide +kernel)
def s45_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  simp only [s45_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s45_s_0
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,2,3,5,6,9,10,11,14,17,19,20,21,22,25,27,28,30],[0,4,7,8,12,13,15,16,18,23,24,26,29,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := s45_t.mts.map (Nat.pow 2)
def s45_QM : List Nat := s45_t.xts.map (Nat.pow 2)
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_7 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 2 [0x1efe0]) s45_cfg (LevelN_nil true s45_T 6) rfl rfl (by decide +kernel)
def s45_x_7 := toC16 s45_d_7
theorem s45_n_7 : 1 = s45_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 8 := lowSearch s45_B s45_l_7 (by decide +kernel)

def s46_T : Nat := 12577619778586062476
def s46_R : List Nat := [0,1,2,3]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
def s46_Z : List SliceD := []
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := fun _ h => by cases h
def s46_C : List (Nat × List (Nat × Nat × Nat)) := []
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[2,3,7,9,10,11,13,15],[0,1,4,5,6,8,12,14])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := s46_t.mts.map (Nat.pow 2)
def s46_QM : List Nat := s46_t.xts.map (Nat.pow 2)
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := []
def s46_d_3 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_3 : LevelN true s46_T 3 s46_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 0 []) s46_cfg (LevelN_nil true s46_T 2) rfl rfl (by decide +kernel)
def s46_x_3 := toC16 s46_d_3
theorem s46_n_3 : 1 = s46_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 4 := lowSearch s46_B s46_l_3 (by decide +kernel)

def s47_T : Nat := 4214870615087004286
def s47_R : List Nat := [0,1,2,3]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s47_B s38_B s38_L (by decide +kernel)
def s47_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  simp only [s47_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s47_s_0
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,2,3,4,5,6,9,11,12,13],[0,7,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := s47_t.mts.map (Nat.pow 2)
def s47_QM : List Nat := s47_t.xts.map (Nat.pow 2)
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0xafe0]) s47_cfg (LevelN_nil true s47_T 4) rfl rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 1 = s47_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 6 := lowSearch s47_B s47_l_5 (by decide +kernel)

def s48_T : Nat := 747045987207219806
def s48_R : List Nat := [0,1,2,3]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s48_B s5_B s5_L (by decide +kernel)
def s48_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  simp only [s48_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s48_s_0
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[1,2,3,4,6,9,11],[0,5,7,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := s48_t.mts.map (Nat.pow 2)
def s48_QM : List Nat := s48_t.xts.map (Nat.pow 2)
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0]]
def s48_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 2 [0x5e0]) s48_cfg (LevelN_nil true s48_T 3) rfl rfl (by decide +kernel)
def s48_x_4 := toC16 s48_d_4
theorem s48_n_4 : 1 = s48_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 5 := lowSearch s48_B s48_l_4 (by decide +kernel)

def s49_T : Nat := 736912733424454202
def s49_R : List Nat := [0,1,2,3]
def s49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s49_B s6_B s6_L (by decide +kernel)
def s49_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  simp only [s49_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s49_s_0
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[1,3,4,5,9,11],[0,2,6,7,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := s49_t.mts.map (Nat.pow 2)
def s49_QM : List Nat := s49_t.xts.map (Nat.pow 2)
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0]]
def s49_d_3 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_3 : LevelN true s49_T 3 s49_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 1 [0x0]) s49_cfg (LevelN_nil true s49_T 2) rfl rfl (by decide +kernel)
def s49_x_3 := toC16 s49_d_3
theorem s49_n_3 : 1 = s49_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 4 := lowSearch s49_B s49_l_3 (by decide +kernel)

def s50_T : Nat := 2766941241238496870
def s50_R : List Nat := [0,1,2,3]
def s50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s50_B s5_B s5_L (by decide +kernel)
def s50_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  simp only [s50_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s50_s_0
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[1,2,5,6,9,10,13],[0,3,4,7,8,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := s50_t.mts.map (Nat.pow 2)
def s50_QM : List Nat := s50_t.xts.map (Nat.pow 2)
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[0]]
def s50_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_4 : LevelN true s50_T 4 s50_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 2 [0xae0]) s50_cfg (LevelN_nil true s50_T 3) rfl rfl (by decide +kernel)
def s50_x_4 := toC16 s50_d_4
theorem s50_n_4 : 1 = s50_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 5 := lowSearch s50_B s50_l_4 (by decide +kernel)

def s51_T : Nat := 1026273424776760894
def s51_R : List Nat := [0,1,2,3]
def s51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s51_s_0 : SliceProp true s51_R s51_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s51_B s5_B s5_L (by decide +kernel)
def s51_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s51_Z_ok : ∀ s ∈ s51_Z, SliceProp true s51_R s51_T s := by
  intro s hs
  simp only [s51_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s51_s_0
def s51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s51_t : Tabs := (s51_C.map (mkCut true s51_Z),[],[[]],[1,2,3,4,5,9,10,11],[0,6,7,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s51_tp : TabsP true s51_R s51_T s51_t := mkTabsP (cutsGood s51_Z_ok (by decide +kernel)) (by decide +kernel)
def s51_PM : List Nat := s51_t.mts.map (Nat.pow 2)
def s51_QM : List Nat := s51_t.xts.map (Nat.pow 2)
def s51_C16 := toC16 s51_t.cuts
def s51_K16 := toC16 (s51_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s51_cfg : DagCfg true s51_R s51_T s51_E s51_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s51_PM s51_QM s51_C16 s51_K16 := mkDagCfg s51_B s51_tp (by decide +kernel)
def s51_P : List (List Nat) := [[0]]
def s51_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s51_l_4 : LevelN true s51_T 4 s51_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s51_P 2 [0x5e0]) s51_cfg (LevelN_nil true s51_T 3) rfl rfl (by decide +kernel)
def s51_x_4 := toC16 s51_d_4
theorem s51_n_4 : 1 = s51_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s51_L : LowN true s51_R s51_T 5 := lowSearch s51_B s51_l_4 (by decide +kernel)

def s52_T : Nat := 737005384458985086
def s52_R : List Nat := [0,1,2,3,4]
def s52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s52_s_0 : SliceProp true s52_R s52_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s52_B s47_B s47_L (by decide +kernel)
def s52_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s52_Z_ok : ∀ s ∈ s52_Z, SliceProp true s52_R s52_T s := by
  intro s hs
  simp only [s52_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s52_s_0
def s52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s52_t : Tabs := (s52_C.map (mkCut true s52_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,14,17,19,20,21,25,27],[0,7,8,13,15,16,18,22,23,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s52_tp : TabsP true s52_R s52_T s52_t := mkTabsP (cutsGood s52_Z_ok (by decide +kernel)) (by decide +kernel)
def s52_PM : List Nat := s52_t.mts.map (Nat.pow 2)
def s52_QM : List Nat := s52_t.xts.map (Nat.pow 2)
def s52_C16 := toC16 s52_t.cuts
def s52_K16 := toC16 (s52_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s52_cfg : DagCfg true s52_R s52_T s52_E s52_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s52_PM s52_QM s52_C16 s52_K16 := mkDagCfg s52_B s52_tp (by decide +kernel)
def s52_P : List (List Nat) := [[0]]
def s52_d_6 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s52_l_6 : LevelN true s52_T 6 s52_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s52_P 2 [0x1cfe0]) s52_cfg (LevelN_nil true s52_T 5) rfl rfl (by decide +kernel)
def s52_x_6 := toC16 s52_d_6
theorem s52_n_6 : 1 = s52_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s52_L : LowN true s52_R s52_T 7 := lowSearch s52_B s52_l_6 (by decide +kernel)

def s53_T : Nat := 8608199088459380598
def s53_R : List Nat := [0,1,2,3]
def s53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s53_s_0 : SliceProp true s53_R s53_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s53_B s20_B s20_L (by decide +kernel)
def s53_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s53_Z_ok : ∀ s ∈ s53_Z, SliceProp true s53_R s53_T s := by
  intro s hs
  simp only [s53_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s53_s_0
def s53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s53_t : Tabs := (s53_C.map (mkCut true s53_Z),[],[[]],[1,2,4,5,6,8,9,10,12,13,14],[0,3,7,11,15])
set_option maxHeartbeats 0 in
theorem s53_tp : TabsP true s53_R s53_T s53_t := mkTabsP (cutsGood s53_Z_ok (by decide +kernel)) (by decide +kernel)
def s53_PM : List Nat := s53_t.mts.map (Nat.pow 2)
def s53_QM : List Nat := s53_t.xts.map (Nat.pow 2)
def s53_C16 := toC16 s53_t.cuts
def s53_K16 := toC16 (s53_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s53_cfg : DagCfg true s53_R s53_T s53_E s53_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s53_PM s53_QM s53_C16 s53_K16 := mkDagCfg s53_B s53_tp (by decide +kernel)
def s53_P : List (List Nat) := [[0]]
def s53_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s53_l_4 : LevelN true s53_T 4 s53_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s53_P 2 [0xae0]) s53_cfg (LevelN_nil true s53_T 3) rfl rfl (by decide +kernel)
def s53_x_4 := toC16 s53_d_4
theorem s53_n_4 : 1 = s53_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s53_L : LowN true s53_R s53_T 5 := lowSearch s53_B s53_l_4 (by decide +kernel)

def s54_T : Nat := 6086144813637719158
def s54_R : List Nat := [0,1,2,3]
def s54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s54_s_0 : SliceProp true s54_R s54_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s54_B s22_B s22_L (by decide +kernel)
def s54_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s54_Z_ok : ∀ s ∈ s54_Z, SliceProp true s54_R s54_T s := by
  intro s hs
  simp only [s54_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s54_s_0
def s54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s54_t : Tabs := (s54_C.map (mkCut true s54_Z),[],[[]],[1,2,4,5,6,10,12,14],[0,3,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s54_tp : TabsP true s54_R s54_T s54_t := mkTabsP (cutsGood s54_Z_ok (by decide +kernel)) (by decide +kernel)
def s54_PM : List Nat := s54_t.mts.map (Nat.pow 2)
def s54_QM : List Nat := s54_t.xts.map (Nat.pow 2)
def s54_C16 := toC16 s54_t.cuts
def s54_K16 := toC16 (s54_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s54_cfg : DagCfg true s54_R s54_T s54_E s54_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s54_PM s54_QM s54_C16 s54_K16 := mkDagCfg s54_B s54_tp (by decide +kernel)
def s54_P : List (List Nat) := [[0]]
def s54_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s54_l_4 : LevelN true s54_T 4 s54_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s54_P 2 [0x5e0]) s54_cfg (LevelN_nil true s54_T 3) rfl rfl (by decide +kernel)
def s54_x_4 := toC16 s54_d_4
theorem s54_n_4 : 1 = s54_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s54_L : LowN true s54_R s54_T 5 := lowSearch s54_B s54_l_4 (by decide +kernel)

def s55_T : Nat := 6158203507204052342
def s55_R : List Nat := [0,1,2,3]
def s55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s55_s_0 : SliceProp true s55_R s55_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s55_B s21_B s21_L (by decide +kernel)
def s55_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s55_Z_ok : ∀ s ∈ s55_Z, SliceProp true s55_R s55_T s := by
  intro s hs
  simp only [s55_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s55_s_0
def s55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s55_t : Tabs := (s55_C.map (mkCut true s55_Z),[],[[]],[1,2,4,5,6,8,10,12,14],[0,3,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s55_tp : TabsP true s55_R s55_T s55_t := mkTabsP (cutsGood s55_Z_ok (by decide +kernel)) (by decide +kernel)
def s55_PM : List Nat := s55_t.mts.map (Nat.pow 2)
def s55_QM : List Nat := s55_t.xts.map (Nat.pow 2)
def s55_C16 := toC16 s55_t.cuts
def s55_K16 := toC16 (s55_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s55_cfg : DagCfg true s55_R s55_T s55_E s55_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s55_PM s55_QM s55_C16 s55_K16 := mkDagCfg s55_B s55_tp (by decide +kernel)
def s55_P : List (List Nat) := [[0]]
def s55_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s55_l_4 : LevelN true s55_T 4 s55_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s55_P 2 [0x8e0]) s55_cfg (LevelN_nil true s55_T 3) rfl rfl (by decide +kernel)
def s55_x_4 := toC16 s55_d_4
theorem s55_n_4 : 1 = s55_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s55_L : LowN true s55_R s55_T 5 := lowSearch s55_B s55_l_4 (by decide +kernel)

def s56_T : Nat := 8538392229066995326
def s56_R : List Nat := [0,1,2,3]
def s56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s56_s_0 : SliceProp true s56_R s56_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s56_B s38_B s38_L (by decide +kernel)
def s56_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s56_Z_ok : ∀ s ∈ s56_Z, SliceProp true s56_R s56_T s := by
  intro s hs
  simp only [s56_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s56_s_0
def s56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s56_t : Tabs := (s56_C.map (mkCut true s56_Z),[],[[]],[1,2,3,4,5,6,9,10,12,13,14],[0,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s56_tp : TabsP true s56_R s56_T s56_t := mkTabsP (cutsGood s56_Z_ok (by decide +kernel)) (by decide +kernel)
def s56_PM : List Nat := s56_t.mts.map (Nat.pow 2)
def s56_QM : List Nat := s56_t.xts.map (Nat.pow 2)
def s56_C16 := toC16 s56_t.cuts
def s56_K16 := toC16 (s56_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s56_cfg : DagCfg true s56_R s56_T s56_E s56_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s56_PM s56_QM s56_C16 s56_K16 := mkDagCfg s56_B s56_tp (by decide +kernel)
def s56_P : List (List Nat) := [[0]]
def s56_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s56_l_5 : LevelN true s56_T 5 s56_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s56_P 2 [0xcfe0]) s56_cfg (LevelN_nil true s56_T 4) rfl rfl (by decide +kernel)
def s56_x_5 := toC16 s56_d_5
theorem s56_n_5 : 1 = s56_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s56_L : LowN true s56_R s56_T 6 := lowSearch s56_B s56_l_5 (by decide +kernel)

def s57_T : Nat := 8591310332154771258
def s57_R : List Nat := [0,1,2,3]
def s57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s57_B : baseOK s57_T s57_R s57_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s57_s_0 : SliceProp true s57_R s57_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s57_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s57_s_1 : SliceProp true s57_R s57_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s57_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s57_s_2 : SliceProp true s57_R s57_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s57_B s18_B s18_L (by decide +kernel)
def s57_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s57_Z_ok : ∀ s ∈ s57_Z, SliceProp true s57_R s57_T s := by
  intro s hs
  simp only [s57_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s57_s_0
  · exact s57_s_1
  · exact s57_s_2
def s57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)])]
def s57_t : Tabs := (s57_C.map (mkCut true s57_Z),[],[[]],[1,3,4,5,8,9,10,12,13,14],[0,2,6,7,11,15])
set_option maxHeartbeats 0 in
theorem s57_tp : TabsP true s57_R s57_T s57_t := mkTabsP (cutsGood s57_Z_ok (by decide +kernel)) (by decide +kernel)
def s57_PM : List Nat := s57_t.mts.map (Nat.pow 2)
def s57_QM : List Nat := s57_t.xts.map (Nat.pow 2)
def s57_C16 := toC16 s57_t.cuts
def s57_K16 := toC16 (s57_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s57_cfg : DagCfg true s57_R s57_T s57_E s57_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s57_PM s57_QM s57_C16 s57_K16 := mkDagCfg s57_B s57_tp (by decide +kernel)
def s57_P : List (List Nat) := [[1,5,2,3,4,0,6]]
def s57_d_3 : List (List Nat) := [[w137,w161,w255,w269],[w137,w163,w262,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s57_l_3 : LevelN true s57_T 3 s57_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s57_P 0 []) s57_cfg (LevelN_nil true s57_T 2) rfl rfl (by decide +kernel)
def s57_x_3 := toC16 s57_d_3
theorem s57_n_3 : 2 = s57_d_3.length := rfl
def s57_d_4 : List (List Nat) := [[w20,w137,w163,w199,w255],[w137,w163,w199,w255,w262],[w137,w163,w255,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s57_l_4 : LevelN true s57_T 4 s57_d_4 := levelStep_fast (nl := 2) (nx := s57_x_3) (decHints s57_P 9 [0x3432211]) s57_cfg (s57_l_3) s57_n_3 rfl (by decide +kernel)
def s57_x_4 := toC16 s57_d_4
theorem s57_n_4 : 3 = s57_d_4.length := rfl
def s57_d_5 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s57_l_5 : LevelN true s57_T 5 s57_d_5 := levelStep_fast (nl := 3) (nx := s57_x_4) (decHints s57_P 15 [0x6005e524121e01e5,0xe0]) s57_cfg (s57_l_4) s57_n_4 rfl (by decide +kernel)
def s57_x_5 := toC16 s57_d_5
theorem s57_n_5 : 1 = s57_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s57_L : LowN true s57_R s57_T 6 := lowSearch s57_B s57_l_5 (by decide +kernel)

def s58_T : Nat := 8519251638588438074
def s58_R : List Nat := [0,1,2,3]
def s58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s58_s_0 : SliceProp true s58_R s58_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s58_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s58_s_1 : SliceProp true s58_R s58_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s58_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s58_s_2 : SliceProp true s58_R s58_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s58_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s58_s_3 : SliceProp true s58_R s58_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s58_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s58_s_4 : SliceProp true s58_R s58_T (11068046444225730969,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s58_B s22_B s22_L (by decide +kernel)
def s58_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false),(868082074056920076,3,[0,3],false),(1080880403494997760,3,[0,1],false),(11068046444225730969,4,[0,2,3],false)]
theorem s58_Z_ok : ∀ s ∈ s58_Z, SliceProp true s58_R s58_T s := by
  intro s hs
  simp only [s58_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s58_s_0
  · exact s58_s_1
  · exact s58_s_2
  · exact s58_s_3
  · exact s58_s_4
def s58_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(4,[])]
def s58_t : Tabs := (s58_C.map (mkCut true s58_Z),[],[[]],[1,3,4,5,9,10,12,13,14],[0,2,6,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s58_tp : TabsP true s58_R s58_T s58_t := mkTabsP (cutsGood s58_Z_ok (by decide +kernel)) (by decide +kernel)
def s58_PM : List Nat := s58_t.mts.map (Nat.pow 2)
def s58_QM : List Nat := s58_t.xts.map (Nat.pow 2)
def s58_C16 := toC16 s58_t.cuts
def s58_K16 := toC16 (s58_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s58_cfg : DagCfg true s58_R s58_T s58_E s58_t 5 5 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s58_PM s58_QM s58_C16 s58_K16 := mkDagCfg s58_B s58_tp (by decide +kernel)
def s58_P : List (List Nat) := [[0,1,2,3,6,5,4,11,7,12,8,9,10,13]]
def s58_d_3 : List (List Nat) := [[w137,w158,w161,w235],[w137,w163,w190,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s58_l_3 : LevelN true s58_T 3 s58_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s58_P 1 [0x0]) s58_cfg (LevelN_nil true s58_T 2) rfl rfl (by decide +kernel)
def s58_x_3 := toC16 s58_d_3
theorem s58_n_3 : 2 = s58_d_3.length := rfl
def s58_d_4 : List (List Nat) := [[w72,w137,w158,w163,w199],[w84,w137,w163,w199,w255],[w115,w137,w163,w199,w255],[w137,w158,w163,w190,w199],[w137,w158,w163,w235],[w137,w163,w190,w199,w255],[w137,w163,w210,w255],[w137,w163,w223,w255],[w137,w163,w235,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s58_l_4 : LevelN true s58_T 4 s58_d_4 := levelStep_fast (nl := 2) (nx := s58_x_3) (decHints s58_P 24 [0x1e050e0224420202,0x1e011211233]) s58_cfg (s58_l_3) s58_n_3 rfl (by decide +kernel)
def s58_x_4 := toC16 s58_d_4
theorem s58_n_4 : 9 = s58_d_4.length := rfl
def s58_d_5 : List (List Nat) := [[w22,w137,w163,w199],[w46,w137,w163,w199,w255],[w83,w137,w163,w199,w255],[w93,w137,w163,w199,w255],[w112,w137,w163,w199,w255],[w128,w137,w163,w199,w255],[w137,w158,w163,w199],[w137,w158,w163,w199,w255],[w137,w163,w199,w229,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s58_l_5 : LevelN true s58_T 5 s58_d_5 := levelStep_fast (nl := 9) (nx := s58_x_4) (decHints s58_P 122 [0x30e02e1305fe03e1,0x1e07066333e00e13,0x8002111e01e62112,0xe12112211220e10,0xe030e021121e01e6,0x221e191204000e31,0xe16e025a21222e1,0x22112231b26e00b0,0x136e0118e02b0200,0x3e135e03e]) s58_cfg (s58_l_4) s58_n_4 rfl (by decide +kernel)
def s58_x_5 := toC16 s58_d_5
theorem s58_n_5 : 9 = s58_d_5.length := rfl
def s58_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s58_l_6 : LevelN true s58_T 6 s58_d_6 := levelStep_fast (nl := 9) (nx := s58_x_5) (decHints s58_P 24 [0x1a111b042b08000b,0xe100510790e0]) s58_cfg (s58_l_5) s58_n_5 rfl (by decide +kernel)
def s58_x_6 := toC16 s58_d_6
theorem s58_n_6 : 1 = s58_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s58_L : LowN true s58_R s58_T 7 := lowSearch s58_B s58_l_6 (by decide +kernel)

def s59_T : Nat := 8520377555675412030
def s59_R : List Nat := [0,1,2,3]
def s59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s59_s_0 : SliceProp true s59_R s59_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s59_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s59_s_1 : SliceProp true s59_R s59_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s59_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s59_s_2 : SliceProp true s59_R s59_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s59_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s59_s_3 : SliceProp true s59_R s59_T (11068046444225730969,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s59_B s22_B s22_L (by decide +kernel)
def s59_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true),(23925738098196565,3,[1,2],false),(1080880403494997760,3,[0,1],false),(11068046444225730969,4,[0,2,3],false)]
theorem s59_Z_ok : ∀ s ∈ s59_Z, SliceProp true s59_R s59_T s := by
  intro s hs
  simp only [s59_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s59_s_0
  · exact s59_s_1
  · exact s59_s_2
  · exact s59_s_3
def s59_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def s59_t : Tabs := (s59_C.map (mkCut true s59_Z),[],[[]],[1,2,3,4,5,9,10,12,13,14],[0,6,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s59_tp : TabsP true s59_R s59_T s59_t := mkTabsP (cutsGood s59_Z_ok (by decide +kernel)) (by decide +kernel)
def s59_PM : List Nat := s59_t.mts.map (Nat.pow 2)
def s59_QM : List Nat := s59_t.xts.map (Nat.pow 2)
def s59_C16 := toC16 s59_t.cuts
def s59_K16 := toC16 (s59_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s59_cfg : DagCfg true s59_R s59_T s59_E s59_t 4 4 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s59_PM s59_QM s59_C16 s59_K16 := mkDagCfg s59_B s59_tp (by decide +kernel)
def s59_P : List (List Nat) := [[1,0,2,3,4,6,5,8,10,7,9,12,11]]
def s59_d_4 : List (List Nat) := [[w22,w83,w137,w163,w199],[w51,w137,w158,w163,w199],[w51,w137,w163,w229,w255],[w55,w137,w163,w199,w255],[w83,w163,w199,w229,w255],[w92,w137,w163,w199,w255],[w137,w147,w163,w199,w255],[w137,w157,w163,w199,w255],[w137,w163,w199,w210,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s59_l_4 : LevelN true s59_T 4 s59_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s59_P 4 [0x122]) s59_cfg (LevelN_nil true s59_T 3) rfl rfl (by decide +kernel)
def s59_x_4 := toC16 s59_d_4
theorem s59_n_4 : 9 = s59_d_4.length := rfl
def s59_d_5 : List (List Nat) := [[w22,w137,w163,w199],[w51,w137,w163,w199,w255],[w83,w137,w163,w199,w255],[w137,w158,w163,w199],[w137,w163,w195,w199,w255],[w137,w163,w199,w229,w255],[w137,w163,w199,w240,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s59_l_5 : LevelN true s59_T 5 s59_d_5 := levelStep_fast (nl := 9) (nx := s59_x_4) (decHints s59_P 108 [0x815e042211e015e0,0x60220051e0220013,0xe32e1030b011220,0x26202e100be14117,0x12292022e10e30e1,0xb53e00e17120020e,0x2211e04e10012321,0x2e011200203e202a]) s59_cfg (s59_l_4) s59_n_4 rfl (by decide +kernel)
def s59_x_5 := toC16 s59_d_5
theorem s59_n_5 : 7 = s59_d_5.length := rfl
def s59_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s59_l_6 : LevelN true s59_T 6 s59_d_6 := levelStep_fast (nl := 7) (nx := s59_x_5) (decHints s59_P 23 [0x106801e101a15171,0xe0114009]) s59_cfg (s59_l_5) s59_n_5 rfl (by decide +kernel)
def s59_x_6 := toC16 s59_d_6
theorem s59_n_6 : 1 = s59_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s59_L : LowN true s59_R s59_T 7 := lowSearch s59_B s59_l_6 (by decide +kernel)

def s60_T : Nat := 6079389311115875422
def s60_R : List Nat := [0,1,2,3]
def s60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s60_B : baseOK s60_T s60_R s60_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s60_s_0 : SliceProp true s60_R s60_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s60_B s22_B s22_L (by decide +kernel)
def s60_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s60_Z_ok : ∀ s ∈ s60_Z, SliceProp true s60_R s60_T s := by
  intro s hs
  simp only [s60_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s60_s_0
def s60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s60_t : Tabs := (s60_C.map (mkCut true s60_Z),[],[[]],[1,2,3,4,6,10,12,14],[0,5,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s60_tp : TabsP true s60_R s60_T s60_t := mkTabsP (cutsGood s60_Z_ok (by decide +kernel)) (by decide +kernel)
def s60_PM : List Nat := s60_t.mts.map (Nat.pow 2)
def s60_QM : List Nat := s60_t.xts.map (Nat.pow 2)
def s60_C16 := toC16 s60_t.cuts
def s60_K16 := toC16 (s60_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s60_cfg : DagCfg true s60_R s60_T s60_E s60_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s60_PM s60_QM s60_C16 s60_K16 := mkDagCfg s60_B s60_tp (by decide +kernel)
def s60_P : List (List Nat) := [[0]]
def s60_d_4 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s60_l_4 : LevelN true s60_T 4 s60_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s60_P 2 [0x5e0]) s60_cfg (LevelN_nil true s60_T 3) rfl rfl (by decide +kernel)
def s60_x_4 := toC16 s60_d_4
theorem s60_n_4 : 1 = s60_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s60_L : LowN true s60_R s60_T 5 := lowSearch s60_B s60_l_4 (by decide +kernel)

def s61_T : Nat := 8591309524700919422
def s61_R : List Nat := [0,1,2,3,4]
def s61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s61_s_0 : SliceProp true s61_R s61_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s61_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_1 : SliceProp true s61_R s61_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s61_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_2 : SliceProp true s61_R s61_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s61_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_3 : SliceProp true s61_R s61_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s61_B s53_B s53_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_4 : SliceProp true s61_R s61_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s61_B s56_B s56_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_5 : SliceProp true s61_R s61_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s61_B s57_B s57_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_6 : SliceProp true s61_R s61_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s61_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_7 : SliceProp true s61_R s61_T (868082074056920076,4,[0,3,4],true) := mkSlice (w := 2) s61_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_8 : SliceProp true s61_R s61_T (57421771435671756,3,[0,2,4],true) := mkSlice (w := 2) s61_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_9 : SliceProp true s61_R s61_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s61_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_10 : SliceProp true s61_R s61_T (1095216660735,5,[0,1,2],false) := mkSlice (w := 0) s61_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_11 : SliceProp true s61_R s61_T (11068046444225730969,6,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s61_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s61_s_12 : SliceProp true s61_R s61_T (14106333703424951235,6,[0,1,3,4],false) := mkEqSlice (src := 1) (dst := 2) s61_B s32_B s32_L (by decide +kernel)
def s61_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(23925738098196565,3,[1,2,4],false),(868082074056920076,4,[0,3,4],true),(57421771435671756,3,[0,2,4],true),(14757170082422194176,4,[0,2,3],false),(1095216660735,5,[0,1,2],false),(11068046444225730969,6,[0,2,3,4],false),(14106333703424951235,6,[0,1,3,4],false)]
theorem s61_Z_ok : ∀ s ∈ s61_Z, SliceProp true s61_R s61_T s := by
  intro s hs
  simp only [s61_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s61_s_0
  · exact s61_s_1
  · exact s61_s_2
  · exact s61_s_3
  · exact s61_s_4
  · exact s61_s_5
  · exact s61_s_6
  · exact s61_s_7
  · exact s61_s_8
  · exact s61_s_9
  · exact s61_s_10
  · exact s61_s_11
  · exact s61_s_12
def s61_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(9,[]),(0,[]),(10,[]),(3,[]),(11,[]),(6,[]),(10,[(2,1,0)]),(1,[(1,0,2)]),(1,[(2,1,0)]),(10,[(1,0,1)]),(1,[(2,1,2)]),(1,[(0,0,1)]),(5,[]),(1,[(1,0,3)]),(1,[]),(5,[(2,1,0),(1,2,4)]),(11,[(2,3,0)]),(3,[(1,0,3)]),(4,[(2,1,0),(1,2,4)]),(1,[(2,0,2)]),(4,[(2,1,0)]),(2,[(2,1,0)]),(1,[(2,3,0)]),(1,[(2,3,0),(2,1,0)]),(1,[(1,0,3),(2,1,0)]),(12,[]),(1,[(1,0,3),(2,1,2)]),(1,[(2,1,2),(1,0,4)]),(11,[(1,0,3)]),(4,[(1,0,1)]),(5,[(1,0,3)]),(1,[(2,0,2),(2,1,4)]),(8,[]),(1,[(2,3,0),(1,0,1)]),(1,[(1,0,2),(0,1,4)]),(2,[(2,1,0),(1,2,4)]),(0,[(1,0,1)]),(2,[(0,0,1)]),(4,[(0,0,1)])]
def s61_t : Tabs := (s61_C.map (mkCut true s61_Z),[],[[]],[1,2,3,4,5,6,9,10,12,13,14,17,19,20,21,24,25,26,28,29,30],[0,7,8,11,15,16,18,22,23,27,31])
set_option maxHeartbeats 0 in
theorem s61_tp : TabsP true s61_R s61_T s61_t := mkTabsP (cutsGood s61_Z_ok (by decide +kernel)) (by decide +kernel)
def s61_PM : List Nat := s61_t.mts.map (Nat.pow 2)
def s61_QM : List Nat := s61_t.xts.map (Nat.pow 2)
def s61_C16 := toC16 s61_t.cuts
def s61_K16 := toC16 (s61_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s61_cfg : DagCfg true s61_R s61_T s61_E s61_t 40 40 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s61_PM s61_QM s61_C16 s61_K16 := mkDagCfg s61_B s61_tp (by decide +kernel)
def s61_P : List (List Nat) := [[1,2,3,4,0,6,5,13,16,19,7,18,10,42,9,22],[40,44,43,21,46,8,48,45,36,47,41,37,17,24,25,11],[12,14,15,33,27,29,28,26,32,49,20,23,51,52,38,30],[34,35,31,54,53,55,39,50]]
def s61_d_5 : List (List Nat) := [[w22,w137,w163,w210,w255,w275],[w25,w137,w163,w210,w255,w275],[w83,w163,w199,w255,w262,w279],[w97,w137,w163,w210,w255],[w137,w140,w163,w199,w255,w279],[w137,w159,w163,w236,w255,w275],[w137,w163,w210,w255,w262,w275],[w137,w163,w210,w255,w270,w275],[w137,w163,w210,w255,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s61_l_5 : LevelN true s61_T 5 s61_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s61_P 12 [0x1e8998940c4880]) s61_cfg (LevelN_nil true s61_T 4) rfl rfl (by decide +kernel)
def s61_x_5 := toC16 s61_d_5
theorem s61_n_5 : 9 = s61_d_5.length := rfl
def s61_d_6 : List (List Nat) := [[w22,w83,w137,w163,w199,w255,w275],[w22,w112,w137,w163,w199,w255,w275],[w22,w137,w163,w199,w255,w279],[w83,w97,w137,w163,w199,w255],[w83,w137,w163,w199,w255,w262,w275],[w83,w137,w163,w199,w255,w279],[w94,w137,w163,w199,w255,w275],[w97,w137,w163,w195,w199,w255],[w137,w140,w163,w199,w255,w275],[w137,w159,w163,w199,w255,w275],[w137,w160,w163,w199,w255,w275],[w137,w163,w195,w199,w255,w262,w275],[w137,w163,w199,w255,w262,w279],[w137,w163,w199,w259,w275],[w137,w163,w208,w255,w275],[w137,w163,w210,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s61_l_6 : LevelN true s61_T 6 s61_d_6 := levelStep_fast (nl := 9) (nx := s61_x_5) (decHints s61_P 243 [0xd2345b8c8c554b4b,0x20238c8c4b4b3d3,0xb3e01e9c0e50b6b1,0xe8b009c9c0e01e20,0xe2c7b2c1c1c11001,0xc2c1e1c8b8b12ea1,0x2b4b4b0e1b3ab9b2,0x3cbb3cacac110055,0x1eac0e0220b0b21e,0xea7e42e0112b3c3c,0x4d1e0aa033443e05,0xe1b1e5d2e1c1e12e,0xbc550e1b6b331e61,0xcb49e1bcbc5e1b1e,0xadcdc5ea0edc0ecc,0xe03e51e6d36e51e,0x4b1b1b32e50e3225,0xb50b3e20e12b14b,0x7d1e50b0b550b00b,0x41e002fe400fe12e,0x1e61e002fe47e17e,0x89db0c9b0c3b3b44,0x45b4db1ecc7b98bb,0x9889dbfbebdb4889,0x9889]) s61_cfg (s61_l_5) s61_n_5 rfl (by decide +kernel)
def s61_x_6 := toC16 s61_d_6
theorem s61_n_6 : 16 = s61_d_6.length := rfl
def s61_d_7 : List (List Nat) := [[w20,w137,w163,w199,w255,w275],[w22,w137,w163,w199,w255,w275],[w70,w137,w163,w199,w255,w275],[w83,w137,w163,w199,w255,w275],[w97,w137,w163,w199,w255],[w112,w137,w163,w199,w255,w275],[w137,w163,w195,w199,w255,w275],[w137,w163,w199,w255,w262,w275],[w137,w163,w199,w255,w263,w275],[w137,w163,w199,w255,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s61_l_7 : LevelN true s61_T 7 s61_d_7 := levelStep_fast (nl := 16) (nx := s61_x_6) (decHints s61_P 307 [0x2efc0e1ec0e103e1,0xe10e2be13e2774e3,0x3bb0e304fe21efc1,0x2e23e35e4c0e210e,0xe22e31e4c5b00fb,0x4c5e22e31e40e22b,0x2e48d3e42e13e25e,0x2e0221e19d31e13b,0x2fe4be14e622e07,0xe3bad3b1e60e14e0,0x8b1e00ea0e630e63,0xaa16b13e3b4e68b,0x5b04b1e47b8b0cb,0x19e20e71ea5e3b2e,0xe0d1e20e0d17b1eb,0x130e15e5c3e65e21,0x11221e1771e120e,0x51e47e11e5c1e10e,0x1bd0055e5c2e0fb0,0xb1b11d11e4663e01,0xe025e4de0eb1e01,0x6b11d11e05e47e03,0x2d1e21e31e20eab1,0x3cd0e31e21eab0e2,0x4e25e3deab3e202e,0x22e09b2e012e35e4,0xe25e305fe43e33e0,0x11e6ccb001007002,0xe02b021e6c1e212d,0x3e75e6c2]) s61_cfg (s61_l_6) s61_n_6 rfl (by decide +kernel)
def s61_x_7 := toC16 s61_d_7
theorem s61_n_7 : 10 = s61_d_7.length := rfl
def s61_d_8 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s61_l_8 : LevelN true s61_T 8 s61_d_8 := levelStep_fast (nl := 10) (nx := s61_x_7) (decHints s61_P 31 [0xbeb21e7c7b2b9bcb,0xb21e7c6b27ec7225,0x1e24e7c227722fbb]) s61_cfg (s61_l_7) s61_n_7 rfl (by decide +kernel)
def s61_x_8 := toC16 s61_d_8
theorem s61_n_8 : 1 = s61_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s61_L : LowN true s61_R s61_T 9 := lowSearch s61_B s61_l_8 (by decide +kernel)

def s62_T : Nat := 6060248720637318170
def s62_R : List Nat := [0,1,2,3]
def s62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s62_B : baseOK s62_T s62_R s62_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s62_s_0 : SliceProp true s62_R s62_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s62_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s62_s_1 : SliceProp true s62_R s62_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s62_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s62_s_2 : SliceProp true s62_R s62_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s62_B s3_B s3_L (by decide +kernel)
def s62_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(868082074056920076,3,[0,3],false),(14355442858917939,3,[0,2],false)]
theorem s62_Z_ok : ∀ s ∈ s62_Z, SliceProp true s62_R s62_T s := by
  intro s hs
  simp only [s62_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s62_s_0
  · exact s62_s_1
  · exact s62_s_2
def s62_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s62_t : Tabs := (s62_C.map (mkCut true s62_Z),[],[[]],[1,3,4,10,12,14],[0,2,5,6,7,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s62_tp : TabsP true s62_R s62_T s62_t := mkTabsP (cutsGood s62_Z_ok (by decide +kernel)) (by decide +kernel)
def s62_PM : List Nat := s62_t.mts.map (Nat.pow 2)
def s62_QM : List Nat := s62_t.xts.map (Nat.pow 2)
def s62_C16 := toC16 s62_t.cuts
def s62_K16 := toC16 (s62_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s62_cfg : DagCfg true s62_R s62_T s62_E s62_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s62_PM s62_QM s62_C16 s62_K16 := mkDagCfg s62_B s62_tp (by decide +kernel)
def s62_P : List (List Nat) := [[1,0,2,9,5,7,8,11,3,12,10,4,6]]
def s62_d_4 : List (List Nat) := [[w26,w137,w163,w199,w255],[w59,w137,w163,w199,w255],[w83,w137,w199,w229,w255],[w96,w137,w163,w199,w255],[w137,w163,w199,w202,w255],[w137,w163,w199,w255,w258],[w137,w163,w199,w255,w273],[w137,w163,w199,w262,w269],[w137,w163,w229,w255,w269],[w137,w195,w199,w255,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s62_l_4 : LevelN true s62_T 4 s62_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s62_P 6 [0x100101]) s62_cfg (LevelN_nil true s62_T 3) rfl rfl (by decide +kernel)
def s62_x_4 := toC16 s62_d_4
theorem s62_n_4 : 10 = s62_d_4.length := rfl
def s62_d_5 : List (List Nat) := [[w20,w137,w163,w199,w255],[w46,w137,w163,w199,w255],[w83,w137,w199,w255],[w137,w163,w199,w229,w255],[w137,w163,w199,w255,w262],[w137,w163,w199,w255,w269],[w137,w195,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s62_l_5 : LevelN true s62_T 5 s62_d_5 := levelStep_fast (nl := 10) (nx := s62_x_4) (decHints s62_P 94 [0x21202500e10e01e2,0x261021124e00e12e,0xe102406e14e02e21,0x18310725e0200405,0x20b0301a4e120e19,0x7e11b2321a07102,0x12911e00e101e12e,0xbe0]) s62_cfg (s62_l_4) s62_n_4 rfl (by decide +kernel)
def s62_x_5 := toC16 s62_d_5
theorem s62_n_5 : 7 = s62_d_5.length := rfl
def s62_d_6 : List (List Nat) := [[w137,w163,w199,w255]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s62_l_6 : LevelN true s62_T 6 s62_d_6 := levelStep_fast (nl := 7) (nx := s62_x_5) (decHints s62_P 22 [0x185100b1b0410301,0x1062e10e01]) s62_cfg (s62_l_5) s62_n_5 rfl (by decide +kernel)
def s62_x_6 := toC16 s62_d_6
theorem s62_n_6 : 1 = s62_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s62_L : LowN true s62_R s62_T 7 := lowSearch s62_B s62_l_6 (by decide +kernel)

def s63_T : Nat := 6127803007121380446
def s63_R : List Nat := [0,1,2,3,4]
def s63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s63_B : baseOK s63_T s63_R s63_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s63_s_0 : SliceProp true s63_R s63_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s63_B s26_B s26_L (by decide +kernel)
def s63_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
theorem s63_Z_ok : ∀ s ∈ s63_Z, SliceProp true s63_R s63_T s := by
  intro s hs
  simp only [s63_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s63_s_0
def s63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s63_t : Tabs := (s63_C.map (mkCut true s63_Z),[],[[]],[1,2,3,4,6,10,12,14,17,19,24,26,28,30],[0,5,7,8,9,11,13,15,16,18,20,21,22,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s63_tp : TabsP true s63_R s63_T s63_t := mkTabsP (cutsGood s63_Z_ok (by decide +kernel)) (by decide +kernel)
def s63_PM : List Nat := s63_t.mts.map (Nat.pow 2)
def s63_QM : List Nat := s63_t.xts.map (Nat.pow 2)
def s63_C16 := toC16 s63_t.cuts
def s63_K16 := toC16 (s63_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s63_cfg : DagCfg true s63_R s63_T s63_E s63_t 1 1 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s63_PM s63_QM s63_C16 s63_K16 := mkDagCfg s63_B s63_tp (by decide +kernel)
def s63_P : List (List Nat) := [[0]]
def s63_d_7 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s63_l_7 : LevelN true s63_T 7 s63_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s63_P 2 [0x1efe0]) s63_cfg (LevelN_nil true s63_T 6) rfl rfl (by decide +kernel)
def s63_x_7 := toC16 s63_d_7
theorem s63_n_7 : 1 = s63_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s63_L : LowN true s63_R s63_T 8 := lowSearch s63_B s63_l_7 (by decide +kernel)

def s64_T : Nat := 6079426831950182014
def s64_R : List Nat := [0,1,2,3,4]
def s64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s64_B : baseOK s64_T s64_R s64_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s64_s_0 : SliceProp true s64_R s64_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s64_B s43_B s43_L (by decide +kernel)
def s64_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s64_Z_ok : ∀ s ∈ s64_Z, SliceProp true s64_R s64_T s := by
  intro s hs
  simp only [s64_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s64_s_0
def s64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s64_t : Tabs := (s64_C.map (mkCut true s64_Z),[],[[]],[1,2,3,4,5,6,9,10,12,13,14,17,18,19,20,22,26,28,30],[0,7,8,11,15,16,21,23,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s64_tp : TabsP true s64_R s64_T s64_t := mkTabsP (cutsGood s64_Z_ok (by decide +kernel)) (by decide +kernel)
def s64_PM : List Nat := s64_t.mts.map (Nat.pow 2)
def s64_QM : List Nat := s64_t.xts.map (Nat.pow 2)
def s64_C16 := toC16 s64_t.cuts
def s64_K16 := toC16 (s64_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s64_cfg : DagCfg true s64_R s64_T s64_E s64_t 1 1 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s64_PM s64_QM s64_C16 s64_K16 := mkDagCfg s64_B s64_tp (by decide +kernel)
def s64_P : List (List Nat) := [[0]]
def s64_d_6 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s64_l_6 : LevelN true s64_T 6 s64_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s64_P 2 [0x1efe0]) s64_cfg (LevelN_nil true s64_T 5) rfl rfl (by decide +kernel)
def s64_x_6 := toC16 s64_d_6
theorem s64_n_6 : 1 = s64_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s64_L : LowN true s64_R s64_T 7 := lowSearch s64_B s64_l_6 (by decide +kernel)

def s65_T : Nat := 6127841335409538874
def s65_R : List Nat := [0,1,2,3,4]
def s65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s65_B : baseOK s65_T s65_R s65_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s65_s_0 : SliceProp true s65_R s65_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s65_B s28_B s28_L (by decide +kernel)
def s65_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s65_Z_ok : ∀ s ∈ s65_Z, SliceProp true s65_R s65_T s := by
  intro s hs
  simp only [s65_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s65_s_0
def s65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s65_t : Tabs := (s65_C.map (mkCut true s65_Z),[],[[]],[1,3,4,5,8,9,10,12,13,14,17,19,24,26,28,30],[0,2,6,7,11,15,16,18,20,21,22,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s65_tp : TabsP true s65_R s65_T s65_t := mkTabsP (cutsGood s65_Z_ok (by decide +kernel)) (by decide +kernel)
def s65_PM : List Nat := s65_t.mts.map (Nat.pow 2)
def s65_QM : List Nat := s65_t.xts.map (Nat.pow 2)
def s65_C16 := toC16 s65_t.cuts
def s65_K16 := toC16 (s65_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s65_cfg : DagCfg true s65_R s65_T s65_E s65_t 1 1 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s65_PM s65_QM s65_C16 s65_K16 := mkDagCfg s65_B s65_tp (by decide +kernel)
def s65_P : List (List Nat) := [[0]]
def s65_d_6 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s65_l_6 : LevelN true s65_T 6 s65_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s65_P 2 [0x1dfe0]) s65_cfg (LevelN_nil true s65_T 5) rfl rfl (by decide +kernel)
def s65_x_6 := toC16 s65_d_6
theorem s65_n_6 : 1 = s65_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s65_L : LowN true s65_R s65_T 7 := lowSearch s65_B s65_l_6 (by decide +kernel)

def s66_T : Nat := 5933006826950248006
def s66_R : List Nat := [0,1,2,3,4]
def s66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s66_B : baseOK s66_T s66_R s66_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s66_s_0 : SliceProp true s66_R s66_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s66_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s66_s_1 : SliceProp true s66_R s66_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s66_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s66_s_2 : SliceProp true s66_R s66_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s66_B s26_B s26_L (by decide +kernel)
def s66_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,7,[0,1,2,4],false)]
theorem s66_Z_ok : ∀ s ∈ s66_Z, SliceProp true s66_R s66_T s := by
  intro s hs
  simp only [s66_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s66_s_0
  · exact s66_s_1
  · exact s66_s_2
def s66_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[(0,0,1)]),(0,[]),(2,[(2,3,1)]),(2,[(0,1,3)]),(2,[(1,0,3)]),(2,[(2,3,0)]),(2,[(2,3,2)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,1,0)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(1,2,3)])]
def s66_t : Tabs := (s66_C.map (mkCut true s66_Z),[],[[]],[1,2,6,9,10,14,17,18,20,22,25,28,30],[0,3,4,5,7,8,11,12,13,15,16,19,21,23,24,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s66_tp : TabsP true s66_R s66_T s66_t := mkTabsP (cutsGood s66_Z_ok (by decide +kernel)) (by decide +kernel)
def s66_PM : List Nat := s66_t.mts.map (Nat.pow 2)
def s66_QM : List Nat := s66_t.xts.map (Nat.pow 2)
def s66_C16 := toC16 s66_t.cuts
def s66_K16 := toC16 (s66_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s66_cfg : DagCfg true s66_R s66_T s66_E s66_t 20 20 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s66_PM s66_QM s66_C16 s66_K16 := mkDagCfg s66_B s66_tp (by decide +kernel)
def s66_P : List (List Nat) := [[2,0,1,8,9,10,11,12,13,5,14,6,15,16,4,17],[18,3,19,7]]
def s66_d_7 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s66_l_7 : LevelN true s66_T 7 s66_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s66_P 38 [0xa99812e207605432,0xe3b1e102b1b00b0b,0x8b07b013e6b5b4b0,0x21e18b]) s66_cfg (LevelN_nil true s66_T 6) rfl rfl (by decide +kernel)
def s66_x_7 := toC16 s66_d_7
theorem s66_n_7 : 1 = s66_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s66_L : LowN true s66_R s66_T 8 := lowSearch s66_B s66_l_7 (by decide +kernel)

def s67_T : Nat := 14166614621705334
def s67_R : List Nat := [0,1,2,3,4]
def s67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s67_s_0 : SliceProp true s67_R s67_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s67_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s67_s_1 : SliceProp true s67_R s67_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s67_B s30_B s30_L (by decide +kernel)
def s67_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false)]
theorem s67_Z_ok : ∀ s ∈ s67_Z, SliceProp true s67_R s67_T s := by
  intro s hs
  simp only [s67_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s67_s_0
  · exact s67_s_1
def s67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s67_t : Tabs := (s67_C.map (mkCut true s67_Z),[],[[]],[1,2,4,5,6,10,12,14,17,20,21],[0,3,7,8,9,11,13,15,16,18,19,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s67_tp : TabsP true s67_R s67_T s67_t := mkTabsP (cutsGood s67_Z_ok (by decide +kernel)) (by decide +kernel)
def s67_PM : List Nat := s67_t.mts.map (Nat.pow 2)
def s67_QM : List Nat := s67_t.xts.map (Nat.pow 2)
def s67_C16 := toC16 s67_t.cuts
def s67_K16 := toC16 (s67_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s67_cfg : DagCfg true s67_R s67_T s67_E s67_t 2 2 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s67_PM s67_QM s67_C16 s67_K16 := mkDagCfg s67_B s67_tp (by decide +kernel)
def s67_P : List (List Nat) := [[0,1]]
def s67_d_5 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s67_l_5 : LevelN true s67_T 5 s67_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s67_P 4 [0x1e11e0]) s67_cfg (LevelN_nil true s67_T 4) rfl rfl (by decide +kernel)
def s67_x_5 := toC16 s67_d_5
theorem s67_n_5 : 1 = s67_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s67_L : LowN true s67_R s67_T 6 := lowSearch s67_B s67_l_5 (by decide +kernel)

def s68_T : Nat := 6060286241471624762
def s68_R : List Nat := [0,1,2,3,4]
def s68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s68_B : baseOK s68_T s68_R s68_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s68_s_0 : SliceProp true s68_R s68_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s68_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_1 : SliceProp true s68_R s68_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) s68_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_2 : SliceProp true s68_R s68_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s68_B s58_B s58_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_3 : SliceProp true s68_R s68_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s68_B s62_B s62_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_4 : SliceProp true s68_R s68_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s68_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_5 : SliceProp true s68_R s68_T (868082074056920076,3,[0,3],false) := mkSlice (w := 2) s68_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_6 : SliceProp true s68_R s68_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s68_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_7 : SliceProp true s68_R s68_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s68_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_8 : SliceProp true s68_R s68_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s68_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s68_s_9 : SliceProp true s68_R s68_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s68_B s22_B s22_L (by decide +kernel)
def s68_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(281470681808895,7,[0,1,2,3],false),(18446462603027742720,7,[0,1,2,3],false),(6148820867675914240,3,[1,2,3],false),(868082074056920076,3,[0,3],false),(14355442858917939,4,[0,2,4],false),(3674993371882992384,3,[0,2,4],false),(225176545447116,4,[0,2,3],false),(1080880403494997760,4,[0,1,4],false)]
theorem s68_Z_ok : ∀ s ∈ s68_Z, SliceProp true s68_R s68_T s := by
  intro s hs
  simp only [s68_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s68_s_0
  · exact s68_s_1
  · exact s68_s_2
  · exact s68_s_3
  · exact s68_s_4
  · exact s68_s_5
  · exact s68_s_6
  · exact s68_s_7
  · exact s68_s_8
  · exact s68_s_9
def s68_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(9,[]),(8,[]),(4,[]),(1,[]),(0,[]),(7,[]),(3,[]),(3,[(1,0,2)]),(2,[(2,0,2)]),(3,[(2,1,0)]),(2,[(0,1,3),(1,2,4)]),(2,[(2,1,0),(1,2,4)]),(0,[(2,1,0)]),(3,[(1,0,1)]),(3,[(0,1,3)]),(2,[(2,1,2)]),(2,[(1,0,2)]),(2,[(0,0,1)]),(3,[(2,3,0)]),(2,[(0,0,3)]),(0,[(1,0,1)]),(2,[(0,0,3),(1,2,4)]),(8,[(2,0,1)]),(2,[(2,0,1)]),(2,[(2,1,3)]),(3,[(1,0,3)]),(8,[(1,1,2)]),(3,[(0,0,3),(1,2,4)]),(3,[(1,2,3)]),(2,[(1,0,3)]),(0,[(2,0,1)]),(2,[(1,2,3)]),(2,[(2,0,3)]),(0,[(0,0,1)]),(3,[(1,2,3),(2,4,0)]),(3,[(2,0,3)]),(3,[(2,0,2)]),(5,[]),(3,[(2,3,1),(1,0,4)]),(3,[(1,1,2),(2,4,0)]),(3,[(2,1,3),(1,0,4)]),(3,[(2,1,2),(1,0,4)]),(2,[(1,2,3),(2,4,0)]),(3,[(2,3,1),(1,2,4)]),(2,[(2,1,3),(1,0,4)]),(2,[(0,1,3),(1,0,4)]),(3,[(0,1,3),(1,0,4)]),(2,[(2,1,2),(1,0,4)]),(3,[(2,0,1),(1,2,4)]),(0,[(1,0,1),(0,2,4)]),(3,[(0,0,1),(1,2,4)]),(2,[]),(2,[(2,3,2)]),(2,[(1,2,3),(0,1,4)]),(2,[(1,2,3),(0,1,3)]),(3,[(0,1,3),(1,2,4)]),(3,[(2,1,0),(1,2,4)]),(2,[(0,1,3)]),(2,[(2,3,0)]),(2,[(2,1,0)]),(2,[(1,0,2),(0,1,4)]),(3,[(1,0,1),(0,3,4)]),(3,[(2,3,2)]),(3,[(2,3,1)]),(3,[(2,1,3)]),(3,[(1,1,3)]),(3,[(2,1,2)]),(3,[(1,1,2)]),(3,[(0,0,3)]),(3,[(2,0,1)]),(3,[(0,0,1)]),(3,[(1,2,3),(2,4,1)]),(3,[(1,2,3),(0,1,4)]),(2,[(1,2,3),(1,0,2)]),(3,[(1,2,3),(1,0,2)]),(2,[(1,0,2),(2,3,0)]),(2,[(1,0,2),(0,0,3)]),(2,[(1,0,2),(2,0,2)]),(2,[(1,0,2),(0,0,1)]),(3,[(1,0,1),(2,4,3)]),(3,[(1,2,3),(0,1,3)]),(3,[(1,2,3),(1,1,2)]),(2,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(2,3,0)]),(3,[(1,2,3),(2,3,0)]),(2,[(0,1,3),(2,0,3)]),(3,[(0,1,3),(2,0,3)]),(3,[(1,1,2),(2,0,2)]),(2,[(2,3,0),(2,0,2)]),(2,[(2,3,0),(1,2,4)]),(3,[(2,3,0),(1,2,4)]),(3,[(1,0,3),(1,0,1)]),(2,[(2,1,0),(2,0,2)]),(2,[(1,0,2),(0,3,4)]),(3,[(1,0,2),(0,3,4)]),(3,[(1,0,2),(2,4,1)]),(3,[(1,0,2),(0,1,4)]),(2,[(1,0,2),(2,1,0)]),(3,[(1,0,2),(2,1,0)]),(3,[(1,0,1),(2,4,2)]),(2,[(0,0,1),(1,2,4)]),(2,[(1,2,3),(1,0,2),(2,3,0)]),(3,[(1,1,2),(2,4,0),(2,0,2)]),(2,[(1,0,3),(0,0,3),(1,2,5)])]
def s68_t : Tabs := (s68_C.map (mkCut true s68_Z),[],[[]],[1,3,4,5,9,10,12,13,14,17,19,20,26,28,30],[0,2,6,7,8,11,15,16,18,21,22,23,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s68_tp : TabsP true s68_R s68_T s68_t := mkTabsP (cutsGood s68_Z_ok (by decide +kernel)) (by decide +kernel)
def s68_PM : List Nat := s68_t.mts.map (Nat.pow 2)
def s68_QM : List Nat := s68_t.xts.map (Nat.pow 2)
def s68_C16 := toC16 s68_t.cuts
def s68_K16 := toC16 (s68_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s68_cfg : DagCfg true s68_R s68_T s68_E s68_t 105 105 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s68_PM s68_QM s68_C16 s68_K16 := mkDagCfg s68_B s68_tp (by decide +kernel)
def s68_P : List (List Nat) := [[0,1,2,3,4,5,13,7,21,6,8,9,17,105,106,23],[117,14,11,12,27,10,115,31,121,24,38,30,26,113,19,120],[22,50,116,33,122,107,108,34,114,119,109,15,32,110,28,111],[118,56,57,123,39,35,43,127,125,124,126,112,25,16,18,20],[29,62,61,40,76,45,41,48,42,55,46,47,49,44,51,74],[75,36,37,128,130,131,134,133,138,139,146,147,151,152,153,164],[166,52,103,102,104,86,87,80,93,89,78,88,100,96,72,98],[99,84,85,79,77,83,97,81,54,73,92,90,91,101,94,95],[82,142,140,65,143,136,67,53,63,154,70,144,135,155,64,156],[162,60,157,59,158,71,160,163,69,150,58,161,165,149,145,159],[137,129,68,66,141,132,148]]
def s68_d_4 : List (List Nat) := [[w78,w137,w163,w269,w275],[w131,w163,w190,w199,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s68_l_4 : LevelN true s68_T 4 s68_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s68_P 0 []) s68_cfg (LevelN_nil true s68_T 3) rfl rfl (by decide +kernel)
def s68_x_4 := toC16 s68_d_4
theorem s68_n_4 : 2 = s68_d_4.length := rfl
def s68_d_5 : List (List Nat) := [[w20,w137,w163,w190,w199,w275],[w46,w92,w137,w163,w255,w275],[w46,w137,w163,w165,w199,w275],[w46,w137,w163,w188,w199,w275],[w78,w137,w163,w199,w255,w275],[w87,w137,w163,w199,w255,w275],[w89,w137,w163,w199,w255,w275],[w89,w137,w163,w235,w255,w275],[w92,w137,w163,w210,w255,w275],[w92,w137,w163,w255,w269,w275],[w93,w137,w163,w229,w269,w275],[w101,w137,w163,w199,w275],[w109,w137,w199,w255,w275],[w124,w137,w163,w235,w255,w275],[w131,w137,w158,w163,w199,w275],[w131,w137,w163,w240,w255,w275],[w137,w158,w163,w229,w269,w275],[w137,w163,w166,w199,w255,w275],[w137,w163,w174,w199,w255,w275],[w137,w163,w188,w199,w229,w275],[w137,w163,w190,w199,w269,w275],[w137,w163,w191,w199,w255,w275],[w137,w163,w223,w262,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s68_l_5 : LevelN true s68_T 5 s68_d_5 := levelStep_fast (nl := 2) (nx := s68_x_4) (decHints s68_P 59 [0xd230232b32072f80,0x200e3082f8b7d7b6,0x9b2b13b206c010e3,0xc6c3b60f220231e0,0x1e0330030e9bfb06,0x11392f]) s68_cfg (s68_l_4) s68_n_4 rfl (by decide +kernel)
def s68_x_5 := toC16 s68_d_5
theorem s68_n_5 : 23 = s68_d_5.length := rfl
def s68_d_6 : List (List Nat) := [[w20,w93,w137,w163,w199,w275],[w20,w137,w158,w163,w199,w275],[w20,w137,w163,w195,w199,w255,w275],[w23,w137,w163,w199,w275],[w46,w79,w137,w163,w199,w255,w275],[w46,w83,w137,w163,w199,w255,w275],[w46,w93,w137,w163,w199,w255,w275],[w46,w137,w156,w163,w199,w255,w275],[w46,w137,w158,w163,w199,w255,w275],[w46,w137,w163,w167,w199,w255,w275],[w46,w137,w163,w195,w199,w255,w275],[w46,w137,w163,w199,w211,w255,w275],[w46,w137,w163,w229,w255,w275],[w46,w137,w163,w240,w255,w275],[w55,w137,w163,w199,w255,w275],[w70,w83,w137,w199,w255,w275],[w70,w137,w163,w199,w229,w255,w275],[w70,w137,w163,w199,w255,w262,w275],[w70,w137,w163,w199,w255,w269,w275],[w72,w137,w163,w199,w255,w275],[w77,w137,w163,w199,w229,w255,w275],[w79,w137,w163,w199,w229,w255,w275],[w80,w137,w199,w255,w275],[w83,w137,w163,w199,w229,w255,w275],[w92,w137,w163,w199,w255,w275],[w93,w137,w163,w199,w229,w255,w275],[w93,w137,w163,w199,w269,w275],[w96,w137,w163,w199,w255,w275],[w112,w137,w163,w199,w229,w255,w275],[w112,w137,w195,w199,w255,w275],[w114,w137,w163,w199,w255,w275],[w122,w137,w163,w199,w255,w275],[w126,w137,w163,w199,w255,w275],[w128,w137,w163,w199,w229,w255,w275],[w128,w137,w163,w199,w262,w275],[w130,w137,w163,w199,w255,w275],[w131,w137,w163,w199,w255,w275],[w137,w140,w163,w199,w255,w275],[w137,w147,w163,w199,w255,w275],[w137,w154,w163,w199,w255,w275],[w137,w157,w163,w199,w229,w255,w275],[w137,w158,w163,w199,w229,w255,w275],[w137,w158,w163,w199,w269,w275],[w137,w161,w199,w255,w275],[w137,w163,w188,w199,w275],[w137,w163,w190,w199,w255,w275],[w137,w163,w195,w199,w229,w255,w275],[w137,w163,w195,w199,w255,w262,w275],[w137,w163,w195,w199,w255,w269,w275],[w137,w163,w199,w208,w255,w275],[w137,w163,w199,w209,w255,w275],[w137,w163,w199,w210,w255,w275],[w137,w163,w199,w212,w255,w275],[w137,w163,w199,w218,w255,w275],[w137,w163,w199,w220,w229,w255,w275],[w137,w163,w199,w223,w255,w275],[w137,w163,w199,w235,w255,w275],[w137,w163,w210,w255,w275],[w137,w163,w223,w255,w275],[w137,w163,w229,w255,w269,w275],[w137,w163,w235,w255,w275],[w137,w163,w240,w255,w269,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s68_l_6 : LevelN true s68_T 6 s68_d_6 := levelStep_fast (nl := 23) (nx := s68_x_5) (decHints s68_P 887 [0xe33e01e1007c01,0xfa2f02b20e11e90e,0x138c1031e014e0b2,0x2fc2f1e21e11e2de,0xb31481022990be2c,0x42e2f0b0e313d2f0,0x2039c0340b310e,0x4b4b3403310b3141,0x130b1bc4b4b361ac,0xff2f34b4b336e133,0x10440e4b0e4113f2,0x81e4b03f4b43b441,0x841e201102e20e68,0xb1e2005b02e213f2,0x32fbfbcc331e022a,0x8d1120114321c0c0,0x14413e03220fbfb,0xe30e03370e32331e,0xf4b4b44a70f70f00,0xfe29d22994401423,0xe133f33f1e25e102,0xf2043f1ba660e849,0x660e02c13e2ab253,0x3b662e22e80f0110,0x2e146dc280f80f26,0x93c90f10bb90f1ba,0xf331bb001010e01e,0xe9111e010e073f63,0x10ebd2ead5e10220,0xf1bacbbdadadbd1e,0xb6b335b21e383f83,0x14413e01e2330e06,0xecb7e033002e22e9,0x4403370e32331e01,0x1101ecc3e21e033,0xf93f11420e3443e2,0x7c1011cd11e393,0x2335e13e0111e033,0xe300e31e103370e3,0x33034e10e0330220,0x14c0e33e13370e32,0xe100111e0a3f31ec,0xe01e11e0b0fa0f0,0x1102eb0f1ea0f1e1,0xe81e0d0fc0f441e0,0xe02ed0f1ec0f1e01,0xe23e94411e09d24,0x3f70f441ba202e9d,0xdb201bafc44014b,0xe0f1ec1db0dd0d21,0x990e14e9112e0c3f,0xe11e0110ee0f1e02,0x2fe0e3fe3f1ed3f5,0x26cbced6c5e05e10,0x1e206fe060f60f1e,0x13e001ff0f02b3e0,0xf1ef0f002b1e0144,0x68841fb200dd1e01,0xf3f206b2a1b1ed6,0xbfb206b21c0c1e01,0xb2ad1d211fd109b9,0x47e211f20ecc0e36,0x11f0e2441102cbcb,0xe021f22d443141e,0x461e21f1e29e05e1,0xe8bde07d8b244664,0xf04f2e141e8b1e01,0xecb0e32332de014,0x141e31fde031f24f,0x3e144144f34f0114,0xe01e5c00fe03d5c0,0x44314411e3d1e5c1,0xb5e06e12e06d7b4d,0x4461e01e7b1e01e7,0xfe07d7d1e8b1e02c,0xd0014431e05e8b00,0x2fe03d3d1e5c0e0c,0x13bb0e13e3d1e5c0,0xe1db9b9b51f41f0e,0xe40440e1441f51f0,0xe000f445d1e01e11,0xbe012e06d6d1e7b1,0x4f9b14c01dc45e7b,0x1e01e4002e92e9b5,0xe1]) s68_cfg (s68_l_5) s68_n_5 rfl (by decide +kernel)
def s68_x_6 := toC16 s68_d_6
set_option maxHeartbeats 0 in
theorem s68_n_6 : 62 = s68_d_6.length := by decide +kernel
def s68_d_7 : List (List Nat) := [[w20,w137,w163,w199,w255,w275],[w22,w137,w163,w199,w255,w275],[w46,w137,w163,w199,w255,w275],[w51,w137,w163,w199,w255,w275],[w57,w137,w163,w199,w255,w275],[w70,w137,w163,w199,w255,w275],[w79,w137,w163,w199,w255,w275],[w83,w137,w163,w199,w255,w275],[w93,w137,w163,w199,w255,w275],[w112,w137,w163,w199,w255,w275],[w128,w137,w163,w199,w255,w275],[w137,w158,w163,w199,w255,w275],[w137,w163,w195,w199,w255,w275],[w137,w163,w199,w229,w255,w275],[w137,w163,w199,w240,w255,w275],[w137,w163,w199,w255,w262,w275],[w137,w163,w199,w255,w263,w275],[w137,w163,w199,w255,w269,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s68_l_7 : LevelN true s68_T 7 s68_d_7 := levelStep_fast (nl := 62) (nx := s68_x_6) (decHints s68_P 677 [0x2e8cbe100e1212e0,0xf1e8c12b6e103ac0,0x61f1e13b2e161f61,0xe064f0e09e18c2e,0x3e10f779e13e074f,0x1e10f110e02e11e0,0xf6e101fe084f84f,0xf232dc030e12e1,0xe0b07c1e10355b40,0x30e55b5532d3bb35,0x5571f71f1e0b4d11,0x2e71ffc112c0e55d,0x94f0e01e0b5e50b,0xf779e022e0a4f0e,0xe20f1e01e51e03e2,0xfbe013e0b4fb4f1,0x16e01100110e05e2,0x6e11e010011002e,0x3fe0d4fd4f1ec4f,0x10e2e4f3e20e07e1,0x27224eeb00e210e2,0x39c0cb3db324c4e,0xb8d0be2f4ff4f1e2,0x5f0e005f0e05e20c,0xe23e010e025f3e01,0x35f1e21e01fcfd16,0x8e28e04e22e035f,0x9e0551e055f45f4e,0x604c2e0ebeb02eab,0xb0e65f21e062d81f,0xeab2e02eab8e0aba,0xe010e075f8e00e15,0x1f11e0ebeb02e3c4,0xe85f3c02b2e014d9,0x3c0e0a1fde03c3c0,0x10e095f3e00e25e,0x2e0b1f03e30f779e,0xf1e30f1e0cc3c1f3,0x15e30f00fe0a5fa5,0x551e0c5fb5f9e00e,0x3d1f11e02e40f3e0,0xf1e40f000e1e1f11,0x5e40f02fe0d5fd5,0xcf1f13e0ed0e5f0e,0xd0ef5f203b1e012,0x551e016f06f4e00d,0x12e0ebeb02e0d4e0,0xf07e0d0e002fbe01,0x8bb12f8002e20b1,0xce26b6b1e20ac22f,0x1e2ec0e21221e6b,0x6beb2e2bc11e226f,0x2fc1f5e20832f05e,0x1f2e55b1e581fdb1,0xf1e5aa1e1b91f11d,0xd11f1f2dd0424036,0x542f555b551b2eaf,0xa4e1b041e1046f4e,0x256f255d1e51e26e,0xf76f1e2011066f2e,0x152f10e0ee21e576,0xc22f0be21e1003e5,0xe0c003e1e1f2e109,0xe1c22e106e11c1c1,0x2e1c2e0c09fe10c2,0xf1e201e1006e11e0,0x4e2ee109fe086f86,0xf5e142f1108d32f0,0x1e1da6f2e196f1a1,0x2f1e152f1150f50f,0xcd122e1b6f102e10,0x2e1d05fe11d2e50f,0x2e50f]) s68_cfg (s68_l_6) s68_n_6 rfl (by decide +kernel)
def s68_x_7 := toC16 s68_d_7
theorem s68_n_7 : 18 = s68_d_7.length := rfl
def s68_d_8 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s68_l_8 : LevelN true s68_T 8 s68_d_8 := levelStep_fast (nl := 18) (nx := s68_x_7) (decHints s68_P 35 [0xb5ac5d500f2d5bdc,0x770e62feb2c2b4cb,0xe74d3bdb7c5bcec5,0x4e75fc59c562f2]) s68_cfg (s68_l_7) s68_n_7 rfl (by decide +kernel)
def s68_x_8 := toC16 s68_d_8
theorem s68_n_8 : 1 = s68_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s68_L : LowN true s68_R s68_T 9 := lowSearch s68_B s68_l_8 (by decide +kernel)

def s69_T : Nat := 6056908558930179646
def s69_R : List Nat := [0,1,2,3,4]
def s69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s69_B : baseOK s69_T s69_R s69_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s69_s_0 : SliceProp true s69_R s69_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s69_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s69_s_1 : SliceProp true s69_R s69_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s69_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s69_s_2 : SliceProp true s69_R s69_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s69_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s69_s_3 : SliceProp true s69_R s69_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s69_B s51_B s51_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s69_s_4 : SliceProp true s69_R s69_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s69_B s54_B s54_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s69_s_5 : SliceProp true s69_R s69_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s69_B s59_B s59_L (by decide +kernel)
def s69_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,7,[0,1,2,3],false)]
theorem s69_Z_ok : ∀ s ∈ s69_Z, SliceProp true s69_R s69_T s := by
  intro s hs
  simp only [s69_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s69_s_0
  · exact s69_s_1
  · exact s69_s_2
  · exact s69_s_3
  · exact s69_s_4
  · exact s69_s_5
def s69_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[(1,0,2)]),(4,[]),(0,[]),(2,[]),(3,[])]
def s69_t : Tabs := (s69_C.map (mkCut true s69_Z),[],[[]],[1,2,3,4,5,9,10,12,13,14,17,18,19,26,28,30],[0,6,7,8,11,15,16,20,21,22,23,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s69_tp : TabsP true s69_R s69_T s69_t := mkTabsP (cutsGood s69_Z_ok (by decide +kernel)) (by decide +kernel)
def s69_PM : List Nat := s69_t.mts.map (Nat.pow 2)
def s69_QM : List Nat := s69_t.xts.map (Nat.pow 2)
def s69_C16 := toC16 s69_t.cuts
def s69_K16 := toC16 (s69_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s69_cfg : DagCfg true s69_R s69_T s69_E s69_t 6 6 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s69_PM s69_QM s69_C16 s69_K16 := mkDagCfg s69_B s69_tp (by decide +kernel)
def s69_P : List (List Nat) := [[3,1,0,4,2,5]]
def s69_d_7 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s69_l_7 : LevelN true s69_T 7 s69_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s69_P 20 [0xe21e1544030101e2,0x5e15443b]) s69_cfg (LevelN_nil true s69_T 6) rfl rfl (by decide +kernel)
def s69_x_7 := toC16 s69_d_7
theorem s69_n_7 : 1 = s69_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s69_L : LowN true s69_R s69_T 8 := lowSearch s69_B s69_l_7 (by decide +kernel)

def s70_T : Nat := 6127840527955687038
def s70_R : List Nat := [0,1,2,3,4]
def s70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s70_B : baseOK s70_T s70_R s70_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s70_s_0 : SliceProp true s70_R s70_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s70_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_1 : SliceProp true s70_R s70_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s70_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_2 : SliceProp true s70_R s70_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s70_B s55_B s55_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_3 : SliceProp true s70_R s70_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s70_B s56_B s56_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_4 : SliceProp true s70_R s70_T (18446462603027742720,4,[0,2,3],false) := mkSlice (w := 16) s70_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_5 : SliceProp true s70_R s70_T (868082074056920076,4,[0,3,4],true) := mkSlice (w := 2) s70_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_6 : SliceProp true s70_R s70_T (57421771435671756,3,[0,2,4],true) := mkSlice (w := 2) s70_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_7 : SliceProp true s70_R s70_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s70_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_8 : SliceProp true s70_R s70_T (1095216660735,5,[0,1,2],false) := mkSlice (w := 0) s70_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s70_s_9 : SliceProp true s70_R s70_T (11068046444225730969,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s70_B s26_B s26_L (by decide +kernel)
def s70_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,4,[0,2,3],false),(868082074056920076,4,[0,3,4],true),(57421771435671756,3,[0,2,4],true),(3689292520605548544,4,[0,2,3],false),(1095216660735,5,[0,1,2],false),(11068046444225730969,7,[0,2,3,4],false)]
theorem s70_Z_ok : ∀ s ∈ s70_Z, SliceProp true s70_R s70_T s := by
  intro s hs
  simp only [s70_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s70_s_0
  · exact s70_s_1
  · exact s70_s_2
  · exact s70_s_3
  · exact s70_s_4
  · exact s70_s_5
  · exact s70_s_6
  · exact s70_s_7
  · exact s70_s_8
  · exact s70_s_9
def s70_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(2,[]),(5,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(1,0,3)]),(1,[(1,0,2)]),(2,[(1,1,3)]),(0,[]),(1,[(1,1,3)]),(1,[(1,0,3),(1,1,3)]),(1,[]),(1,[(2,0,2)]),(1,[(2,0,3)]),(0,[(2,3,0)]),(4,[(2,0,1)]),(3,[(0,0,1)]),(9,[(2,3,0)]),(1,[(1,0,3),(2,4,2)]),(1,[(1,1,3),(1,0,3),(2,5,2)]),(0,[(2,3,0),(1,1,4)]),(9,[(2,3,0),(1,1,4)]),(6,[]),(3,[(2,1,0),(1,2,4)]),(3,[(2,1,0)])]
def s70_t : Tabs := (s70_C.map (mkCut true s70_Z),[],[[]],[1,2,3,4,5,6,9,10,12,13,14,17,19,24,26,28,30],[0,7,8,11,15,16,18,20,21,22,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s70_tp : TabsP true s70_R s70_T s70_t := mkTabsP (cutsGood s70_Z_ok (by decide +kernel)) (by decide +kernel)
def s70_PM : List Nat := s70_t.mts.map (Nat.pow 2)
def s70_QM : List Nat := s70_t.xts.map (Nat.pow 2)
def s70_C16 := toC16 s70_t.cuts
def s70_K16 := toC16 (s70_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s70_cfg : DagCfg true s70_R s70_T s70_E s70_t 26 26 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s70_PM s70_QM s70_C16 s70_K16 := mkDagCfg s70_B s70_tp (by decide +kernel)
def s70_P : List (List Nat) := [[1,0,3,8,2,16,26,18,27,28,17,5,4,30,9,21],[22,24,23,15,11,14,13,7,6,10,29,12,20,19,25]]
def s70_d_5 : List (List Nat) := [[w31,w137,w199,w280],[w98,w137,w214,w255,w275,w280],[w137,w214,w255,w275,w280]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s70_l_5 : LevelN true s70_T 5 s70_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s70_P 22 [0x4b4b25e11e1c1ae3,0x6b556b5b5b4b555b,0x1e5]) s70_cfg (LevelN_nil true s70_T 4) rfl rfl (by decide +kernel)
def s70_x_5 := toC16 s70_d_5
theorem s70_n_5 : 3 = s70_d_5.length := rfl
def s70_d_6 : List (List Nat) := [[w31,w137,w163,w199,w275],[w32,w137,w199,w275,w280],[w98,w137,w199,w255,w275,w280],[w133,w137,w199,w255,w275,w280],[w137,w199,w255,w279,w280]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s70_l_6 : LevelN true s70_T 6 s70_d_6 := levelStep_fast (nl := 3) (nx := s70_x_5) (decHints s70_P 96 [0xe169e11e2c1e1de4,0xe11e01e27b37b35,0x80e2ce102e11e200,0x2714e8b03301e292,0x1e13c1e178b1e10e,0x270ea1e1003303e2,0xe1a12271e1a1e10e,0x9e9b3e14e01e9b1,0x9e1614e]) s70_cfg (s70_l_5) s70_n_5 rfl (by decide +kernel)
def s70_x_6 := toC16 s70_d_6
theorem s70_n_6 : 5 = s70_d_6.length := rfl
def s70_d_7 : List (List Nat) := [[w5,w137,w163,w199,w255,w275],[w20,w137,w163,w199,w255,w275],[w137,w163,w199,w255,w262,w275],[w137,w163,w199,w255,w275,w279],[w137,w199,w255,w275,w280]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s70_l_7 : LevelN true s70_T 7 s70_d_7 := levelStep_fast (nl := 5) (nx := s70_x_6) (decHints s70_P 104 [0x3e16e02eab8e10e0,0xe0be100114e01eab,0xb2e03e45ebb5e0bc,0xe0b3e02e41ebb1e0,0xe01ecb1e1b00fe07,0x3e000fe1b3e01e41,0xedb1e14e05e4decb,0xe12b9e1001e15e01,0xeeb0e161be0dedb9,0xeb911fb0e02b3e01,0x1b0088e09e]) s70_cfg (s70_l_6) s70_n_6 rfl (by decide +kernel)
def s70_x_7 := toC16 s70_d_7
theorem s70_n_7 : 5 = s70_d_7.length := rfl
def s70_d_8 : List (List Nat) := [[w137,w163,w199,w255,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s70_l_8 : LevelN true s70_T 8 s70_d_8 := levelStep_fast (nl := 5) (nx := s70_x_7) (decHints s70_P 21 [0x6fb008901e0c1e3b,0x5e0c0e3b2b7e3b0,0x1e]) s70_cfg (s70_l_7) s70_n_7 rfl (by decide +kernel)
def s70_x_8 := toC16 s70_d_8
theorem s70_n_8 : 1 = s70_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s70_L : LowN true s70_R s70_T 9 := lowSearch s70_B s70_l_8 (by decide +kernel)

def stop_T : Nat := 6127841335398266494
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,5,21),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s52_B s52_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,9,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s61_B s61_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s63_B s63_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s65_B s65_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (23925738098196565,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (93823560602965,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14355442858917939,5,[0,2,4,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292520605548544,7,[0,2,3,5],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (225176545447116,5,[0,2,3,5],true) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348813882916864,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16557098929935,7,[0,1,3,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,1,3,5],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1095216660735,6,[0,1,2,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71776119077928960,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s53_B s53_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214277877760,4,[0,1,2,4],false) := mkSlice (w := 32) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (281470681743360,6,[0,1,2,3],false) := mkSlice (w := 32) stop_B s57_B s57_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) stop_B s60_B s60_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (361695345157406720,3,[1,3,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13245679143948,4,[0,3,5],true) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (868068828377776128,4,[0,3,5],true) := mkSlice (w := 18) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (876173328588,3,[0,2,5],true) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14355442855575552,3,[0,2,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (225176545394688,4,[0,2,3],false) := mkSlice (w := 34) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (65280,4,[0,1,2],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (11068046444225730969,8,[0,2,3,4,5],false) := mkEqSlice (src := 0) (dst := 1) stop_B s66_B s66_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12273903644374837845,6,[0,1,2,4,5],false) := mkEqSlice (src := 0) (dst := 3) stop_B s67_B s67_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (12297829381041378645,7,[0,1,2,3,4],false) := mkEqSlice (src := 0) (dst := 5) stop_B s64_B s64_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (14757395256390660915,9,[0,1,2,3,4],false) := mkEqSlice (src := 1) (dst := 5) stop_B s68_B s68_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17361641477348724495,8,[0,1,2,3,4],false) := mkEqSlice (src := 2) (dst := 5) stop_B s69_B s69_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (18446462598732906495,9,[0,1,2,3,4],false) := mkEqSlice (src := 4) (dst := 5) stop_B s70_B s70_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4,5],false),(3689348814741910323,9,[0,2,3,4,5],false),(1085102592571150095,8,[0,1,3,4,5],false),(71777214294589695,7,[0,1,2,4,5],false),(281470681808895,9,[0,1,2,3,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(18446744069414584320,7,[0,1,2,3,4],false),(23925738098196565,4,[1,2,4,5],false),(93823560602965,5,[1,2,3,5],false),(14355442858917939,5,[0,2,4,5],false),(3689292520605548544,7,[0,2,3,5],false),(225176545447116,5,[0,2,3,5],true),(3689348813882916864,6,[0,2,3,4],false),(16557098929935,7,[0,1,3,5],false),(1085086035472220160,6,[0,1,3,5],false),(1095216660735,6,[0,1,2,5],false),(71776119077928960,5,[0,1,2,5],false),(280375465148160,5,[0,1,2,5],false),(16711935,6,[0,1,2,4],false),(71777214277877760,4,[0,1,2,4],false),(281470681743360,6,[0,1,2,3],false),(4294901760,5,[0,1,2,3],false),(5519032976645,3,[1,3,5],false),(361695345157406720,3,[1,3,5],false),(13245679143948,4,[0,3,5],true),(868068828377776128,4,[0,3,5],true),(217020518463700992,4,[0,3,4],false),(876173328588,3,[0,2,5],true),(14355442855575552,3,[0,2,4],false),(3689292519746568192,4,[0,2,3],false),(225176545394688,4,[0,2,3],false),(251662080,4,[0,1,4],false),(65280,4,[0,1,2],false),(11068046444225730969,8,[0,2,3,4,5],false),(12273903644374837845,6,[0,1,2,4,5],false),(12297829381041378645,7,[0,1,2,3,4],false),(14757395256390660915,9,[0,1,2,3,4],false),(17361641477348724495,8,[0,1,2,3,4],false),(18446462598732906495,9,[0,1,2,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
  · exact stop_s_34
  · exact stop_s_35
  · exact stop_s_36
  · exact stop_s_37
  · exact stop_s_38
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(26,[]),(18,[]),(0,[]),(12,[]),(22,[]),(8,[]),(15,[(1,0,3)]),(7,[]),(6,[]),(13,[(2,3,0)]),(18,[(1,0,2)]),(20,[(1,0,2)]),(19,[]),(12,[(1,1,2)]),(29,[]),(28,[]),(2,[(1,0,4)]),(15,[(1,0,2)]),(23,[]),(20,[(1,2,3)]),(2,[]),(13,[(1,0,2)]),(2,[(2,2,0)]),(13,[(2,2,0)]),(13,[(0,0,2)]),(21,[]),(18,[(2,0,2)]),(0,[(2,4,2)]),(1,[(2,0,1),(2,4,5)]),(13,[(1,0,3),(0,2,4)]),(1,[(2,4,0),(1,1,5)]),(1,[(0,0,2),(1,1,5)]),(1,[(2,4,0)]),(18,[(2,2,3)]),(1,[(0,2,4),(1,1,5)]),(10,[(0,0,2),(1,1,4)]),(5,[(1,0,2)]),(4,[(1,0,3),(1,0,4)]),(1,[(2,0,1),(1,2,5)]),(24,[]),(1,[(1,0,4),(1,0,2)]),(10,[(1,1,2)]),(2,[(2,2,0),(1,0,4)]),(1,[(1,1,2),(2,5,0)]),(1,[(1,0,1),(2,4,0)]),(1,[(2,4,0),(2,0,1)]),(31,[(2,0,2)]),(1,[(1,0,4),(2,0,2)]),(1,[(1,0,2)]),(10,[(1,0,1)]),(16,[]),(1,[(2,0,2)]),(1,[(1,0,1)]),(1,[(1,1,2),(0,0,5)]),(1,[(2,0,2),(2,4,5)]),(1,[(1,1,2)]),(1,[(2,4,2),(1,0,5)]),(1,[(1,1,2),(1,0,4)]),(6,[(1,0,3)]),(1,[(1,0,1),(1,2,5)]),(1,[(2,2,0),(1,1,5)]),(1,[(0,2,4)]),(1,[(1,0,1),(1,1,2)]),(1,[(2,0,1)]),(1,[(0,2,4),(1,0,5)]),(4,[(2,4,0),(1,0,4)]),(1,[(2,4,2)]),(1,[(0,0,4)]),(1,[(2,2,0)]),(1,[(0,0,2)]),(4,[(1,0,4),(1,0,2)]),(1,[(0,0,2),(1,1,5),(1,0,4)]),(1,[(1,0,4),(2,2,0)]),(37,[(1,0,2)]),(5,[(1,0,4)]),(1,[(0,2,4),(1,1,2)]),(1,[(2,4,0),(1,1,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,4,0),(1,0,2)]),(1,[(2,0,1),(1,4,5)]),(1,[(1,0,4)]),(1,[(1,0,1),(2,5,2)]),(1,[(2,4,2),(1,1,2)]),(32,[(1,0,2)]),(27,[]),(1,[(1,0,4),(2,0,1)]),(1,[(1,0,4),(1,0,1)]),(1,[(0,0,2),(1,1,5),(1,0,2)]),(1,[(2,4,1)]),(1,[(2,4,2),(1,1,5)]),(1,[(1,0,4),(0,0,2)]),(1,[(0,0,4),(1,1,5)]),(1,[(2,0,2),(1,1,5)]),(1,[]),(1,[(2,2,0),(1,1,2)]),(1,[(1,0,2),(2,5,1)]),(1,[(2,2,1),(1,0,4)]),(18,[(2,0,3)]),(13,[(2,3,2),(1,0,4)]),(1,[(2,0,1),(1,0,1)]),(2,[(2,0,3)]),(1,[(2,2,1)]),(1,[(1,1,2),(2,0,5)]),(1,[(2,4,0),(2,0,2)]),(16,[(1,0,3)]),(1,[(2,4,2),(2,0,5)]),(1,[(0,2,4),(2,0,5)]),(1,[(0,0,2),(1,0,2)]),(1,[(0,0,2),(2,4,5)]),(1,[(2,2,1),(1,0,5)]),(4,[(1,2,3),(1,0,4)]),(29,[(1,1,2)]),(1,[(2,4,2),(2,0,2)]),(1,[(1,0,1),(2,4,0),(1,1,6)]),(34,[]),(4,[(1,0,2)]),(10,[(1,0,1),(1,0,3)]),(1,[(2,0,2),(0,2,4)]),(1,[(2,2,1),(1,0,2)]),(6,[(2,0,3)]),(1,[(2,2,0),(2,0,2)]),(1,[(2,0,2),(1,4,5)]),(4,[(0,0,4)]),(5,[]),(5,[(2,4,0)]),(5,[(1,2,3),(1,0,4)]),(10,[(1,0,2),(1,0,3)]),(3,[(2,2,0)]),(4,[(1,2,3),(1,0,2)]),(1,[(1,0,2),(2,0,1)]),(4,[(2,4,3),(1,0,4)]),(4,[(1,2,3)]),(13,[(0,2,3),(1,0,4)]),(10,[(1,0,1),(1,1,2)]),(12,[(1,0,2)]),(5,[(2,0,3)]),(1,[(2,4,2),(2,0,1)]),(1,[(1,0,1),(0,0,4)]),(1,[(1,0,1),(2,2,0)]),(1,[(1,0,1),(2,2,0),(1,1,6)]),(1,[(1,0,2),(1,0,1)]),(1,[(1,0,1),(0,0,2)]),(10,[(1,0,1),(1,2,4)]),(5,[(1,2,3)]),(5,[(1,0,3)]),(1,[(2,0,1),(0,2,4)]),(1,[(2,2,1),(2,0,5)]),(1,[(1,0,2),(2,0,2)]),(1,[(1,0,1),(2,0,2)]),(1,[(2,0,1),(2,2,5)]),(17,[(1,0,3)]),(1,[(2,2,0),(1,1,5),(1,0,4)]),(1,[(2,0,1),(1,2,5),(1,0,4)]),(10,[(2,0,1),(1,0,1)]),(10,[(0,0,2),(1,1,4),(1,0,3)]),(5,[(2,0,2)]),(21,[(2,0,3)]),(1,[(2,4,2),(1,0,1)]),(4,[(2,4,3),(1,0,5)]),(30,[]),(4,[(0,0,3),(2,4,5)]),(18,[(0,0,2)]),(10,[(1,1,2),(0,0,4)]),(1,[(1,0,4),(2,5,2),(2,0,2)]),(10,[(1,0,1),(2,4,2)]),(35,[]),(1,[(1,0,2),(1,1,2),(1,0,1)]),(5,[(1,2,3),(1,0,2)]),(1,[(1,0,2),(2,0,4)]),(1,[(1,1,2),(0,0,5),(2,4,2)]),(1,[(2,4,2),(1,1,2),(1,0,1)]),(1,[(2,4,2),(1,0,5),(1,1,2)]),(1,[(2,4,2),(1,0,5),(2,0,2)]),(1,[(2,4,2),(1,0,5),(2,0,1)]),(1,[(1,1,2),(2,5,3),(1,0,4)]),(10,[(2,3,0),(1,0,1)]),(29,[(2,0,1)]),(10,[(2,0,2),(1,0,3)]),(4,[(2,0,3),(1,4,5)]),(4,[(2,4,3),(1,0,2)]),(1,[(2,4,0),(1,1,2),(1,0,1)]),(4,[(0,0,3),(1,2,5)]),(1,[(1,0,1),(2,4,5)]),(1,[(1,0,1),(0,4,5)]),(2,[(2,0,2)]),(1,[(1,0,1),(0,2,5)]),(10,[(1,1,2),(2,4,0)]),(10,[(2,2,0),(1,1,2)]),(1,[(0,0,2),(1,1,5),(1,0,1)]),(1,[(1,0,4),(2,5,2),(1,0,2)]),(1,[(1,0,4),(0,2,5),(2,0,2)]),(1,[(1,0,4),(0,2,5),(1,0,2)]),(1,[(1,0,4),(1,0,1),(2,6,2)]),(1,[(2,0,2),(2,4,5),(1,0,1)]),(1,[(0,0,2),(2,4,5),(1,0,1)]),(4,[(1,0,4)]),(2,[(2,0,4)]),(1,[(2,2,0),(2,0,1)]),(4,[(0,0,3),(1,4,5)]),(1,[(1,0,4),(1,0,1),(1,2,6)]),(1,[(2,4,2),(2,0,2),(1,0,4)]),(1,[(1,0,1),(2,4,2),(1,0,6)]),(1,[(1,1,2),(0,0,5),(0,2,4)]),(1,[(0,2,4),(1,0,5),(1,1,2)]),(1,[(0,2,4),(1,1,2),(1,0,1)]),(24,[(1,0,2)]),(17,[(1,0,2)]),(1,[(2,4,0),(1,1,2),(2,6,0)]),(1,[(2,2,0),(1,1,2),(1,0,4)]),(1,[(1,0,2),(1,1,2),(1,0,4)]),(6,[(1,2,3),(1,0,3)]),(1,[(1,1,2),(1,0,4),(1,0,1)]),(1,[(2,2,0),(1,1,2),(1,0,1)]),(1,[(1,0,1),(2,5,2),(1,1,2)]),(1,[(2,2,0),(2,0,1),(1,0,4)]),(1,[(1,0,2),(2,5,1),(1,0,4)]),(1,[(1,0,2),(2,5,1),(1,0,1)]),(1,[(2,0,1),(1,2,5),(1,0,1)]),(1,[(1,1,2),(1,0,1),(2,4,2),(1,0,7)]),(1,[(1,1,2),(0,0,5),(0,2,4),(1,0,7)]),(1,[(1,0,4),(2,5,2),(0,2,4),(1,0,7)]),(12,[(1,1,2),(1,0,2)]),(5,[(0,0,3)]),(4,[(1,2,3),(2,4,3)]),(4,[(2,0,3),(2,4,5)]),(37,[(2,0,2)]),(15,[(2,0,2)]),(4,[(1,0,2),(1,3,5),(1,0,4)]),(4,[(1,2,3),(1,0,4),(1,0,2)]),(4,[(1,2,3),(2,3,0),(1,0,4),(1,0,2)]),(10,[(0,0,2),(1,1,4),(1,0,2)]),(1,[(0,2,4),(1,0,1)]),(9,[]),(36,[(1,0,2)]),(4,[(1,0,2),(0,4,5)]),(4,[(1,0,2),(2,5,3)]),(4,[(1,0,2),(2,4,3),(1,0,6)]),(1,[(0,2,4),(1,1,5),(2,0,1)]),(1,[(0,2,4),(1,1,5),(1,0,1)]),(1,[(0,2,4),(2,0,2),(1,0,4)]),(1,[(0,2,4),(1,0,5),(1,0,4)]),(1,[(0,2,4),(1,0,5),(2,0,2)]),(1,[(1,0,2),(2,2,1),(1,0,4)]),(1,[(2,2,1),(1,0,5),(1,0,4)]),(11,[(2,3,0)]),(1,[(1,1,2),(2,5,0),(1,0,4)]),(4,[(1,2,3),(2,5,0),(1,0,4)]),(5,[(1,2,3),(2,5,0)]),(14,[(2,3,0)]),(1,[(1,0,1),(2,2,0),(1,0,4)]),(4,[(2,3,0),(1,0,4),(1,0,2)]),(1,[(1,0,1),(0,0,2),(1,0,4)]),(1,[(1,0,2),(2,0,1),(1,4,6)]),(4,[(1,2,3),(1,0,2),(2,4,3),(1,0,7)]),(1,[(1,1,2),(1,0,1),(2,2,0),(1,0,4)]),(18,[(1,0,2),(0,0,2)]),(18,[(1,1,3)]),(33,[]),(4,[(1,2,3),(2,4,3),(1,0,2)]),(4,[(2,0,3),(2,4,3),(1,0,6)]),(18,[(1,0,2),(2,4,3)]),(4,[(1,2,3),(1,0,3),(1,0,4)]),(16,[(2,3,0)]),(4,[(1,0,3),(2,5,2),(1,0,4)]),(5,[(1,0,3),(1,0,4)]),(38,[(1,0,2),(1,0,4)]),(36,[(2,0,2),(1,0,2)]),(0,[(1,0,1)]),(2,[(2,0,3),(1,0,4)]),(25,[]),(1,[(0,2,4),(1,1,5),(1,0,1),(2,7,2)]),(38,[(1,0,2),(1,0,4),(2,6,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,5,6,9,10,12,13,14,17,18,19,20,22,26,28,30,33,35,36,37,40,41,42,44,45,46,49,51,56,58,60,62],[0,7,8,11,15,16,21,23,24,25,27,29,31,32,34,38,39,43,47,48,50,52,53,54,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 273 273 (Nat.pow 2 29 - 1) 35 29 (Nat.pow 2 29) (mkRep 29 35) (Nat.pow 2 1015 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,3,5,7,8,6,11,9,15,12,10,13,19,4],[17,16,18,26,28,20,22,14,23,21,40,24,27,37,30,51],[25,74,43,38,85,292,47,274,84,285,287,59,105,284,300,34],[275,306,291,314,273,277,276,282,288,289,315,296,302,367,99,392],[123,280,281,283,286,295,290,297,299,301,330,368,428,75,124,112],[278,293,294,298,303,128,316,120,336,333,341,381,346,348,421,358],[391,397,400,401,433,377,125,33,98,308,279,313,307,320,319,323],[324,326,335,329,339,342,340,382,394,455,349,355,362,366,375,388],[384,386,393,399,398,405,409,440,310,304,305,309,317,318,331,334],[337,395,378,347,351,354,357,359,364,360,371,372,369,373,436,376],[379,396,410,413,438,446,321,322,46,29,151,311,312,36,168,332],[327,325,328,343,345,380,457,423,350,352,356,374,383,387,390,407],[427,445,442,101,136,131,156,45,66,493,49,145,71,474,129,52],[157,143,154,177,134,126,338,160,456,422,365,370,353,361,425,385],[389,406,412,416,417,418,419,443,439,344,432,452,454,453,451,55],[48,82,39,44,31,166,32,484,35,111,81,116,155,230,211,117],[163,127,363,135,424,140,426,133,206,411,408]]
def stop_d_4 : List (List Nat) := [[w137,w223,w255,w281,w288],[w142,w163,w229,w266,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0xdc]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w6,w142,w163,w229,w269,w282],[w8,w35,w137,w163,w223,w288],[w9,w35,w62,w137,w163,w229],[w9,w93,w163,w229,w269,w288],[w9,w142,w163,w229,w269,w282],[w11,w33,w137,w163,w199,w266],[w11,w35,w137,w163,w199,w266],[w12,w35,w137,w163,w199,w268],[w12,w35,w137,w163,w268],[w12,w137,w163,w261,w268,w288],[w12,w137,w163,w262,w268,w288],[w13,w93,w163,w229,w269,w288],[w15,w93,w163,w229,w269,w288],[w17,w137,w255,w274,w280,w282],[w18,w93,w163,w229,w275,w288],[w18,w142,w163,w229,w275,w288],[w26,w137,w163,w268,w275,w288],[w27,w137,w163,w268,w275,w288],[w33,w137,w163,w229,w266,w275],[w35,w62,w128,w163,w229,w275],[w35,w62,w137,w163,w223,w275],[w35,w62,w142,w163,w229,w275],[w35,w137,w163,w229,w266,w275],[w35,w137,w163,w229,w268,w275],[w35,w137,w163,w268,w272,w275],[w48,w137,w240,w255,w280,w282],[w58,w137,w240,w255,w280,w282],[w62,w142,w163,w229,w255,w275],[w93,w163,w229,w266,w275,w288],[w93,w163,w229,w269,w275,w287],[w95,w163,w261,w268,w275,w288],[w96,w163,w229,w255,w264,w282],[w131,w163,w229,w255,w264,w282],[w137,w142,w163,w199,w266,w275],[w137,w163,w199,w255,w271,w282],[w137,w163,w223,w255,w276,w288],[w137,w163,w255,w267,w271,w282],[w137,w164,w223,w255,w275,w288],[w137,w240,w255,w257,w280,w282],[w137,w240,w255,w258,w280,w284],[w141,w142,w163,w229,w275,w282],[w142,w163,w229,w269,w275,w288],[w142,w163,w229,w269,w275,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 36 [0xe4d550e41fababdc,0x81d58cc0cc22cc21,0x5dc9d41cccc221d5,0x80cc20]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 43 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w20,w137,w142,w163,w199,w282],[w6,w46,w142,w163,w199,w255,w282],[w6,w48,w137,w163,w199,w255,w282],[w6,w137,w142,w163,w199,w269,w282],[w6,w142,w163,w199,w229,w255,w282],[w8,w137,w163,w223,w255,w288],[w8,w137,w163,w223,w262,w282],[w9,w33,w137,w163,w229,w269,w282],[w9,w35,w137,w163,w199,w229,w282],[w9,w35,w137,w163,w199,w229,w288],[w9,w37,w137,w163,w199,w229,w282],[w9,w59,w137,w163,w229,w255,w282],[w9,w62,w137,w163,w229,w255,w282],[w9,w62,w137,w163,w229,w255,w288],[w9,w93,w137,w163,w229,w269,w282],[w9,w93,w163,w199,w229,w255,w288],[w9,w96,w163,w229,w255,w269,w282],[w9,w99,w137,w163,w217,w229,w255],[w9,w99,w137,w163,w229,w255,w269],[w9,w99,w163,w199,w229,w255,w288],[w9,w131,w163,w229,w255,w269,w282],[w9,w137,w163,w199,w229,w253,w282],[w9,w137,w163,w199,w229,w253,w288],[w9,w137,w163,w199,w229,w254,w282],[w9,w137,w163,w199,w231,w255,w282],[w9,w137,w163,w199,w255,w272,w282],[w9,w137,w163,w199,w255,w273,w288],[w9,w137,w163,w201,w229,w255,w282],[w9,w137,w163,w212,w229,w255,w282],[w9,w137,w163,w217,w229,w255,w282],[w9,w137,w163,w229,w251,w269,w282],[w9,w137,w163,w229,w255,w258,w282],[w9,w137,w163,w229,w255,w267,w282],[w9,w137,w163,w229,w255,w269,w288],[w9,w137,w163,w229,w262,w269,w282],[w9,w142,w163,w199,w229,w255,w282],[w11,w137,w163,w199,w255,w266,w282],[w11,w137,w163,w199,w255,w266,w288],[w12,w137,w163,w199,w253,w268,w288],[w12,w137,w163,w199,w255,w268,w288],[w12,w137,w163,w253,w268,w288],[w12,w137,w163,w255,w268,w288],[w13,w93,w137,w163,w199,w269,w288],[w13,w93,w137,w163,w229,w269,w282],[w13,w96,w137,w163,w199,w255,w288],[w13,w137,w163,w199,w253,w269,w288],[w13,w137,w163,w199,w255,w266,w288],[w13,w137,w163,w229,w255,w269,w288],[w14,w137,w163,w199,w255,w272,w282],[w14,w137,w163,w255,w267,w272,w282],[w15,w46,w93,w163,w199,w255,w288],[w15,w57,w137,w163,w199,w262,w288],[w15,w59,w137,w163,w199,w255,w288],[w15,w93,w137,w163,w199,w269,w288],[w15,w93,w163,w199,w229,w255,w288],[w15,w96,w137,w163,w199,w255,w288],[w15,w103,w137,w163,w199,w255],[w15,w137,w149,w163,w199,w255,w288],[w15,w137,w163,w199,w212,w255,w288],[w15,w137,w163,w199,w255,w258,w288],[w15,w137,w163,w199,w255,w273,w288],[w15,w137,w163,w199,w262,w269,w288],[w15,w137,w163,w223,w255,w288],[w15,w137,w163,w229,w255,w269,w288],[w17,w137,w163,w255,w267,w280,w282],[w17,w137,w163,w255,w274,w275,w282],[w18,w35,w137,w163,w229,w275,w288],[w18,w93,w137,w163,w199,w275,w288],[w18,w137,w142,w163,w199,w275,w288],[w18,w137,w163,w229,w255,w275,w288],[w26,w137,w163,w199,w253,w275,w288],[w27,w137,w163,w199,w253,w275,w288],[w28,w137,w163,w269,w275,w282],[w33,w62,w137,w163,w229,w255,w275],[w33,w137,w163,w199,w266,w275],[w33,w137,w163,w229,w269,w275,w288],[w33,w137,w163,w229,w269,w275,w291],[w34,w46,w142,w163,w199,w275,w284],[w35,w46,w93,w163,w199,w275,w288],[w35,w46,w142,w163,w199,w275,w288],[w35,w48,w137,w163,w199,w275,w288],[w35,w62,w93,w137,w163,w199,w275],[w35,w62,w128,w137,w163,w199,w275],[w35,w62,w137,w142,w163,w199,w275],[w35,w62,w137,w163,w206,w275],[w35,w62,w137,w163,w229,w255,w275],[w35,w62,w137,w163,w229,w275],[w35,w93,w163,w199,w229,w275,w288],[w35,w96,w137,w163,w199,w275,w288],[w35,w128,w163,w199,w229,w275,w288],[w35,w137,w139,w163,w199,w275,w288],[w35,w137,w163,w199,w212,w275,w288],[w35,w137,w163,w199,w223,w275,w288],[w35,w137,w163,w199,w229,w253,w275],[w35,w137,w163,w199,w261,w275],[w35,w137,w163,w199,w266,w275],[w35,w137,w163,w199,w268,w275],[w35,w137,w163,w223,w275,w288],[w35,w137,w163,w229,w269,w275,w288],[w35,w137,w163,w267,w275],[w35,w137,w163,w268,w275],[w35,w142,w163,w199,w229,w275,w288],[w37,w46,w137,w163,w229,w275,w282],[w41,w137,w163,w199,w226,w255,w282],[w43,w137,w163,w223,w255,w275,w288],[w44,w137,w163,w199,w275,w282],[w45,w137,w163,w229,w269,w275],[w46,w142,w163,w199,w255,w275,w284],[w46,w142,w163,w199,w255,w275,w288],[w46,w142,w163,w229,w255,w275,w282],[w48,w137,w163,w199,w255,w275,w284],[w48,w137,w163,w199,w255,w275,w288],[w48,w137,w163,w199,w255,w280,w282],[w48,w137,w163,w229,w255,w275,w282],[w48,w137,w163,w240,w255,w275,w282],[w48,w142,w163,w229,w255,w275,w282],[w58,w137,w163,w199,w255,w280,w282],[w58,w137,w163,w240,w255,w275,w282],[w62,w93,w163,w229,w255,w275,w288],[w62,w99,w137,w163,w229,w255,w275],[w62,w128,w163,w229,w255,w275,w288],[w62,w137,w142,w163,w199,w255,w275],[w62,w137,w163,w202,w255,w275,w288],[w62,w137,w163,w223,w255,w275,w288],[w93,w131,w163,w229,w269,w275,w282],[w93,w137,w163,w199,w266,w275,w288],[w93,w137,w163,w199,w269,w275,w287],[w93,w137,w163,w229,w269,w275,w288],[w93,w163,w229,w269,w275,w288],[w95,w137,w163,w199,w253,w275,w288],[w95,w137,w163,w253,w268,w275,w288],[w95,w137,w163,w255,w268,w275,w288],[w96,w131,w163,w229,w255,w275,w282],[w96,w137,w163,w199,w253,w275,w288],[w96,w137,w163,w199,w255,w275,w287],[w96,w163,w220,w229,w269,w275,w282],[w96,w163,w223,w229,w255,w275,w282],[w96,w163,w229,w255,w269,w275,w288],[w96,w163,w229,w255,w269,w280,w282],[w101,w137,w163,w199,w240,w275,w282],[w101,w137,w163,w199,w262,w280,w282],[w101,w137,w163,w199,w280,w282],[w103,w137,w163,w199,w255,w280],[w131,w163,w199,w261,w275,w282],[w131,w163,w229,w255,w269,w275,w287],[w131,w163,w229,w255,w269,w275,w288],[w131,w163,w229,w255,w269,w280,w282],[w137,w141,w142,w163,w199,w275,w282],[w137,w142,w163,w199,w269,w275,w288],[w137,w142,w163,w229,w269,w275,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 43) (nx := stop_x_5) (decHints stop_P 479 [0x2bbc9d2b8bd2fd2f,0xe2f440e1cf8b9d3b,0xe7e0dfcc4d4d0e4,0x41f4cad4d4d440e5,0xb5d011df559f0b0b,0xd44bd5d0e40b59f0,0xc0df0e540b0b2e4b,0xbc57b2e457b7b0bf,0xeabbcbcad2e4bdbc,0x2fababf6f4ab51f0,0xf60f0e3c60f3c3cf,0x3c1e4dcd0eab0e41,0xf0eab0e41f70fab5,0x70fab0e53c1e4d80,0x55f6f1e3c52d02d,0x55ec2ecbc1e7b52d,0xb3b7750ebc20e6b,0xe2b0e70e40e1cf77,0x290f8b229c5ec3c0,0xdd6dfc0dda0f190f,0xe0b0f22ed2fc12b0,0xd2e06d3d0440e3b3,0x18d51fab05ecb07,0xc1c841fab800fd7d,0x61f0e00ba02b0061,0x2b2b71f0e02b1ac0,0x202b220e02b22a0b,0x22b2bac71fac3d1e,0xe0ac0e0fc5d0b7e,0xf80aa561f2b02b,0x1edd0df3e0a500,0x7ecb0e0a0f2e06d,0xe0600f4e011f2fab,0xe6b3e160f3e55e21,0xf018d2b2b02bcc51,0xb1e51e01ecbde0a0,0xb00e6b03e11e07ec,0x1e506c0f61ecb4ea,0xf08dd570f1e57ecb,0xcf1cfd4f569f0071,0x3b3e022040e3b041,0x22fb060600441e7b,0xd0f22fb081f2081f,0x100ac2333dfcd0f2,0xf6d10f061f1e03d,0x8d0e80e403310f1e,0xd2cf33ff0dfff0df,0xec2cffce0f2d2cfb,0x4f83e021091f2101,0x1df101df444e3be,0x3e6443e3b1e6b221,0x4f810f1e61ecd0df,0x6d2b08d2b1003ff,0x2b108d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w137,w142,w163,w269,w275,w289],[w137,w163,w199,w202,w253,w275,w288],[w137,w163,w199,w216,w253,w275],[w137,w163,w199,w229,w230,w255,w282],[w137,w163,w199,w253,w272,w275,w288],[w137,w163,w199,w253,w273,w275,w288],[w137,w163,w199,w255,w257,w280,w282],[w137,w163,w199,w255,w258,w280,w284],[w137,w163,w199,w255,w272,w280,w282],[w137,w163,w199,w261,w268,w275,w288],[w137,w163,w199,w261,w269,w275,w288],[w137,w163,w199,w262,w266,w275,w288],[w137,w163,w199,w262,w268,w275,w288],[w137,w163,w212,w229,w255,w275,w288],[w137,w163,w223,w255,w269,w275,w287],[w137,w163,w229,w251,w269,w275,w288],[w137,w163,w229,w253,w268,w275,w288],[w137,w163,w229,w253,w269,w275,w288],[w137,w163,w229,w255,w266,w275,w282],[w137,w163,w229,w255,w266,w275,w288],[w137,w163,w229,w255,w268,w275,w288],[w137,w163,w229,w255,w269,w275,w287],[w137,w163,w229,w261,w269,w275,w282],[w137,w163,w229,w262,w269,w275,w288],[w137,w163,w240,w255,w257,w275,w282],[w137,w163,w240,w255,w258,w275,w284],[w137,w163,w253,w268,w272,w275,w288],[w137,w163,w255,w267,w272,w280,w282],[w137,w163,w255,w268,w272,w275,w288],[w137,w163,w261,w268,w275,w288],[w137,w163,w261,w269,w272,w275,w282],[w137,w163,w262,w268,w275,w288],[w142,w163,w199,w229,w255,w275,w288],[w142,w163,w199,w229,w255,w275,w291],[w142,w163,w229,w269,w275,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 43) (nx := stop_x_5) (decHints stop_P 177 [0xe6b0e02b0e02b2e0,0xb9c1e61e21e61e07,0x1e2fb07fa5a50446,0x22063b13f22fb17f,0xb400220021020060,0xf1d58b0f81403,0xf7d001df001df10,0xf00f1d58ed8a0f0e,0x207f0e3821006310,0x29c1d5c0fb0f817f,0xfed888b05ff01df2,0xdf11691f6111d5c0,0xcd50e122ed0dfed0,0xe060e10060063cf5,0x2e122ed0dfed0df0,0x803d8d03cf580f5,0xdf0e003f00803dfd,0x81ebd0df08d9def0,0x2e0fdadef0df0]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 185 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w96,w137,w163,w199,w255,w275,w282],[w1,w96,w137,w163,w199,w255,w275,w282],[w1,w137,w163,w229,w255,w269,w275,w282],[w2,w137,w163,w229,w255,w269,w275,w282],[w3,w9,w137,w163,w199,w229,w255,w282],[w6,w137,w142,w163,w199,w255,w282],[w8,w137,w163,w199,w223,w255,w282],[w8,w137,w163,w223,w255,w282],[w9,w26,w137,w163,w199,w255,w282],[w9,w33,w137,w163,w199,w229,w255,w282],[w9,w41,w137,w163,w199,w229,w255,w282],[w9,w42,w137,w163,w199,w229,w255,w282],[w9,w46,w137,w163,w229,w255,w282],[w9,w93,w137,w163,w199,w229,w255,w282],[w9,w99,w137,w163,w199,w229,w255],[w9,w99,w137,w163,w199,w229,w255,w282],[w9,w137,w163,w199,w229,w251,w255,w282],[w9,w137,w163,w199,w229,w255,w262,w282],[w9,w137,w163,w199,w229,w255,w273,w282],[w9,w137,w163,w199,w229,w255,w282,w288],[w9,w137,w163,w199,w229,w255,w282,w291],[w9,w137,w163,w199,w229,w255,w282,w292],[w9,w137,w163,w199,w229,w255,w288],[w9,w137,w163,w199,w255,w273,w282],[w9,w137,w163,w229,w255,w269,w282],[w13,w93,w137,w163,w199,w269,w282],[w13,w96,w137,w163,w199,w255,w282],[w13,w131,w137,w163,w199,w255,w282],[w13,w137,w163,w199,w255,w269,w288],[w13,w137,w163,w229,w255,w269,w282],[w15,w20,w137,w163,w199,w255,w288],[w15,w46,w137,w163,w199,w255,w288],[w15,w57,w137,w163,w199,w255,w288],[w15,w93,w137,w163,w199,w255,w288],[w15,w128,w137,w163,w199,w255,w288],[w15,w137,w163,w199,w229,w255,w288],[w15,w137,w163,w199,w255,w262,w288],[w15,w137,w163,w199,w255,w269,w288],[w17,w137,w163,w255,w267,w275,w282],[w18,w35,w137,w163,w199,w275,w288],[w18,w137,w163,w199,w255,w275,w288],[w19,w35,w137,w163,w199,w275,w288],[w20,w33,w137,w163,w199,w275,w288],[w20,w35,w137,w163,w199,w275,w288],[w20,w62,w137,w163,w199,w255,w275,w288],[w20,w137,w142,w163,w199,w275,w282],[w20,w137,w163,w199,w251,w275,w288],[w20,w137,w163,w199,w253,w275,w288],[w20,w137,w163,w199,w261,w275,w282],[w24,w137,w163,w253,w275,w288],[w26,w41,w137,w163,w199,w275,w282],[w26,w93,w137,w163,w199,w275,w282],[w26,w137,w163,w199,w255,w275,w288],[w26,w137,w163,w229,w269,w275,w282],[w28,w137,w163,w199,w255,w275,w282],[w33,w46,w137,w163,w199,w255,w275,w284],[w33,w46,w137,w163,w199,w255,w275,w288],[w33,w46,w137,w163,w229,w255,w275,w282],[w33,w62,w137,w163,w199,w255,w275],[w33,w131,w137,w163,w199,w275,w282],[w33,w137,w163,w199,w229,w255,w275,w288],[w33,w137,w163,w199,w229,w255,w275,w291],[w33,w137,w163,w199,w269,w275,w288],[w33,w137,w163,w229,w269,w275,w282],[w33,w137,w163,w269,w275,w289],[w34,w46,w137,w163,w199,w255,w275,w284],[w34,w46,w137,w163,w199,w275,w282],[w34,w46,w137,w163,w199,w275,w284],[w35,w46,w137,w163,w199,w255,w275,w288],[w35,w46,w137,w163,w199,w275,w282],[w35,w46,w137,w163,w199,w275,w288],[w35,w57,w137,w163,w199,w275,w288],[w35,w61,w137,w163,w199,w275],[w35,w62,w137,w163,w199,w255,w275],[w35,w62,w137,w163,w199,w275],[w35,w93,w137,w163,w199,w275,w288],[w35,w99,w137,w163,w199,w275],[w35,w128,w137,w163,w199,w275,w288],[w35,w137,w142,w163,w199,w275,w282],[w35,w137,w142,w163,w199,w275,w288],[w35,w137,w163,w199,w206,w275,w288],[w35,w137,w163,w199,w229,w255,w275,w288],[w35,w137,w163,w199,w229,w275,w282],[w35,w137,w163,w199,w229,w275,w288],[w35,w137,w163,w199,w251,w275],[w35,w137,w163,w199,w253,w275],[w35,w137,w163,w199,w262,w275,w288],[w35,w137,w163,w199,w269,w275,w288],[w37,w137,w163,w199,w229,w275,w282],[w41,w137,w163,w199,w229,w255,w275,w288],[w41,w137,w163,w199,w229,w255,w280,w282],[w42,w46,w137,w163,w229,w255,w275,w282],[w45,w137,w163,w199,w229,w255,w275],[w46,w50,w137,w163,w199,w255,w275,w282],[w46,w93,w163,w199,w255,w275,w288],[w46,w99,w163,w199,w255,w275,w288],[w46,w137,w142,w163,w199,w255,w275,w282],[w46,w137,w163,w199,w252,w275,w282],[w46,w137,w163,w199,w252,w275,w284],[w46,w137,w163,w199,w253,w275,w282],[w46,w137,w163,w199,w253,w275,w288],[w46,w137,w163,w211,w240,w255,w275,w282],[w46,w137,w163,w229,w255,w273,w275,w282],[w46,w137,w163,w229,w255,w275,w282,w291],[w46,w137,w163,w229,w255,w275,w282,w292],[w46,w137,w163,w255,w267,w275,w282],[w46,w142,w163,w199,w255,w275,w282],[w48,w137,w142,w163,w199,w255,w275,w282],[w48,w137,w163,w199,w255,w275,w282],[w50,w137,w163,w199,w255,w275,w282],[w57,w137,w163,w199,w262,w275,w288],[w58,w137,w163,w199,w255,w275,w282],[w59,w137,w163,w199,w255,w275,w288],[w59,w137,w163,w229,w255,w275,w282],[w62,w93,w137,w163,w199,w255,w275,w288],[w62,w99,w137,w163,w199,w255,w275],[w62,w128,w137,w163,w199,w255,w275,w288],[w62,w137,w163,w199,w255,w262,w275,w288],[w62,w137,w163,w229,w255,w275,w282],[w62,w137,w163,w229,w255,w275,w288],[w93,w131,w137,w163,w199,w269,w275,w282],[w93,w137,w163,w199,w202,w275,w282],[w93,w137,w163,w199,w229,w255,w275,w288],[w93,w137,w163,w199,w255,w275,w284],[w93,w137,w163,w199,w269,w275,w288],[w93,w137,w163,w229,w269,w275,w282],[w93,w163,w199,w229,w255,w275,w288],[w96,w99,w137,w163,w199,w255,w275],[w96,w131,w137,w163,w199,w255,w275,w282],[w96,w137,w163,w199,w255,w269,w275,w288],[w96,w137,w163,w199,w255,w275,w282,w285],[w96,w137,w163,w199,w255,w275,w282,w288],[w96,w137,w163,w199,w255,w275,w288],[w96,w137,w163,w229,w255,w269,w275,w282],[w96,w163,w229,w255,w269,w275,w282],[w99,w108,w137,w163,w199,w255,w275],[w99,w137,w163,w199,w229,w255,w275,w288],[w99,w137,w163,w199,w229,w255,w275,w291],[w99,w137,w163,w217,w229,w255,w275],[w99,w137,w163,w229,w255,w269,w275],[w99,w163,w199,w229,w255,w275,w288],[w101,w137,w163,w199,w262,w275,w282],[w101,w137,w163,w199,w275,w282],[w102,w137,w163,w199,w229,w255,w275],[w103,w137,w163,w199,w255,w275],[w103,w137,w163,w199,w255,w275,w288],[w128,w163,w199,w229,w255,w275,w288],[w129,w163,w199,w229,w255,w275,w282],[w131,w137,w163,w199,w251,w275,w282],[w131,w137,w163,w199,w255,w269,w275,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 185) (nx := stop_x_6) (decHints stop_P 2802 [0x20c8f0dfa1f0e0,0xfab4080885b8007c,0xe540bbc443d41f41,0xb2bccad0e8b0e6b1,0xb1e6b0e8b0e2b9d2,0xaa1e2ba3e2b5d2b3,0xf0ed2f6b6bbd1e6b,0xd4e27f9e40e74e27,0xe27f559e27f02fe4,0xd4d0e4cf2f4c2e48,0xe4d9e27f0e4d51f4,0xdf2e41e5a0df1e4b,0xc2e43ebc2e40e5a0,0xf48bc0f44e2f5bcb,0xfbb5bb8babc4c60,0xdfd01df0b0b44bbe,0x79f440b10f79fe01,0xf79f4e4e4f3e1b0e,0xe0f5bbbb89f89f79,0xdf44fcdd0c0c0ebb,0xa44b0f4ac770e0b0,0x440e0b0df2e41e1b,0xf7701dfbcbc447d,0x1baa4ac1b1b0b441,0xb7b481f491f4f4f5,0xbbb0e42d413f5bc7,0x1b57b442d0c0e7bb,0xb8b0b0b4ec1bac1b,0xb0b70f71f1b0b0b8,0xf00f1b44ec89f1b1,0x1df0b0b48b0b0b80,0x4a01df4770e4cf50,0xd440e4cf4ac4dd4e,0xb41d4d0f490f446,0x7b0e69fcda0f8b0b,0xe69fabcd0fbc0c7b,0xb37f1b0e99f5ebc0,0xd461f4fc13f1b1b7,0xb47b499f99f7d6de,0x441f41f7b44c4c47,0xcb0df4c4c60f91f4,0xb1f003b3b052e00e,0xdfcb0df0fd3b3b0,0xcdc5c5c0c0c1e0cb,0xdfa00bb0dfbb0dfd,0x3e3b015fde00ebb0,0xe5cf3b005cf5cf,0xb003b4e04c4c3b3b,0xe3b002e3b0e0aa03,0xa9ff6f1e05cf5cf0,0x23ff6fa9f50a9f,0xfa0df0015f003bfd,0xf025f00abab3e03e,0xefc0df0e99f0a033,0x23f0e03bb1f0e00,0x4c03b0e03b99f99f,0xe70e2b0df1e3b5e0,0xf78c2e3b0e2b0df1,0xf0ed2f77d2fd2fc1,0xe22e7221e3bc1fc1,0xdf2753b47f0e3b0,0x1d2e23b43f2e3b9f,0x2e6b75f0f0e5221e,0x1d1e22ed2f53f4e2,0xe50e6ba1d1d0b0e,0xb6b35f1e6b6cf6cf,0xb2b43f57f1e2b0e3,0xd2fd2f63f0ed2f72,0xe6b2e76b6b1e3b2b,0xf1e2b20e3b73f3b2,0xcf0e2b70e50e3b83,0x3b57f4e3b1e0b5e4,0x3be1f50e2d1f73e2,0xe575774e6cf3e25,0x53f45f0e6cf2bcbc,0x223e0d7767f2e1f2,0x45f2d1f1eab5ea9f,0x2bcbc77f7e1f763f,0x9c9c2005e22e2b6e,0xdcdc8b8b6060e022,0x9f660661e0cbcb06,0xf0e00e3e0df55f0b,0x2200ec9f009b07c,0xf01f200b0b00ea1e,0x7ecb00293f23e0f1,0xc9fc9f2003110220,0x3f205500ea3e0220,0x6b0e09e200b3f02a,0xd1ef6f2e00e8cf6b,0xcf1e10e010e020f0,0x10022000d0d02e8,0xdf00600e9b0e10e,0x10e0c1fc1f001e9c,0x105aa2e00e4a0df0,0xe4a0df0e100e9b01,0x65f1220c1fc1f001,0xda0df3e01e1001c2,0x9b9b0e59f00da0df,0xdf009b09d401df00,0xe6112e010e01eda0,0xb0e00f0df0f0df00,0x20efb0df211c1f59,0xe61e10e50e6269cf,0xe1fb0dffb0df001,0xe0110e010c1fc1f0,0x2f0df2f0df00662,0x15e55e22e59e2066,0x75f804e23e17e24e,0x1e8040e3b1e80808,0xe20040e3b1e82e0,0x1e44e00e1c0df440,0xdf1c0df0e0400122,0x2e43b4087f001c0,0x44001e6d0df444e,0xe01e41e02fbfb45e,0x7f0441e3b1e02e40,0x9b9b3a7f302b0e09,0xf6001302f302b060,0x6e0d3f00e20e03c3,0xe201c012f00102e2,0x1e2a0df1e02e9b03,0x9b9b0e09b02209b0,0x6c44e3f003eaa0df,0x80aa50112f22f46c,0xb0812ff3f040d9f,0x222f2026e032f80a,0xecb004e2009b9b,0xb7fe9f01e285f21e,0x22f0e09b2e0442e0,0x1df000e83eba0df0,0x4e0cbcb0f3f60f30,0xb1e01ecb02fe0c7f,0x2bee09ecb2e06ea,0x7e0602b002b3a7f3,0x1e200baa0b09b1e2,0x5e29b9b09b9b1e0,0xe200669bd7f2b02b,0x9b1e00baa0b0b9b1,0x2f10105e29b9b09b,0x7e0695f9b0100130,0xe01e205aa509b1e2,0x2b05e29b9b09b9b1,0x9b1e200669be7f10,0xe09b9b1e05aa0b0b,0x10110e011007e20,0xe20022004e502e6b,0x1fe21e02206fe05,0x3f00e20be20baa0b,0x42f2200102e26e0d,0xa00b9e2a5f0004f2,0x2004f0f7f011e200,0x1e20baa00e2b5f2e,0xa0b0e2c5f01fe200,0xf2b0e10e2bde20ba,0x6bd5f2e6b00e2bb3,0x111e00b0b10ea110,0x5f2e6b0095fe5f2b,0xe04e4b08fe06b6ba,0x4b0baa0b1e01e4b7,0xe6b01e12e2b1e07e,0x2e5206b6b0aff9f3,0xf2e6b009b9b14f00,0xb6e00e10e06b6b04,0xb0b2b1e01e6b0e02,0xe0221e2baa2b2b0,0x1f2b0e109b002e6b,0xe1e7f08f0e12b2bf,0xb2b2b1af2b01e6b0,0x2e6b1e5aa2b2b0b0,0x2b025e02b6b6bf7f,0xb5f21e05e21e02b,0xe3f22110221e2baa,0x5f14f46c6c4a3f44,0xaa5100142f2f5fe,0x6e2020e09b9e024f,0xba0b70f1e0b009b,0x93f214f08f0e03e,0x2e09b0e224f2b02b,0xd1e0bc5f1e29b6e2,0xfe0220e03e0ba0bc,0x50e020f3e01e4b01,0x19e006f1e0de4b1e,0xe51e0b1e00e4b03e,0x20f110624f01e4b0,0x116f10de4b1e50e1,0x5e010e05e51e126f,0x3e02eeb0df0024e1,0x2f3e0d20f0d00a05,0xf009b0f5f1028e03,0xb000ecb008e2002a,0x3e201f200aa00ea,0x34f4e2020e034f5e,0xf02e0ba0b80f1e0b,0xacfbb1d50e43b036,0xb6b6b9cbcf69f69f,0x79fb01df224c46f3,0x2e45e02201b1b79f,0x56f01e43b3b6b9c,0x9b9b048b441e7b3e,0xe02e6830031e02b,0xc7c1e7d0df02f2e6,0x2e033e243f795f67,0xf02b0108e23e02e7,0x3b3b40002f9b9bc3,0xe3c1e68861e200,0x1e26606600e1c1e2,0xc0e3c2e6263e21e6,0x20e61e26220e60e1,0xe3c1e68861e200,0x1e26606600e1c1e2,0x60e3c2e6263e21e6,0x61e21e1c26623af2,0xdfc01df6b00e20e,0x689f0e03b0e0c069,0x6b9c9c20e03b434f,0x58b8b62e061e06b,0xfb660661e0cbcb06,0xf1e0ee0dfee0dffb,0x2e0a7f0e01c1c0c3,0xa0df002fcc30f09b,0xb044f02b016e03ee,0xe02b54f5d30f02b2,0x3b40e01e6bfbfb21,0x64f0033018f043b,0xe030f4af028f054f,0xb4002e2b1e01e6b3,0xb9b9b00331e2b3b3,0x10e00e63e01e6b02,0x3f0df3f0df1e10,0x62fbfb21e053f511,0x3306043b3b42e0,0x600ccf5af038f1e6,0x6010606044e0602e,0xdf06001e8d0df02e,0xf660e07ebb67f801,0x2dbb00661e9d0d,0xf0b0bab3f1e1c54f,0x27e00e20a5f52fd3,0x3e01e23b3b41e03e,0x6f0300211e20040f,0x20060104f74f026,0xe240f2e2006e5b0e,0x6e5b12f1e24ec0b1,0x40f52f74f1e2a3f2,0x2f221e5b90f0b2e2,0xf084f010022c5f24,0x4e3b5e8003b40062,0xe73b3b104436f0e4,0xc2e6b001d54472f1,0x2b000e70ea1e60e7,0xb2b7c7c6b6b1e31e,0xf32f0e14400e1002,0xe03037c7c82f7c72,0xffd51e2b1e1d0df0,0xe411e063f5b3f94,0x872fdb362f3001e8,0x60e81e5d0df8882f,0x880b1f7b88fc7b6,0xf0dfe3f2e80e7c0e,0x8882f87c33af0dfa,0xddbf0df048852f7c,0xe057fbf0dfe5f811,0xe0225f0df5f0df23,0xd0df007c043b3b44,0xdf0d0df1e00d0df0,0x48f0a1f030e00d0,0xf0e076f301100a4f,0x3e022002015f7f0d,0xcf2008f0df0c0a1f,0x3b3b443e7c22dcfd,0xf0df1e07c7c12004,0xf0df2af6af6f0df6,0x4fdb03dbdb0077f7,0xfdbdb00a1f076f0a,0xb4f0fcf0cecf0a4,0xe08e22e00c0ced0c,0x4e72e010be21e72,0xb740f0033e26c1e2,0xf01e23b4080e08b8,0xe06c03b4080a0b40,0x4e270df1e1b1e042,0x8b1bb0f1b1b1e030,0xb0df0330386e05b0,0x7d1b000e800881e5,0x35e20e0227e00e1b,0xa0bac1e0b1e022e0,0x6004e63e01e24e07,0x6113e01e71e0786f,0x7af000fe3ce370df,0xe7e91df7709e0df,0x400e11e01e400e10,0x2e3c0df2e42e01e,0xe10048b441e73e03,0x555e000fe300fe01,0x2e6b2e0ce5f91df,0x6b0e12e02e50026e,0xf2b3e5002e12e03e,0xdf00e80020e4083,0x74f48833cf0dfcf,0xb1e03b414f800e40,0x60e00e41e00e40e3,0xe060e06022660110,0x1ebc0df1e68af660,0x48f84f005b1df1e0,0x3b40e09af0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w131,w137,w163,w199,w255,w269,w275,w288],[w131,w137,w163,w223,w255,w269,w275,w282],[w131,w137,w163,w229,w255,w269,w275,w282],[w131,w163,w229,w255,w269,w275,w282],[w137,w142,w163,w199,w229,w255,w275,w282],[w137,w142,w163,w199,w255,w275,w288],[w137,w142,w163,w199,w255,w275,w289],[w137,w142,w163,w199,w269,w275,w282],[w137,w143,w163,w199,w255,w275,w282],[w137,w149,w163,w199,w255,w275,w288],[w137,w163,w199,w202,w255,w275,w288],[w137,w163,w199,w203,w255,w275,w282],[w137,w163,w199,w204,w255,w275,w288],[w137,w163,w199,w205,w255,w275,w288],[w137,w163,w199,w206,w255,w275,w288],[w137,w163,w199,w211,w255,w275,w284],[w137,w163,w199,w212,w255,w275,w288],[w137,w163,w199,w215,w255,w275,w284],[w137,w163,w199,w216,w255,w275,w288],[w137,w163,w199,w217,w255,w275,w288],[w137,w163,w199,w220,w273,w275,w282],[w137,w163,w199,w221,w255,w275,w282],[w137,w163,w199,w223,w255,w275,w288],[w137,w163,w199,w223,w262,w275,w282],[w137,w163,w199,w224,w255,w275,w282],[w137,w163,w199,w227,w255,w275,w291],[w137,w163,w199,w228,w255,w275,w288],[w137,w163,w199,w229,w231,w255,w275,w282],[w137,w163,w199,w229,w251,w255,w275,w288],[w137,w163,w199,w229,w253,w255,w275,w288],[w137,w163,w199,w229,w253,w275,w282],[w137,w163,w199,w229,w253,w275,w288],[w137,w163,w199,w229,w254,w275,w282],[w137,w163,w199,w229,w255,w260,w275],[w137,w163,w199,w229,w255,w261,w275,w282],[w137,w163,w199,w229,w255,w262,w275,w288],[w137,w163,w199,w229,w255,w272,w275,w282],[w137,w163,w199,w229,w255,w273,w275,w288],[w137,w163,w199,w229,w255,w275,w283],[w137,w163,w199,w229,w255,w275,w286],[w137,w163,w199,w229,w255,w275,w290],[w137,w163,w199,w231,w255,w275,w282],[w137,w163,w199,w251,w269,w275,w288],[w137,w163,w199,w253,w261,w275,w288],[w137,w163,w199,w253,w262,w275,w288],[w137,w163,w199,w253,w268,w275,w288],[w137,w163,w199,w253,w269,w275,w288],[w137,w163,w199,w255,w257,w275,w282],[w137,w163,w199,w255,w258,w275,w284],[w137,w163,w199,w255,w258,w275,w288],[w137,w163,w199,w255,w261,w272,w275,w282],[w137,w163,w199,w255,w261,w275,w288],[w137,w163,w199,w255,w262,w275,w284],[w137,w163,w199,w255,w265,w275,w282],[w137,w163,w199,w255,w266,w269,w275,w288],[w137,w163,w199,w255,w266,w275,w282],[w137,w163,w199,w255,w266,w275,w288],[w137,w163,w199,w255,w267,w275,w288],[w137,w163,w199,w255,w268,w275,w288],[w137,w163,w199,w255,w269,w275,w287],[w137,w163,w199,w255,w272,w275,w282],[w137,w163,w199,w255,w273,w275,w288],[w137,w163,w199,w261,w269,w275,w282],[w137,w163,w199,w262,w269,w275,w288],[w137,w163,w200,w255,w269,w275,w282],[w137,w163,w201,w229,w255,w275,w282],[w137,w163,w212,w229,w255,w275,w282],[w137,w163,w217,w229,w255,w275,w282],[w137,w163,w220,w229,w269,w275,w282],[w137,w163,w223,w229,w255,w269,w275,w282],[w137,w163,w223,w229,w255,w275,w282],[w137,w163,w223,w255,w275,w288],[w137,w163,w223,w262,w275,w282],[w137,w163,w229,w251,w269,w275,w282],[w137,w163,w229,w255,w258,w275,w282],[w137,w163,w229,w255,w267,w275,w282],[w137,w163,w229,w255,w269,w275,w282,w288],[w137,w163,w229,w255,w269,w275,w282,w291],[w137,w163,w229,w255,w269,w275,w288],[w137,w163,w229,w262,w269,w275,w282],[w137,w163,w253,w268,w275,w288],[w137,w163,w255,w267,w272,w275,w282],[w137,w163,w255,w267,w275,w288],[w137,w163,w255,w268,w275,w288],[w142,w163,w199,w229,w255,w275,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 185) (nx := stop_x_6) (decHints stop_P 1693 [0x3b40e0aaf07c1001,0xb42e05b1dfa1f100,0xf062f08cb1df8003,0x62f0e03b440aafa4,0x5c5cbaf09af0a4f,0x3f3e05c5c61f5c33,0xb42e064f00e3f08c,0xe02b8b501e9f3b3,0xe6b1e09b1102fe3f,0xb2e523e2b54f2b01,0x3f6b6b32f4e6baa2,0x111e00e2b116b6bd,0xe6b03e2b2e02b0e0,0xb7f0e9f5e0c7f007,0xb2b1e032f1e09b00,0xbd30f0e04a1df02,0xf1e03eca0df0032f,0x1e6b02b00885e0c7,0x2b1e30f002e2b1e0,0x6023e011004e6baa,0xf0df4f0df04e56e0,0xf1e06e3f0f501004,0x65f0e00e43b02dc,0x43b409cf1221e42e,0x43e00e43b3b2fb6e,0x5fe20e100e11e02e,0x21e02b2b02207e50,0xe2b3b3b02e21e03e,0x3e20e02b002b2b06,0x66e2b3b3b05e23e0,0xb003e72e7c3e6b6e,0x7c307c7c36f1e2,0x2e5004e2b5e890df,0x3035f5d5f154f200,0xe72e002fe24e3003,0xe03301e7002e1c02,0x72e002fe21e01e20,0x23e70e0223af202e,0xe21e06e26c09f0df,0xe020e089f89f0e06,0x20e03e20e043b3b2,0x75f0401e40e3b042,0xae03e6b0e44e00e4,0x840df408e32e03e4,0x2b66f2b2b47e56e,0xf9f102244a442e50,0xe850df0e404e33b4,0x442e01e41e04402,0xe00e43b3b2fb6e40,0xe40e044a441e75,0x2e0df20e020e01e2,0x2e021e05e24e31e2,0xf30f08064f08e0b,0x6c496f46c803b40c,0x4f4caf1e80a50104,0x5187f11f1006c12c,0x64e2820e062224fa,0x283e0ba7b71f7e7b,0x2daf64e21e80e262,0xf1e0b1eaf58f10e,0x20e0b24f2e0ba0ba,0xf7e7b64e2820e062,0xdf6e483e0ba7b00,0x8b441e79e0302e2c,0x228b52e066068f04,0x1df5100100e6a6f8,0xb7b81f7b00866090,0xf4e0df14467c3b7,0x20e404e43b4e0dfd,0x4e0ba441e75e033e,0xba447e7b33e26e4,0xa447e7b43e26e44e,0x2b03e6b02b004e0b,0xe2baa2b1e30f005e,0x2e20066092f096f2,0x20abab01e20220e0,0x8cf62c9f2114e61e,0x58f2110bf1faf8cf,0xd0e11e520f0d1e62,0xf2e0c0df204e60d0,0x6211f2111bf13b1d,0xaf20d0d1105e501e,0x91df658f61faf26d,0x6f213e24e5ce2112,0xc4f4eaba507f1e51,0x2006af611f6092f2,0x500220e2b0e2016e,0xdf7e64eaba525f1e,0xcfda1df62fb20fb1,0xb40e02e1c2e062ec,0xdf7e3003306043b3,0xe07ea1df600200c1,0x3e31c1c061e7065,0x5e05e990df0e03e3,0xf0047f701061e706,0xe68b506c0088602b,0xdf1f0df62dcf2004,0xe10e606c0192f1f0,0xd001e520f0d1e61,0xdfdf0df6006e60d,0x2e02061e7065e0df,0x201ecb5eabde202,0xdf0033f3ca9fabab,0x2000e2a0df009b1,0xc85f00be21ecbbe2,0xf003eaba3c05f1e3,0x1e01394f2b1df278,0xc01f20be21ecbbe2,0xc022004a3cd4f1e3,0x3e07e21e036c0066,0x26eab0e00e107eab,0xe06c313b1df26caf,0x20ae24e50e219e21,0xf4eaba517f1e516f,0x48f00384f00cb1d,0xeab03e20e08e20,0xfb206c00604eabaa,0x86600e7bfa1dffb2,0x4a7bb6f1e7b0e02e,0x8c0df0020e07c3e0,0xaa00550011f1e00e,0x68fe1f4e0df02010,0xe092f0e08af060e0,0x64e02bf01ecc0df0,0x10a6f1e092f0e020,0x1e2d0df0e033031,0x92f033003cf3cf3e,0x5f601df02b1df0e0,0x1e204e2023380e04,0x2e05e2021e0228e0,0xf1edb1e01e0b3d0b,0x14881edb4eacf836,0xf6c1e1b0088e0f7b,0xf1b1b3e0305e270d,0xf2e40e04008b1b10,0xf0e80db1e43b44fc,0xcb4f3003b0e48856,0xb44c51004437f0e5,0xe41e02edb0df8e43,0x2e8444c442e7b000,0x500fe840df102fe3,0x2ba2f2b2b4551f5e,0x17e373f2e50af5e1,0x600400fe850df7e3,0xe11e70e107f2f1e7,0xf096f0e06068f007,0xe897f04001edc0d,0xdf3e37e091f7b00,0x1e077e4f71e41ead,0xfe0df9c29c206c03,0x7b0e65e00e8fe0df,0xe85e058b7bf4f1e,0x9b1df0822f96f1e2,0x2041fab80037f1b0,0xf80037f1b0808f3f,0x6f3aaf382f872fa6,0x1314141e4d0df007,0xc4f1e26d5e0df661,0x3f78f23f5e0dff5f,0x3038800d1f5e0dfa,0xebb1e7a0df0a6f03,0x31e013fbb0330300,0xe10bf111ecb2e03,0xeab6391df61c1df6,0xb2e11e3cbecb3e11,0x7ecb503f1e526fc,0xdf9c29c206c0e060,0xf1e7b62e06e7b2c1,0xecb0e0dcdc8b7bc6,0xb002eab066c01e11,0xeab06fcb9e103fec,0xbf60e11bf111ecbb,0xb3e11eab6491df63,0x6fcb7e10e3c00fec,0x44f007ecb58d1e52,0xe3fadde0df083e0,0xb7f00c3f01eac0df,0xe2fde0df00881e0,0x2e0d9f]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 235 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w1,w137,w163,w199,w229,w255,w275,w282],[w1,w137,w163,w199,w255,w262,w275,w282],[w1,w137,w163,w199,w255,w269,w275,w282],[w2,w137,w163,w199,w229,w255,w275,w282],[w3,w46,w137,w163,w199,w255,w275,w282],[w3,w137,w163,w199,w229,w255,w275,w282],[w9,w137,w163,w199,w229,w255,w282],[w13,w137,w163,w199,w255,w269,w282],[w15,w137,w163,w199,w255,w288],[w16,w137,w163,w199,w255,w275,w282],[w20,w33,w137,w163,w199,w275,w282],[w20,w93,w137,w163,w199,w275,w282],[w20,w99,w137,w163,w199,w255,w275],[w20,w137,w163,w199,w229,w255,w275,w282],[w20,w137,w163,w199,w251,w275,w282],[w20,w137,w163,w199,w255,w260,w275],[w20,w137,w163,w199,w255,w275,w282,w288],[w20,w137,w163,w199,w255,w275,w283],[w20,w137,w163,w199,w255,w275,w288],[w20,w137,w163,w199,w262,w275,w282],[w21,w137,w163,w199,w255,w275,w282],[w26,w137,w163,w199,w229,w255,w275,w282],[w26,w137,w163,w199,w255,w275,w282],[w33,w46,w137,w163,w199,w255,w275,w282],[w33,w137,w163,w199,w229,w255,w275,w282],[w33,w137,w163,w199,w255,w275,w288],[w33,w137,w163,w199,w255,w275,w289],[w33,w137,w163,w199,w269,w275,w282],[w35,w137,w163,w199,w255,w275,w282],[w35,w137,w163,w199,w255,w275,w288],[w35,w137,w163,w199,w275,w282],[w35,w137,w163,w199,w275,w288],[w36,w137,w163,w199,w255,w275,w282],[w41,w137,w163,w199,w229,w255,w275,w282],[w42,w137,w163,w199,w229,w255,w275,w282],[w46,w93,w137,w163,w199,w255,w275,w282],[w46,w99,w137,w163,w199,w255,w275],[w46,w99,w137,w163,w199,w255,w275,w282],[w46,w137,w163,w199,w211,w255,w275,w282],[w46,w137,w163,w199,w215,w255,w275],[w46,w137,w163,w199,w215,w255,w275,w282],[w46,w137,w163,w199,w251,w255,w275,w282],[w46,w137,w163,w199,w255,w258,w275,w282],[w46,w137,w163,w199,w255,w262,w275,w282],[w46,w137,w163,w199,w255,w275,w282,w284],[w46,w137,w163,w199,w255,w275,w282,w288],[w46,w137,w163,w199,w255,w275,w282,w292],[w46,w137,w163,w199,w255,w275,w284],[w46,w137,w163,w199,w255,w275,w288],[w46,w137,w163,w229,w255,w275,w282],[w57,w137,w163,w199,w255,w275,w288],[w57,w137,w163,w199,w262,w275,w282],[w59,w137,w163,w199,w255,w275,w282],[w61,w137,w163,w199,w255,w275,w288],[w62,w137,w163,w199,w255,w275,w282],[w62,w137,w163,w199,w255,w275,w288],[w93,w137,w163,w199,w229,w255,w275,w282],[w93,w137,w163,w199,w255,w275,w288],[w93,w137,w163,w199,w269,w275,w282],[w96,w137,w163,w199,w255,w269,w275,w282],[w96,w137,w163,w199,w255,w275,w282],[w99,w137,w163,w199,w217,w255,w275],[w99,w137,w163,w199,w229,w255,w275],[w99,w137,w163,w199,w229,w255,w275,w282],[w99,w137,w163,w199,w255,w262,w275],[w99,w137,w163,w199,w255,w269,w275],[w99,w137,w163,w199,w255,w275,w288],[w99,w137,w163,w199,w255,w275,w289],[w99,w163,w199,w255,w275,w288],[w100,w137,w163,w199,w255,w275,w282],[w102,w137,w163,w199,w255,w275],[w119,w137,w163,w199,w255,w275,w282],[w121,w137,w163,w199,w255,w275,w282],[w128,w137,w163,w199,w229,w255,w275,w282],[w128,w137,w163,w199,w255,w275,w288],[w128,w137,w163,w199,w262,w275,w282],[w129,w137,w163,w199,w255,w275,w282],[w131,w137,w163,w199,w255,w269,w275,w282],[w131,w137,w163,w199,w255,w275,w282],[w134,w137,w163,w199,w229,w255,w275,w282],[w134,w137,w163,w199,w255,w275,w288],[w135,w137,w163,w199,w255,w275,w282],[w136,w137,w163,w199,w255,w275,w282],[w137,w138,w163,w199,w255,w275,w282],[w137,w142,w163,w199,w255,w275,w282],[w137,w149,w163,w199,w255,w275,w282],[w137,w151,w163,w199,w255,w275,w282],[w137,w163,w199,w200,w255,w275,w282],[w137,w163,w199,w201,w255,w275,w282],[w137,w163,w199,w202,w255,w275,w282],[w137,w163,w199,w205,w255,w275,w282],[w137,w163,w199,w212,w255,w275,w282],[w137,w163,w199,w215,w255,w275],[w137,w163,w199,w217,w255,w275,w282],[w137,w163,w199,w220,w229,w255,w275,w282],[w137,w163,w199,w223,w255,w275,w282],[w137,w163,w199,w227,w229,w255,w275,w282],[w137,w163,w199,w228,w255,w275,w282],[w137,w163,w199,w229,w251,w255,w275,w282],[w137,w163,w199,w229,w255,w262,w275,w282],[w137,w163,w199,w229,w255,w273,w275,w282],[w137,w163,w199,w229,w255,w275,w282,w288],[w137,w163,w199,w229,w255,w275,w282,w291],[w137,w163,w199,w229,w255,w275,w282,w292],[w137,w163,w199,w229,w255,w275,w288],[w137,w163,w199,w251,w255,w275,w288],[w137,w163,w199,w251,w269,w275,w282],[w137,w163,w199,w253,w255,w275,w288],[w137,w163,w199,w253,w275,w282],[w137,w163,w199,w253,w275,w288],[w137,w163,w199,w255,w256,w275,w282],[w137,w163,w199,w255,w258,w275,w282],[w137,w163,w199,w255,w260,w275],[w137,w163,w199,w255,w261,w275,w282],[w137,w163,w199,w255,w262,w275,w282,w288],[w137,w163,w199,w255,w262,w275,w288],[w137,w163,w199,w255,w267,w275,w282],[w137,w163,w199,w255,w269,w275,w282,w288],[w137,w163,w199,w255,w269,w275,w288],[w137,w163,w199,w255,w273,w275,w282],[w137,w163,w199,w255,w275,w283],[w137,w163,w199,w255,w275,w284],[w137,w163,w199,w255,w275,w286],[w137,w163,w199,w262,w269,w275,w282],[w137,w163,w223,w255,w275,w282],[w137,w163,w229,w255,w269,w275,w282],[w137,w163,w255,w267,w275,w282],[w137,w163,w255,w269,w275,w282,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 235) (nx := stop_x_7) (decHints stop_P 4954 [0xb7b7b003006e200,0xd35e233884e45b2e,0x2e0ba441e7100445,0xe15e00e9a0df300,0xdf00206e68c02e7,0x4e23e01e75e00e9a,0xe20e13e00e27e1df,0xb3eabcd1df022e01,0x20020cc0031005d5,0x42e0aa00eab7e08e,0xb7b7b004005e22e,0x1e4bd43e26e42e,0xdf042e0ba441e0b8,0x6000e20e00e202e0,0x61e22e020405e22e,0x661e01e205aa62e0,0xf4e20203003e2660,0xe00e205b0e28e1d,0xe06003e0b1e00e2,0xbad1e0b3e064e202,0x30df3e2c004e0ba0,0x30df45e2c1b1b7e2,0x2e88fec0e88f40e2,0xd4a0fac490f4b0f4,0x88f01fe230df4fcd,0x8fc0f88f88fec88f,0xf70f400f7d4c44e8,0xb2da4a61f8b44c80,0x90df4ccdad71fed8,0x1e01b0bea20df2e0,0xf5e010f001ea20df,0xe0f00d0f2e03d081,0xffe002fea20df2e0,0x6e21f21e4b3e21f0,0xf13f2e4fe2f22e4b,0x2ae4bb2f96d91f05,0x4e33e91e2f4f2d4f,0xe04b4b1e0201dffb,0x92e01b1b1e02c2c7,0x760df0008fe312e0,0xe013e090cfe000fe,0xdf9b01fe025f07f,0xc59f59f9b1e00e17,0x9e170df4e0fd0dcd,0xe30e1f91df133be0,0xe302fe100be3d3f3,0x1e40ae970df000f,0x1e3009af0e00e11e,0x303e7be02e860df,0x860df2e40be300fe,0xe590df33ae0ae,0xe40e05c5c0030e03,0x400d9f0e0dc1df02,0x302e590df0e404e,0x14e04498f441e73e,0xe670df61e0903fe0,0xc4c4c60e0b6f3e00,0xe670df8e033f0dcd,0xe02e4bf1e309fe07,0x9e05e30e004fe79b,0xbf3309fe01e4bf77,0x13300204e74e00e5,0x7e5bf1e0331e103e,0x2e10fd1e033f7e0,0x3003098fc1f6e70e,0x4e7be02ea70df1e,0xdf775e07e30be31,0xe5bf3e308fe05ea7,0x78c3020e392f3302,0x5bf003e31be3117e,0x5fc1fc1f1e42e0ee,0x2e7b1f01023f2e51,0x2fe314e06e391f,0x5e490df775e07e3,0x30020e3fb0e30bfe,0x19e75e100e32b1df,0xdf008e31ae33e19,0xe40ce11e42e0eeb6,0xdf9b0df002fbfb1,0x1e40e088003009b,0x3f04402e6bf6e42e,0xce0df4443f043e06,0xf5e04470f44ce0df,0x2e6bf0e0100e9b0d,0x1e6bf5e050e0abe0,0x8e067f02e453f6e0,0xc3f24f0efe07e6bf,0x30056f16f00e31e0,0x43b3b3e022fbfb03,0xc0f0f0e980df21e0,0x9077f05aa51e01e1,0x83f9b9b00f0f1e09,0xdf58f7e03e980df0,0xfbfb04a1df300bf1,0xd1df2c1df4e022,0xb3b3b0e0cb1df41e,0xe1f080e0f0f000e7,0xf00f0f04ee90df20,0x4b0df1e01e81e0d1,0x45f058b4b0dfcd1e,0xb30e111f115e0990,0x1e20e136f1105e4,0x1f02e4b11510ea11,0x1ea8f1fd1e1083fe,0x73f0001fe4b1e0,0xe135f1e900ea8f01,0x7fe0da1df004e99,0xaa0b000e12e01e4b,0xe09e4b6e00e9000b,0xe0ea1df0bfe055f1,0xe350df24e0905f,0xfab1e047f1e0d1f0,0xdf2e073f000e0e0d,0xfe055f8e002fe350,0xabe02e4b0e05e104,0x1e4b001e92e0500e,0xdcdcaa511e0112e0,0xfe001fe4b3e00e90,0xe0b5f1e011001101,0x5e4b0e1011f2b39,0x1e2003f05b1df02,0xfa5f01e4b2e51ea5,0x1b1f0c5f0d7f10f1,0x5fe4b1e05aa522f,0x5aa0eaf020e5f020,0xb00ea00b112f1e90,0x1095f08e942f9110,0xe9000baa2e00e4b0,0xa3f04f01e4bb5f0,0xe4bf3f1e900baa0b,0xe997f0e9000baa0d,0x1e4bd7f8de7fb1f1,0xf90baa0b217f1af2,0xb287ff7f21e4b942,0xa2de4b9f3f90baa0,0xf0e03e985f2e90ba,0x2e4b0e030e0fa1d,0xe01e4b5e0500eabe,0x90dcdcaa0b000e12,0xb20dfe07e4b6e00e,0xb0e09e1dfdb82fbf,0xb0e800e0c2c2c2e7,0xb9c6b814f0e06dbd,0x43e860c0c7cf9c6,0x54c7b80f1e7b43f,0xfae0dffb00e200e8,0x530df530df0ae0d,0xe2c3e0220ae1df0,0x6c0e0d5f1e01b1b0,0x5e0d5f02e7b0df20,0x41e01b8b1b2d1e1b,0x6b9c9c34e02e0df0,0xb302e0c0e300e383,0xfbfb201e1c2b66f2,0xb8fb8f71e60edb22,0xc2e603300e1c00e7,0xb1e6c0df1c1c20f1,0xe30e05bfcf33dbd,0x30e00e31b332ed6f,0xe00ed6f0701f6e71,0xbed6f1b05e30ae76,0x2e030ed6f3e29e1b,0xd6f220e01e3905e7,0x301f03005e76e00e,0xc3000e76e05ed6f3,0xe700e30e0836b9c9,0x3300e1c2b96f2b6,0x4e690df08f3e30e,0xf0e00e1c03e72edb,0xe39c4f331b335ee6,0xae30000fe7130e00,0x2e00e46e002fee6f,0xe2031ee6f004e7,0xe3003e3c4f05e71e,0x72e02e7ae09ee6f4,0x661e0629c9c2000e,0x1e1c0e03666d1df,0x661e0990605aa61e,0xf0e05e290df4e600,0xe043b3b3e05b0075,0xe31f1df030e7bf35,0x7d1df03e70e1c03,0x5e05e7bf5e30332e,0x30e280df33e01e7,0xdf03e7db662e00e3,0x80df5e60332e0bd1,0x31e23e01e75e05e2,0x1e0c4f08e72b0032,0x7f22602fe25e3033,0x7e793f20220af267,0xe25e71001231e200,0x1e31c30331e01032,0x3f22602fe20001f0,0x7e7a3f202206f268,0x2a2f1e20033b8f2,0xe1c0e01e205aa51e,0x200a2f00e1c3e00,0x1c0043e0de21c003,0x5b332e050df3e30e,0xe396f0e37d1df0e3,0xfbe327e31c4f4e70,0x61e79e5b02fe050d,0xe31e7b3fb9f22f5f,0xf0e35b332e650df3,0x9b1df7e710e38d1d,0xf3e320f2e327e31b,0xe5b00fe650df2201,0x87ff1f2226f61e79,0xf335b5b6e3e4f2e7,0xf4be35b01fe31f1d,0xe76434f401fe460d,0xe74d5f446f47ec1,0xaf0e11e7f0f6a2f6,0x20e1c9f0e130e1f,0xb1df00e28e51e5b1,0x110e5b00e160df23,0x60df1e01e50e118f,0xaf6e17e5b1e10ee1,0x1fe01e10f4f2e5e,0xebb112e00e770df6,0x7e770df8e018f001,0x20e0100ebb0bfe0,0xf65e04ebbbe0fb0e,0xbb4e064f000e060d,0xe060df2e04af001e,0xe211221109fe000f,0xa0b1e1ae20ea7e1a,0xf28e10dfe21e00ba,0x19e21e01e5b3e297,0x1e94e21ea50e21e0,0xb1c001c0e252f5e2,0x2fe244f1e200baa0,0xe235f0e20e0a00b1,0x3f0e21be2121e5b1,0xe240f8e21ea50e20,0xa0b28f15f38f5af0,0xaa0b12fe244f20ba,0x3e285f212f3e20b,0x1dfdb800eb80df20,0xe7b3edb0e04edb9e,0x3030e800e0c2c2c2,0x8884f865f03880e0,0x894f8db333eb80df,0x7b90f2e7b53f043e,0xdf0e18c110e8054c,0x120e1daf0e12e940,0xe18c8c1e121f54e,0x30e940df311f0e12,0x32e17c20f384f65f,0x100fe940df0e12e5,0x2b2b7c1e50e162f1,0x6d2e522f5e12b28f,0xdf9e15c1108e10e0,0x94fdb00ef50df9e0,0x2e0c300374f0edb,0xef50dfdb00e162f1,0xc1e12edb011000f,0x2000e12e00c81f1e,0xedb0ea1f1e02fbfb,0xaf1e01e0c3082f05,0x3e082fdb3e048f06,0xcae05e8bf0291df,0x8bf4e00cd0f0c00e,0x5e0ca1fa1fbedb5e,0x8bf0029d2391df00,0xe0c1e0a1f2edb01e,0x72f0cca4f491df02,0xe0c2e0de0cee8bf0,0x1e9bf06fe078f000,0xe00e1b093e0ecf00,0xb8e004fe9bf3e1b1,0x86fb4f6e1b8e01e1,0xb00ecf000ec8f05b,0x2e01b1b00976f0e1,0x30e1b01ec8f0e1b,0xfec8f5e1b80032e,0x883e1b07af000e30,0xb2f1bfc4e1b881e0,0xf0e00ec8f2203e1b,0xe02201e1b0e0ae1d,0x31e00e1b2e05b5b1,0xc8f20386f0b4f1e0,0xb1bdd1e1b7e0306e,0x5e09049076f0e078,0xdf308fe08c000e1b,0x111e00e12e00ef40,0x8fe004fef40df1e7,0xafe05b1e08b0e070,0xf000ed40df5b0df0,0x1b72f2e03015e07a,0x5fe004fed40df3e,0xe4b00b2fb2f02e1b,0x8f8e120e178f1105,0x386fb4f005e4b2ed,0xe4b5ed8f5e10001f,0x2e9000ed8f2e004f,0x6ed8f9f3f9be144f,0xb01fe02e4b00b2f9,0x1e90e01e1b5e01e4,0x2e1b0afe0be4b6e0,0x8f2e001fe4b00fe1,0xe4b4e96e10e200ed,0x1e4b00be1b01fe08,0xe4b6e05e91e1b7e0,0xdf301fe1910dfe07,0xe71e1038af00ed60,0x1a0df2e0bed60df1,0x7110e001fe20e04e,0xfe2ce37e23e1919e,0x20e0fb1e3009e10d,0x312e0909e7100fe0,0xf775e07e3117e03e,0x80df30afe05e390d,0xe05b0e4e8f4400ee,0xaf882ec1df25e7b0,0xdf88baf833004e48,0x44c447e7b333ee80,0xe12eb50df3e32e84,0x5b5b1e1ee1df68f1,0x3baf3e39afaafae5,0xeeb50df40e16e52e,0x5e12b5af2b2b45e5,0xfa6f7e313f2e5d7f,0x91dfe91df3e3fe1d,0xc60df07e3102fe3f,0xe11e70e01e42e0ee,0x30020e3fb0e30e07,0x19e75e100e3fb1df,0x2e34a1df3e33e19,0xe0eea60df009e30e,0x22fbfb200ce11e42,0x2f1074f5e01109cf,0xf0e9f00e5c0c0c08,0xe0bcf03af1e02e1d,0xdf0c7f82f3e074f3,0xd3b00e5cae05e630,0x2e630df0e35e03,0x999e7133ae5c1133,0xe0303e5c4e3101e3,0xfe630df5c09e30,0x7047f0e032f0de5c,0x22e00ea80df3300e,0xe04e41b01e42e02,0x41e73e0303ea80df,0xf1108e4b0e0448b4,0xf94e78e120e11c1d,0x2e001fe4b00fe3ab,0x8e4b4e96e10e21e4,0x31001e906e701fe0,0xfe07e4bae04e30ae,0x906e701fe08e4b08,0xe04e35e03e31001e,0xe04e4b06fe07e4ba,0xe4b004e9dcdcaa67,0xe4b19e0a0e05ee04,0xe930df6b0bfe000f,0x56f16fbf1df58f00,0x58b8b51125f2e10,0x5e930df2e111f10,0x2b02fa7f0d1df2b0,0x90df5119195f3e10,0x552cf90df51f3ef,0x930df02e19111f10,0xf0100ea1df0001fe,0xce100da1df01e30,0xebb9e00ee60df611,0xdf0e021e0faf001,0xdfde04ebbee00ee6,0x1e17e20bfe07ee60,0xe11e2003c8b8b3c,0xe21e8b3c3c4e1ee2,0xf035e2be113fe294,0x2e480031e01e5c0d,0x7e1df0dfe2abf1e2,0x770ea0e2880e0de2,0xe1df6e23e08045e2,0xdcaa51e021e03e28,0xe010fe20e00e20dc,0xf307fe022002202f,0x5b1e031e00ed50d,0xe092f02e4d3f4e01,0xa0afe001fed50df7,0xea50df204fe050e0,0xf3e0300d1df4e00,0x7e036f0030f8b8b3,0x8b0cfe001fea50df,0x30dfacf02fe0500e,0x2edb9e1dfdb00ed,0xaf101e0c1e11edb0,0x8fed30dfdb00e1d,0x15e0c9e12edb06e1,0x911e1b01ee6f02fe,0xb6e0bee6f5e1b4e1,0x1df001e9bf9e10e1,0x1b1e00e1b023e0ae,0x8fe9bf2e078f001e,0xbe1b9e08e1b8e00,0xeab0df442fbce4de,0x8440e5c44e8f4402,0xf25e7b000e8be1df,0xcaf04f9f882fc1d,0xbbf2e8444c444e7b,0x2e5c034e8f4301e,0x8f12e40e1a6f111e,0x5c8e10cfebbf0e16,0x2c5cf2f4e5cae18e,0xf402fbae404fe155,0x222e042e02e8b0d,0xfbe0df442e01e42e,0xc1df0448b44be0d,0x31e00ec50df31e0,0xf02e41e00e205b1e,0x1fec50df7e01c1d,0x4fe0500e8b0cfe0,0x203bf0803b7f1e06,0xf8e0df02fb09c29c,0x2f1df0e0608e0d,0x1df2e00f1df0e05b,0xe057f043e1df0bc,0x8b7bed1e7b1e01e8,0x30e034e01e7b4e05,0xdff8f0ac1df880e0,0xe06f1df00306ed80,0xb2e010464f01ebb1,0xfbbb0f1ebb0e86eb,0x34f3e01ebb3e0509,0xdf0cc1dfdb0db0e0,0xe034f06ec30df8c0,0xb0e81e0caf0464f1,0xb4e0bb00fbb7d1eb,0xe03222e02c2c00eb,0x20086f0b4f303880,0x52f28e5b3f1df3ce,0x45a0bac1e0b1001,0xf0e06e5b0e6c3e21,0x20222bf28e1f223b,0xf22332c27e19f04f,0x6f8e20e076f1e246,0x800852f2e24f1df4,0xdf040ba0b61f1e0b,0xf2845f20e01e20c1,0xb1b0b0b2af2022e3,0x20e0a2f00442c1e0,0xb9e0a2fae280030,0x80e03e0ba0b71f1e,0xdf30e8007e83e00e,0xaf32e231e5b0e750,0xe4384f65f3ac1dfb,0x50df3e286f1bb4f0,0xf1df5b5b0e302fe7,0xfcc1df1440f9e5b5,0xf4e19f114f67f4cb,0x6c3e5b7721f19fa0,0xf221bf0bf1e19f6c,0xe4be2f2e19ff7fa5,0x13129f110063bf01,0xfe4b1e01e5133f3e,0x9f1df10e1df11007,0xe11d1df0e105b121,0x98e197e54e20e500,0xec40df23e9b5f,0x1e05e1df2e00f1df,0xdcdc4c4c51e032f,0x4fec40df2e01d1df,0x21e4b16fe05b4e00,0x2e13129f0e1260bf,0xe11e51123f13d1df,0x11e1df0e10cfe4b0,0x1df2e15b121af1df,0xe597e54e23e5215d,0x1e4b3e942f911e97,0x95aa51e1206f2bf2,0x2e3c3e100fe4b12e,0x1226f1bf21e4bee1,0xe15aa5123f2d1df,0xf1df4d1df100fe4b,0x1e50e22e3c1c6f27,0xe12e01e4b4e942f9,0xe00e902e74e10e00,0xa0e0512fe0ee4b7,0xe01f1df001e7bfbe,0xf02e7102ebb2e031,0xe008fe7bf2e08d1d,0x1e4bf9e04ebb10f,0xf1e70e193e103d9f,0xe1e0df6e000fe4b,0x6b7f00e140df69e1,0x58b8b62e1b6f2e10,0xe140df02e129f100,0xf001005e1df0007f,0x54f6003e1df9d1d,0x557e1b6fae11eccf,0xe19129f100551e8b,0xdf0022e031e1008,0x8c002e103fe08e92,0x8cde12002001001e,0x1e920df3009f0d6e,0x2e13013303ac1df0,0x7fe920df1e01e7,0xbf02018f006e1df0,0xd0d00e8c04af020c,0xd1df0e500e7038f0,0x29f65e8cc5f0103,0xdbf05f2e8c100e0d,0xe075f02f1df0e01e,0x58b8b500303e1df6,0x9fedbf3e00e1df00,0xb0bfe0500e8bbe00,0x1003f1df9e0500e8,0xe22e0200491df003,0xecb0e01ecb3e001f,0x73f1e01d1df2e02,0xe0aa00eab0e02e1,0xed1df201001e2001,0x1eab1b2eab1e03e2,0xea30df220090df,0x1df010e5b5f1df5b,0xcbf03c7f62f106e,0xeebf5a4f291df3,0x2e5b009fea30df1e,0x51e20ecb2e5b01e1,0xebfe5f0105d1df2e,0x1df5021febfe0f4e,0xf03f00e20fd1dfdd,0xe01ec30dfd4f2eeb,0x9e0cbf001ebb0db6,0xebb0afe0dec30df2,0xdf01e4bbe02c2c02,0x11e92e7100103dc1,0xe3b0df2e000fe4b,0xe5b1e4b6e92e51e0,0x91e7366f3bd1df31,0xaa79e5b00fe4b11e,0x23ec1df31e4b7e97,0xfe4b11e92e71e1,0xf00fe11e7c0df1e1,0x1df000ee40df7a0d,0x1ebb3e030111e06f,0xee40df2e06e1df00,0xafe0bbbb06fe004f,0xf115c3e8f31ebbf0,0xee1df12e70e1fe1d,0xdf1e100febbf0e1,0xfe16b0df60f1e6b,0xe00ef30df7a0df0,0x33af94f806f1df08,0x7f1b48f6af300bcf,0xf1df3f1df01b37f3,0x6fef30df7af05d5,0xdf8863f008be1df8,0xf0e7b30011e8fce1,0x4f1df039fc0f0e39,0xe7b00e1b00cbbdcb,0x9f1bd1f0e00f1df0,0xe39f2e039f10f0e3,0xf8f1df01e11edbf0,0x9f1df1058b8b5007,0x8b8b0be1bedbf4e1,0x12e01ecb0e12e05,0x6e00ecb0e06eab1e,0x107fe055fce0decb,0x4e07e]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 128 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w137,w163,w199,w255,w275,w282],[w3,w137,w163,w199,w255,w275,w282],[w20,w137,w163,w199,w255,w275,w282],[w33,w137,w163,w199,w255,w275,w282],[w46,w137,w163,w199,w255,w275,w282],[w57,w137,w163,w199,w255,w275,w282],[w61,w137,w163,w199,w255,w275,w282],[w93,w137,w163,w199,w255,w275,w282],[w99,w137,w163,w199,w255,w275],[w99,w137,w163,w199,w255,w275,w282],[w128,w137,w163,w199,w255,w275,w282],[w134,w137,w163,w199,w255,w275,w282],[w137,w163,w199,w229,w255,w275,w282],[w137,w163,w199,w251,w255,w275,w282],[w137,w163,w199,w255,w262,w275,w282],[w137,w163,w199,w255,w269,w275,w282],[w137,w163,w199,w255,w275,w282,w288],[w137,w163,w199,w255,w275,w282,w289],[w137,w163,w199,w255,w275,w282,w292],[w137,w163,w199,w255,w275,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 128) (nx := stop_x_8) (decHints stop_P 1159 [0x5b0e4be5f8e4b0e1,0x92c0e910e918f911,0xd31e4bfbf0e91b0e,0xbf1e92e713cc1239,0x2125d100fe4babfa,0xe15e97aa11e27aa,0x5e4b0e1a5f0e1f7f,0xe12c3e15b0e4b2af,0xe10ad51f04e4b1b0,0xfe4b11e905aa51,0x5e49f04fe15aa2e0,0xac05b0cd014f05b0,0x3b0df1e98f1b0f8f,0x74f9b0f0103b0df,0xf01e49f4af1dd09,0xd2e712d1ac011039,0x2e0ee49f0ec077de,0xc001011e0798f98f,0x1100798f080f0e0f,0x40df0e1f3f0e1b5f,0xe15b0e17cf1102e3,0xdf4b1101b1102c3,0xf1e1000fc0f00e34,0xf10a8f8b8ba8f180,0x1fe340df00e181,0xa8f8b8b01003d0,0xf4b30e5bde100d0f,0xd13ebc6feb3e040d,0x71b1b107fcd354ff,0x3f15f131b1b2c32c,0x9f117f03f93d3f92,0xbc6f0eeb1e040dff,0xf1e73e2f3b1f30ee,0xebeb05fd4f7b6f25,0x8f79eeb00fe040df,0x700fad33f8d7b8fb,0xe142f0e1b8f7b8f,0xb102e660df0e197f,0x5e11b0e12c0e11ee,0x3f110eeb01e660df,0x143f1054c4c50e15,0x660df51e10eeb00e,0x110be17eeb1e106e,0x50df0e1eaf0e1c5f,0x1b1102c8e19102e9,0xe10eeb01e950df1e,0xe163f101b8b8b1b1,0x8eebae950df1e200,0xf0e1f8fde1ebeb11,0xb0e1d5f0e12e540d,0xf1b1e131f2c4e15,0x83fdb1e540df5e15,0x4c4c512d2e1dbe2f,0xfe540df0e1f0f115,0xe12e0c0e135f1100,0x11ec2ffbff1f93fc,0xbb2fb2f2e11b145f,0x1b05f73f1b1ec2f1,0xbb2fb2f1b1ec55f1,0xb11bb9f1aec2f1b1,0xf2e4b1bb2fb2f2e1,0x15b0e124f1103ec2,0xec2f1101b1102c8e,0x8b1b1e10d4fd1f01,0xf1f1f193f1101b8b,0xb2e004fec2fabfab,0xb2fee11b0b3f02e1,0xdf0e149f0e101b1,0x1e162f01f1e12e64,0xb10efd0df3e1ebeb,0xdf87f2e165f2e11,0x122f15c312f31e64,0x40df0e185f12e72e,0xbee12e5c1e100fe6,0xaf1102e440df12e4,0x1b1102c8e15b0e10,0x7f01e440dfc2f110,0x2e11af11e71e103e,0xe50f2e000fe440df,0xf1eeb1e530dfde10,0xf90f06f12f2eebc6,0x8fe7f1b2c2c1b83,0xdf1b73fd1f9da2f,0xbebc6febeb07fe53,0xf26f120f8eeb94fe,0xcf1b16da0f71f40,0xf1b1b31f0cff2f3e,0x1b113f9bd934f116,0xf51f46ff5f0e0cf,0xee30df4b1e0cfc,0x61f164f11008df5f,0x5f1058b8b51fc3e1,0x1007fee30df00e17,0x10eb15b184f15af1,0xe158b8b00e156f0e,0xf8f00fe11b1102c7,0x122f10b1f06f01e,0xbb09f09fbb2e1ac,0xf8f055f0cc44f28f,0xb053f0066f0007fe,0xebb067f05b040f05,0xb2e0101ac49f1e01,0x90101b00e09f0bbb,0xf30df0bb09f11090,0xeeb94feb00e830df,0x5fd7f35f1066f010,0x1be1f47fcd040f09,0x38f01b090df090df,0xe830df0b9f05d52f,0x2eeb01e12eeb009f,0x56f001013eeb72f,0x60f3e480df1b3d0e,0x90101b031f480df,0x21e4b0e480df1109,0xb1ed28f1225f08f,0x993f0e911af10baa,0x38f10cfe4b119f1f,0x63f2e95b10baa212,0xf10baa157f2e95b9,0x902f91981f1e9175,0xf2e98c991f9e0f2e,0x92c2e950f98c8c21,0x10eeb01e4b0e931f,0xb3f1e901baa1b100,0x8fe4ba3f2e904f9,0x102e19eeb072f00,0x4f1e9019d0f0e90e,0x4b9902c2e91b2e9f,0xa0b1e1033f46f01e,0x4b11e91e11e900ba,0xe9000baa2e00afe,0xe11e904fe11e91e1,0x5bb6fa2f5b1efbf1,0x21f8cf0f7d44f85f,0xbff1fc2f93f8c21f,0xb43f5b52f5b00fef,0x77f995b8c21f21f5,0xc3fa7f8c21f21f8c,0xe4c0df8ce4f10f99,0x70f1]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w137,w163,w199,w255,w275,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 47 [0xfebadeceb1ee50df,0xf31f50f60f5dfc80,0xfcd9daced2d50f31,0xbddebeee50dfeb70,0xb50f31f31feb51fe,0xf31f50ff2febb0fe,0xfbdcc7d90f50f31,0x31f50f31f5]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12318902738311285121
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [9, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 34) (p3 := 35) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127577__k13

theorem PEqualNP.Outside.V_meta_127577__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318902738311285121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318902738311285121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127577__k13.upper, PEqualNP.Outside.V_meta_127577__k13.lower⟩
