import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130072__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0x3030303030303030
def w4 : Nat := 0xeeeeeeeeeeeeeeee
def w5 : Nat := 0x2222222222222222
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xfafafafafafafafa
def w8 : Nat := 0xa0a0a0a0a0a0a0a
def w9 : Nat := 0xc0c0c0c0c0c0c0c
def w10 : Nat := 0x3232323232323232
def w11 : Nat := 0x5454545454545454
def w12 : Nat := 0x5050505050505050
def w13 : Nat := 0xcececececececece
def w14 : Nat := 0xa8a8a8a8a8a8a8a8
def w15 : Nat := 0xa0a0a0a0a0a0a0a0
def w16 : Nat := 0xe0e0e0e0e0e0e0e0
def w17 : Nat := 0xdcdcdcdcdcdcdcdc
def w18 : Nat := 0x4444444444444444
def w19 : Nat := 0x8888888888888888
def w20 : Nat := 0xc0c0c0c0c0c0c0c0
def w21 : Nat := 0xff00ff00ff00ff00
def w22 : Nat := 0x3300330033003300
def w23 : Nat := 0xf500f500f500f500
def w24 : Nat := 0xaf00af00af00af00
def w25 : Nat := 0xe0e0e0e0e0e0e0e
def w26 : Nat := 0xbb00bb00bb00bb00
def w27 : Nat := 0x5500550055005500
def w28 : Nat := 0xf2f2f2f2f2f2f2f2
def w29 : Nat := 0xeecceecceecceecc
def w30 : Nat := 0xfaf0faf0faf0faf0
def w31 : Nat := 0xf000f000f000f00
def w32 : Nat := 0xf3f0f3f0f3f0f3f0
def w33 : Nat := 0xcfcccfcccfcccfcc
def w34 : Nat := 0xaa00aa00aa00aa00
def w35 : Nat := 0xcc00cc00cc00cc00
def w36 : Nat := 0xffff0000ffff0000
def w37 : Nat := 0xfa00fa00fa00fa
def w38 : Nat := 0x3333000033330000
def w39 : Nat := 0xfafa0000fafa0000
def w40 : Nat := 0xcccc0000cccc0000
def w41 : Nat := 0xafaf0000afaf0000
def w42 : Nat := 0xf5f5f0f0f5f5f0f0
def w43 : Nat := 0xa0a0f0f0a0a0f0f0
def w44 : Nat := 0xf0f00000f0f00000
def w45 : Nat := 0xf0f00000f0f0000
def w46 : Nat := 0x5555000055550000
def w47 : Nat := 0xff000f00ff000f00
def w48 : Nat := 0xbb000b00bb000b00
def w49 : Nat := 0xfafaf0f0fafaf0f0
def w50 : Nat := 0xf2f00000f2f00000
def w51 : Nat := 0xcfcccccccfcccccc
def w52 : Nat := 0x300030003000300
def w53 : Nat := 0x3300000033000000
def w54 : Nat := 0xf8f8f8f8f8f8f8f8
def w55 : Nat := 0xf8f80000f8f80000
def w56 : Nat := 0x7700770077007700
def w57 : Nat := 0xf8f88888f8f88888
def w58 : Nat := 0xf0f00000f0f0
def w59 : Nat := 0xe0eeeee0e0eeeee
def w60 : Nat := 0xf4f4f4f4f4f4f4f4
def w61 : Nat := 0xfffff0f0fffff0f0
def w62 : Nat := 0xf5f50000f5f50000
def w63 : Nat := 0xaaaa0000aaaa0000
def w64 : Nat := 0xf4f44444f4f44444
def w65 : Nat := 0x1300130013001300
def w66 : Nat := 0xce00ce00ce00ce00
def w67 : Nat := 0x3100310031003100
def w68 : Nat := 0x3b3b0a0a3b3b0a0a
def w69 : Nat := 0xee00cc00ee00cc00
def w70 : Nat := 0x1100330011003300
def w71 : Nat := 0xeeeecccceeeecccc
def w72 : Nat := 0xffccffccffccffcc
def w73 : Nat := 0x5454fcfc5454fcfc
def w74 : Nat := 0xfcfc0000fcfc0000
def w75 : Nat := 0x303000003030000
def w76 : Nat := 0xc0cfcfc0c0cfcfc
def w77 : Nat := 0x8a8a8a8a8a8a8a8a
def w78 : Nat := 0xf2f0f2f0f2f0f2f0
def w79 : Nat := 0xddff0000ddff0000
def w80 : Nat := 0x8aaa8aaa8aaa8aaa
def w81 : Nat := 0x300000003000000
def w82 : Nat := 0xfcff0000fcff0000
def w83 : Nat := 0xf3f0f0f0f3f0f0f0
def w84 : Nat := 0xf3f3f0f0f3f3f0f0
def w85 : Nat := 0x300330003003300
def w86 : Nat := 0xa0aaaaa0a0aaaaa
def w87 : Nat := 0xfcfcccccfcfccccc
def w88 : Nat := 0x7070707070707070
def w89 : Nat := 0x7777000077770000
def w90 : Nat := 0xeeee0000eeee0000
def w91 : Nat := 0xbbbb0000bbbb0000
def w92 : Nat := 0xecececececececec
def w93 : Nat := 0x3f003f003f003f00
def w94 : Nat := 0xf300f300f300f300
def w95 : Nat := 0xf3f30000f3f30000
def w96 : Nat := 0xbabababababababa
def w97 : Nat := 0x2200220022002200
def w98 : Nat := 0x3000300030003000
def w99 : Nat := 0xfcfcf0f0fcfcf0f0
def w100 : Nat := 0x3300ff003300ff00
def w101 : Nat := 0x8888aaaa8888aaaa
def w102 : Nat := 0xfafaaaaafafaaaaa
def w103 : Nat := 0xccc0ccc0ccc0ccc
def w104 : Nat := 0xf000f000f000f000
def w105 : Nat := 0xfcccfcccfcccfccc
def w106 : Nat := 0xff00ff0000000000
def w107 : Nat := 0xffa00000ffa00000
def w108 : Nat := 0xffffffff00000000
def w109 : Nat := 0xffa0ffa000000000
def w110 : Nat := 0xffa00000a0a00000
def w111 : Nat := 0xffaaffaaff00ff00
def w112 : Nat := 0xcfcd0000cfcd0000
def w113 : Nat := 0xfcfe0000fcfe0000
def w114 : Nat := 0xcdcd0000cfcf0000
def w115 : Nat := 0xfefe0000fcfc0000
def w116 : Nat := 0xfafa0000f0f00000
def w117 : Nat := 0xaaaaaaaa00000000
def w118 : Nat := 0xfff00000fff00000
def w119 : Nat := 0xf0f00000ffff0000
def w120 : Nat := 0xfff0fff0fff0fff0
def w121 : Nat := 0xf0f0f0f00000000
def w122 : Nat := 0xf000f0fff0fff0
def w123 : Nat := 0xfffff00000000
def w124 : Nat := 0xf0000000f0000
def w125 : Nat := 0xf0f000000000000
def w126 : Nat := 0xffa0ffa0ffa0ffa0
def w127 : Nat := 0xffff000000000000
def w128 : Nat := 0xf0a0f0a0ffa0ffa0
def w129 : Nat := 0xffa0000000000000
def w130 : Nat := 0x5fffff00000000
def w131 : Nat := 0x3320332000000000
def w132 : Nat := 0x3320332033203320
def w133 : Nat := 0x3333333300000000
def w134 : Nat := 0xffa0ffa0ffa0
def w135 : Nat := 0x5f5f00005f5f0000
def w136 : Nat := 0x5a5a5a5a5a5a5a5a
def w137 : Nat := 0xff00ff00000000
def w138 : Nat := 0xffa0ffa0a0a0a0a0
def w139 : Nat := 0x3320332020202020
def w140 : Nat := 0xff00ff00
def w141 : Nat := 0xfa00fafafafafa
def w142 : Nat := 0xff000000ffff0000
def w143 : Nat := 0xff50ff50ff50ff50
def w144 : Nat := 0xff55ff5500000000
def w145 : Nat := 0xff50ff5050505050
def w146 : Nat := 0xfaf00000faf00000
def w147 : Nat := 0x3032000030320000
def w148 : Nat := 0x301000003010000
def w149 : Nat := 0xf0fa0000f0fa0000
def w150 : Nat := 0xf0faf0faf0faf0fa
def w151 : Nat := 0xfcfeccccfcfecccc
def w152 : Nat := 0xcfcdcccccfcdcccc
def w153 : Nat := 0xfaf0faf00aa00aa
def w154 : Nat := 0xaa00aa00aa00aa
def w155 : Nat := 0x323032300220022
def w156 : Nat := 0xfaf000000aa0000
def w157 : Nat := 0x3232000030300000
def w158 : Nat := 0x101000003030000
def w159 : Nat := 0xfafafafaf0f0f0f0
def w160 : Nat := 0xfefeccccfcfccccc
def w161 : Nat := 0xcdcdcccccfcfcccc
def w162 : Nat := 0x55505550fff0fff0
def w163 : Nat := 0xaaa0aaa0aaa0aaa0
def w164 : Nat := 0xfff0fff000000000
def w165 : Nat := 0xf000f00000000
def w166 : Nat := 0xaaa00000aaa00000
def w167 : Nat := 0xaaaaa000aaaaa
def w168 : Nat := 0xfff0000000000000
def w169 : Nat := 0xfff00000ffff0000
def w170 : Nat := 0xa0aaa0aaa0aaa0aa
def w171 : Nat := 0xfff0ff00fff0ff00
def w172 : Nat := 0xfff0ff0000000000
def w173 : Nat := 0xf00ff00000000
def w174 : Nat := 0xff0fffffff00ff00
def w175 : Nat := 0xf0fffff00000000
def w176 : Nat := 0xff0fff0fff00ff00
def w177 : Nat := 0xaa00aaaaaaaaaa
def w178 : Nat := 0xfff0ff00f0f00000
def w179 : Nat := 0xfff0fff0f0f0f0f0
def w180 : Nat := 0xa0a0a0a0aaaaaaaa
def w181 : Nat := 0xa0a00000aaaa0000
def w182 : Nat := 0xf0000000ff0000
def w183 : Nat := 0xfff00000f0f00000
def w184 : Nat := 0x3330333033303330
def w185 : Nat := 0xa0aaaaaaa0aaaaaa
def w186 : Nat := 0xf000000000000
def w187 : Nat := 0xfff0ffff00000000
def w188 : Nat := 0xff0fff00ff00ff00
def w189 : Nat := 0xf00000f0f0000
def w190 : Nat := 0xff000000ff000000
def w191 : Nat := 0x5f005f005f005f00
def w192 : Nat := 0x5f5f5f5f00000000
def w193 : Nat := 0xff000000ff0000
def w194 : Nat := 0xfafafafa00000000
def w195 : Nat := 0xffaaffaa00000000
def w196 : Nat := 0xff55ff00ff55ff00
def w197 : Nat := 0xaaaaffff00000000
def w198 : Nat := 0x5f505f505f505f50
def w199 : Nat := 0xafa0afa0afa0afa0
def w200 : Nat := 0xffa0a0a0ffa0a0a0
def w201 : Nat := 0xfff0f0f0fff0f0f0
def w202 : Nat := 0xff050000ff050000
def w203 : Nat := 0x5050000ffff0000
def w204 : Nat := 0xfafafa00fafafa
def w205 : Nat := 0xff0aff0a00000000
def w206 : Nat := 0xff500000ff500000
def w207 : Nat := 0x50500000ffff0000
def w208 : Nat := 0xafafafaf00000000
def w209 : Nat := 0xff550000ff550000
def w210 : Nat := 0x55550000ffff0000
def w211 : Nat := 0xff505050ff505050
def w212 : Nat := 0x50f0000050f0000
def w213 : Nat := 0xfaf0aa00faf0aa00
def w214 : Nat := 0xffaa0000ffaa0000
def w215 : Nat := 0xf0a0f0a0ffaaffaa
def w216 : Nat := 0xfffafffaf0f0f0f0
def w217 : Nat := 0x550000ffff0000
def w218 : Nat := 0xf0500000f050000
def w219 : Nat := 0xfff5f0f0fff5f0f0
def w220 : Nat := 0xf0fa00aaf0fa00aa
def w221 : Nat := 0xf0faf0fa00aa00aa
def w222 : Nat := 0x5f0f5f0f00000000
def w223 : Nat := 0xaaf0aaf0aaf0aaf0
def w224 : Nat := 0x5050f0f05050f0f0
def w225 : Nat := 0xffaaff0000000000
def w226 : Nat := 0xf050f000f050f00
def w227 : Nat := 0xfafafffff0f0f0f0
def w228 : Nat := 0xaaa0fff0aaa0fff0
def w229 : Nat := 0x5f550f005f550f00
def w230 : Nat := 0x5f5f0f0f55550000
def w231 : Nat := 0xff55ff0055550000
def w232 : Nat := 0x50500000f0f0000
def w233 : Nat := 0xf5f5f0f0fffff0f0
def w234 : Nat := 0xaafaaafa00f000f0
def w235 : Nat := 0xfafaaaaaf0f00000
def w236 : Nat := 0xffa0ffa0fff0fff0
def w237 : Nat := 0xff55ff55ff00ff00
def w238 : Nat := 0xff0fff0f00000000
def w239 : Nat := 0xafaaafaaafaaafaa
def w240 : Nat := 0xf0ff0000f0ff0000
def w241 : Nat := 0xf00ff000f00ff00
def w242 : Nat := 0xfff0fff0ff00ff00
def w243 : Nat := 0xffaaffaaaaaaaaaa
def w244 : Nat := 0xff00ff00ff00ff0
def w245 : Nat := 0xf0000ffff0000
def w246 : Nat := 0xff0fffff00000000
def w247 : Nat := 0xf00000ffff0000
def w248 : Nat := 0xa000a0aaaaaaaa
def w249 : Nat := 0xf0000000f000000
def w250 : Nat := 0xff0fff0000000000
def w251 : Nat := 0xcfcfcfcfcccccccc
def w252 : Nat := 0xaaa0a0a0aaa0a0a0
def w253 : Nat := 0xa0a0a000a0a0a
def w254 : Nat := 0xfff0fffff0f0f0f0
def w255 : Nat := 0xffaaffaaffaaffaa
def w256 : Nat := 0x5555555500000000
def w257 : Nat := 0xff0aff0aff0aff0a
def w258 : Nat := 0xf5f5f5f500000000
def w259 : Nat := 0x50f050f050f050f0
def w260 : Nat := 0x55ff000055ff0000
def w261 : Nat := 0xf0a0f0a0f0a0f0a0
def w262 : Nat := 0xf0a0f0a0f0a0f0a
def w263 : Nat := 0xf050f050f050f050
def w264 : Nat := 0xf0f0f0f000000000
def w265 : Nat := 0xf5f0f5f0f5f0f5f0
def w266 : Nat := 0xa0f0a0f0a0f0a0f0
def w267 : Nat := 0xaaff0000aaff0000
def w268 : Nat := 0xffaaff00ffaaff00
def w269 : Nat := 0x5555ffff00000000
def w270 : Nat := 0x50505050f0f0f0f0
def w271 : Nat := 0xf000f000f000f0
def w272 : Nat := 0xf5f5f5f5f0f0f0f0
def w273 : Nat := 0xa0a0a0a0f0f0f0f0
def w274 : Nat := 0xaaaa0000ffff0000
def w275 : Nat := 0xfff00000fff0000
def w276 : Nat := 0x5550555055505550
def w277 : Nat := 0xf0000000f00000
def w278 : Nat := 0xff0f0000ff0f0000
def w279 : Nat := 0xf000f000000000
def w280 : Nat := 0xffffffff00f000f0
def w281 : Nat := 0xf0f0000000000000
def w282 : Nat := 0xff0fff00ff0fff00
def w283 : Nat := 0xf0f0ffff00000000
def w284 : Nat := 0xf0f0000ffff0000
def w285 : Nat := 0xafafafafaaaaaaaa
def w286 : Nat := 0xf0f0f000f0f0f0
def w287 : Nat := 0xf0fff0f0f0fff0f0
def w288 : Nat := 0xf000f0f0f000f0f0
def w289 : Nat := 0xff000000000000
def w290 : Nat := 0xff00ffff00000000
def w291 : Nat := 0xf000f0f0f0f0f0
def w292 : Nat := 0xff0000ffff0000
def w293 : Nat := 0xfffff0f0f0f0f0f0
def w294 : Nat := 0xf0f0f0f0f0f0
def w295 : Nat := 0xffffff00ff00ff00

def s0_T : Nat := 0x7474747474747474
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x10,0x20,0x40]
def s0_QM : List Nat := [0x1,0x2,0x8,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0xb8b8b8b8b8b8b8b8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x8,0x10,0x20,0x80]
def s1_QM : List Nat := [0x1,0x2,0x4,0x40]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x5c5c5c5c5c5c5c5c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x4,0x8,0x10,0x40]
def s2_QM : List Nat := [0x1,0x2,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xdededededededede
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,6,7],[0,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x80]
def s3_QM : List Nat := [0x1,0x20]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w3,w4],[w5,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w4,w2],[w5,w1,w2],[w0,w1,w6],[w3,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x110]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x606060606060606
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4]
def s4_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w7,w6],[w8,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w2,w7],[w8,w1,w2],[w0,w2,w6],[w9,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1010]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x9898989898989898
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x8,0x10,0x80]
def s5_QM : List Nat := [0x1,0x2,0x4,0x20,0x40]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w10,w0],[w11,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w1,w7],[w12,w0,w1],[w0,w1,w6],[w3,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [0x10]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0xd8d8d8d8d8d8d8d8
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x8,0x10,0x40,0x80]
def s6_QM : List Nat := [0x1,0x2,0x4,0x20]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0x6464646464646464
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x20,0x40]
def s7_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w0,w13],[w14,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w15,w0,w1],[w8,w0,w1],[w0,w1,w6],[w3,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x2c2c2c2c2c2c2c2c
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x8,0x20]
def s8_QM : List Nat := [0x1,0x2,0x10,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w1,w16],[w17,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w1,w4,w2],[w5,w1,w2],[w15,w1,w2],[w12,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xbebebebebebebebe
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x80]
def s9_QM : List Nat := [0x1,0x40]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w12,w4],[w18,w7]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w4,w2],[w18,w0,w2],[w0,w1,w7],[w12,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [0x110]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x2e2e2e2e2e2e2e2e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x4,0x8,0x20]
def s10_QM : List Nat := [0x1,0x10,0x40,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 0x1414141414141414
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x4,0x10]
def s11_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w4,w7],[w18,w12]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w4,w2],[w18,w0,w2],[w0,w1,w7],[w12,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 4 [0x1010]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x8484848484848484
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,7],[0,1,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x4,0x80]
def s12_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w9,w19],[w18,w20]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w19,w1,w2],[w18,w1,w2],[w0,w20,w1],[w9,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 4 [0x110]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xdfdcdfdcdfdcdfdc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,6,7,8,9,10,11,12,14,15],[0,1,5,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def s13_QM : List Nat := [0x1,0x2,0x20,0x2000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 12 4 16 18764998447377 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x23a023a023a023a0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,8,9,13],[0,1,2,3,4,6,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x20,0x80,0x100,0x200,0x2000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x400,0x800,0x1000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,1,0,3]]
def s14_d_3 : List (List Nat) := [[w15,w1,w2,w21],[w22,w0,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x3210]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 0x8b888b888b888b88
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,7,8,9,11,15],[0,1,2,4,5,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x8,0x80,0x100,0x200,0x800,0x8000]
def s15_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0x0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x45cc45cc45cc45cc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,8,10,14],[0,1,4,5,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x400,0x4000]
def s16_QM : List Nat := [0x1,0x2,0x10,0x20,0x200,0x800,0x1000,0x2000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0xccdeccdeccdeccde
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,6,7,10,11,14,15],[0,5,8,9,12,13])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x4,0x8,0x10,0x40,0x80,0x400,0x800,0x4000,0x8000]
def s17_QM : List Nat := [0x1,0x20,0x100,0x200,0x1000,0x2000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x7e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0x21a021a021a021a0
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true),(0x3333333333333333,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[5,7,8,13],[0,1,2,3,4,6,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x20,0x80,0x100,0x2000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s18_d_3 : List (List Nat) := [[w15,w1,w7,w21],[w0,w13,w2,w21],[w0,w1,w2,w23],[w0,w17,w2,w21],[w0,w24,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w15,w0,w1,w2,w21],[w0,w1,w2,w7,w21],[w8,w0,w1,w2,w21],[w12,w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 10 [0x6015401322]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 4 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 4) (nx := s18_x_4) (decHints s18_P 12 [0x7e01e11e054321e1]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0xf9c8f9c8f9c8f9c8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],true) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,8,11,12,13,14,15],[0,1,2,4,5,9,10])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x8,0x40,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x200,0x400]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s19_d_3 : List (List Nat) := [[w25,w0,w1,w21],[w0,w26,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w1,w4,w2,w21],[w18,w0,w1,w2,w21],[w22,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 8 [0x44003021]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 15 [0x2e01e11e03e13525,0x1e06]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 0x51c051c051c051c0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,7,8,12,14],[0,1,2,3,4,5,9,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x40,0x80,0x100,0x1000,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x200,0x400,0x800,0x2000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,2,3,0]]
def s20_d_3 : List (List Nat) := [[w27,w1,w2,w21],[w0,w20,w1,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x3210]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x54cc54cc54cc54cc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,10,12,14],[0,1,4,5,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x1000,0x4000]
def s21_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x800,0x2000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0xdedcdedcdedcdedc
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,6,7,9,10,11,12,14,15],[0,1,5,8,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def s22_QM : List Nat := [0x1,0x2,0x20,0x100,0x2000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x7e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0xcefccefccefccefc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,9,10,11,14,15],[0,1,8,12,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x4000,0x8000]
def s23_QM : List Nat := [0x1,0x2,0x100,0x1000,0x2000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x674067406740674
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(1,0,1)]),(0,[(1,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,4,5,6,9,10],[0,1,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x10,0x20,0x40,0x200,0x400]
def s24_QM : List Nat := [0x1,0x2,0x8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4,5,9,13,8,10,11,12,6,7,14,15]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w28,w21],[w5,w0,w2,w6,w21],[w0,w1,w13,w2,w21],[w0,w1,w29,w2,w21],[w0,w1,w2,w30,w21],[w31,w0,w1,w6,w21],[w0,w1,w2,w32,w21],[w0,w1,w33,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 14 [0x34200350413105]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 8 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w5,w0,w1,w2,w21],[w8,w0,w1,w2,w21],[w34,w0,w1,w2,w21],[w0,w1,w2,w6,w21],[w22,w0,w1,w2,w21],[w31,w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 8) (nx := s24_x_4) (decHints s24_P 116 [0x2232500414812322,0x3450041324921126,0x40b124a200431131,0x11b620530e034031,0x12122b0e12113434,0x153b100433450057,0xb24334050e025002,0xe01170100254]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 6 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 6) (nx := s24_x_5) (decHints s24_P 24 [0x12a1300916312832,0x70010b002]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 0xaefeaefeaefeaefe
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s25_QM : List Nat := [0x1,0x100,0x1000,0x4000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0xabbaabbaabbaabba
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
def s26_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,7,8,9,11,13,15],[0,2,6,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x8,0x10,0x20,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s26_QM : List Nat := [0x1,0x4,0x40,0x400,0x1000,0x4000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x98b898b898b898b8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x8,0x10,0x20,0x80,0x800,0x1000,0x8000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x40,0x100,0x200,0x400,0x2000,0x4000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0x4c5c4c5c4c5c4c5c
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,4,6,10,11,14],[0,1,5,7,8,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x10,0x40,0x400,0x800,0x4000]
def s28_QM : List Nat := [0x1,0x2,0x20,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 0xfc88fc88fc88fc88
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,7,10,11,12,13,14,15],[0,1,2,4,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x5c005c005c005c00
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[10,11,12,14],[0,1,2,3,4,5,6,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x400,0x800,0x1000,0x4000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x2000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x5c4c5c4c5c4c5c4c
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,6,10,11,12,14],[0,1,4,5,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x4,0x8,0x40,0x400,0x800,0x1000,0x4000]
def s31_QM : List Nat := [0x1,0x2,0x10,0x20,0x80,0x100,0x200,0x2000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 0xd030d030d030d030
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,12,14,15],[0,1,2,3,6,7,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x10,0x20,0x1000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x800,0x2000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x7e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x4010401040104010
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,14],[0,1,2,3,5,6,7,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x10,0x4000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 16383 2 14 16384 16385 268435455 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0xae0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0xd810d810d810d810
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s34_B s10_B s10_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,11,12,14,15],[0,1,2,3,5,6,7,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x10,0x800,0x1000,0x4000,0x8000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x2000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,2,3,0]]
def s34_d_3 : List (List Nat) := [[w12,w0,w1,w21],[w0,w35,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 2 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 2) (nx := s34_x_3) (decHints s34_P 4 [0x3210]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0xeabaeabaeabaeaba
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],true) := mkSlice (w := 4) s35_B s11_B s11_L (by decide +kernel)
def s35_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,4,5,7,9,11,13,14,15],[0,2,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x8,0x10,0x20,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s35_QM : List Nat := [0x1,0x4,0x40,0x100,0x400,0x1000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w0,w1,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x7e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0x2023a0a02023a0a0
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s36_B s14_B s14_L (by decide +kernel)
def s36_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,7,13,15,16,17,21,29],[0,1,2,3,4,6,8,9,10,11,12,14,18,19,20,22,23,24,25,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x10000,0x20000,0x200000,0x20000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x7e0]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 0x3321f0a03321f0a0
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s37_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s37_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xffff0000ffff0000,5,[0,1,2,3],true) := mkSlice (w := 16) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s37_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s37_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (0xff000000ff0000,4,[0,1,2],true) := mkSlice (w := 16) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (0x3333000033330000,4,[0,2,3],true) := mkSlice (w := 16) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (0x5500550055005500,3,[1,2,4],false) := mkSlice (w := 8) s37_B s2_B s2_L (by decide +kernel)
def s37_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],true),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xff000000ff0000,4,[0,1,2],true),(0x3333000033330000,4,[0,2,3],true),(0x5500550055005500,3,[1,2,4],false)]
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(1,0,1)]),(1,[(3,0,1)]),(3,[(3,0,3)]),(1,[(3,1,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[5,7,12,13,14,15,16,21,24,25,28,29],[0,1,2,3,4,6,8,9,10,11,17,18,19,20,22,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x20,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x200000,0x1000000,0x2000000,0x10000000,0x20000000]
def s37_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 12 12 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[2,0,4,1,3,5,6,12,13,7,20,14,15,16,8,9],[17,10,19,18,11]]
def s37_d_4 : List (List Nat) := [[w37,w38,w0,w2,w36],[w38,w0,w2,w39,w21],[w37,w0,w40,w2,w36],[w0,w41,w40,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 4 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w38,w0,w2,w7,w21,w36],[w37,w0,w1,w2,w36],[w0,w1,w2,w39,w21,w36],[w0,w41,w1,w2,w21,w36],[w38,w12,w0,w2,w21,w36],[w0,w1,w2,w42,w21,w36],[w43,w0,w1,w2,w21,w36],[w38,w0,w44,w2,w21],[w45,w0,w1,w44,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 4) (nx := s37_x_4) (decHints s37_P 23 [0x21b870b29290875,0x100556633]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 9 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w0,w1,w2,w7,w21,w36],[w12,w0,w1,w2,w21,w36],[w46,w0,w1,w2,w21,w36],[w38,w0,w2,w21,w36],[w0,w1,w44,w2,w21,w36],[w45,w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 9) (nx := s37_x_5) (decHints s37_P 149 [0x73b3b323422420e4,0x22000b1892211244,0xb002129144324b34,0x2b4b24424424421,0x412518b25b232630,0x31e55e62e0442240,0x51e03e52b6b76b0e,0x635524245e07b01e,0xa1551007b060063,0x5510036634224a1e,0xe0a009b06550a1]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 6 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 6) (nx := s37_x_6) (decHints s37_P 27 [0x30b0043e184741e3,0x2b1e11b2e31e11e,0x1e15b0]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 0xccdedfdcccdedfdc
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s38_B s24_B s24_L (by decide +kernel)
def s38_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,4,6,7,8,9,10,11,12,14,15,17,18,19,20,22,23,26,27,30,31],[0,1,5,13,16,21,24,25,28,29])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x4,0x8,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def s38_QM : List Nat := [0x1,0x2,0x20,0x2000,0x10000,0x200000,0x1000000,0x2000000,0x10000000,0x20000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1efe0]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 0x21a023a021a023a0
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s39_B s18_B s18_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[5,7,8,9,13,21,23,24,29],[0,1,2,3,4,6,10,11,12,14,15,16,17,18,19,20,22,25,26,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x20,0x80,0x100,0x200,0x2000,0x200000,0x800000,0x1000000,0x20000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x20fe0]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 0x33f020a033f020a0
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,7,15),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s40_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s40_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s40_B s31_B s31_L (by decide +kernel)
def s40_Z : List SliceD := [(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[5,7,13,20,21,22,23,24,25,28,29],[0,1,2,3,4,6,8,9,10,11,12,14,15,16,17,18,19,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x20,0x80,0x2000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x4000000,0x8000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[1,2,0,3]]
def s40_d_4 : List (List Nat) := [[w22,w0,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 1 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 1) (nx := s40_x_4) (decHints s40_P 6 [0x320110]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x3100030031000300
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,8,12),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,5,[0,1,2,4],true) := mkSlice (w := 8) s41_B s23_B s23_L (by decide +kernel)
def s41_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2,4],true)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[8,9,24,28,29],[0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x100,0x200,0x1000000,0x10000000,0x20000000]
def s41_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x40000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_5 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x3fe0]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 0xf9c88b88f9c88b88
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xff00ff00ff00ff00,7,[0,1,2,4],true) := mkSlice (w := 8) s42_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s42_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s42_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s42_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s42_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s42_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s42_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s42_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (0xff000000ff000000,4,[0,1,2],true) := mkSlice (w := 24) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (0xf000f000f000f00,4,[0,1,4],true) := mkSlice (w := 8) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s42_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (0x3300330033003300,4,[0,2,4],true) := mkSlice (w := 8) s42_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (0xaa00aa00aa00aa00,4,[1,2,4],true) := mkSlice (w := 9) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SliceProp true s42_R s42_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_14 : SliceProp true s42_R s42_T (0xf0f00000f0f,3,[0,1,3],false) := mkSlice (w := 0) s42_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_15 : SliceProp true s42_R s42_T (0xff000000ff00,3,[0,1,2],true) := mkSlice (w := 8) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_16 : SliceProp true s42_R s42_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_17 : SliceProp true s42_R s42_T (0x5500550055005500,3,[1,2,4],true) := mkSlice (w := 8) s42_B s10_B s10_L (by decide +kernel)
def s42_Z : List SliceD := [(0xff00ff00ff00ff00,7,[0,1,2,4],true),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xffff0000ffff,4,[0,1,2,3],false),(0xff000000ff000000,4,[0,1,2],true),(0xf000f000f000f00,4,[0,1,4],true),(0x2222222222222222,4,[2,3,4],false),(0x3300330033003300,4,[0,2,4],true),(0xaa00aa00aa00aa00,4,[1,2,4],true),(0xf0f00000f0f0000,4,[0,1,3],false),(0xf0f00000f0f,3,[0,1,3],false),(0xff000000ff00,3,[0,1,2],true),(0x5555000055550000,3,[1,2,3],false),(0x5500550055005500,3,[1,2,4],true)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_17
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(4,[(0,1,3)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(4,[(3,0,2)]),(1,[(3,0,1)]),(13,[(3,1,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(1,[(3,1,3)]),(0,[(1,1,2)]),(0,[(3,2,3),(1,1,2)]),(10,[(0,0,1)]),(0,[(1,1,2),(1,1,3)]),(8,[(1,1,2)]),(10,[(3,0,1),(0,1,2)]),(10,[(3,0,1)]),(10,[(0,1,2)]),(0,[(3,1,3)]),(0,[(3,2,3)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[3,7,8,9,11,15,19,22,23,24,27,28,29,30,31],[0,1,2,4,5,6,10,12,13,14,16,17,18,20,21,25,26])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x8,0x80,0x100,0x200,0x800,0x8000,0x80000,0x400000,0x800000,0x1000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s42_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x2000000,0x4000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 37 37 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[3,2,4,1,10,5,9,6,11,7,0,8,13,12,21,15],[23,14,16,26,27,39,40,43,36,18,37,44,48,49,50,51],[68,69,70,72,35,38,41,42,45,47,54,55,56,64,66,73],[75,79,80,86,87,24,25,33,46,22,52,53,57,59,61,19],[63,65,71,74,76,77,81,82,83,85,89,90,91,20,34,58],[60,62,67,28,78,84,88,92,93,98,31,32,17,30,29,94],[95,96,97,99,100,101]]
def s42_d_4 : List (List Nat) := [[w25,w0,w1,w47,w36],[w0,w48,w1,w2,w36],[w18,w1,w44,w49,w21],[w22,w0,w1,w44,w49],[w22,w0,w1,w2,w50],[w22,w0,w51,w2,w36],[w52,w53,w0,w1,w44]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x2ff1f]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 7 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w0,w1,w44,w54,w21,w36],[w0,w1,w55,w54,w21,w36],[w56,w0,w1,w44,w2,w36],[w45,w56,w0,w1,w2,w36],[w0,w1,w2,w57,w21,w36],[w58,w25,w0,w1,w21,w36],[w59,w0,w1,w2,w21,w36],[w0,w1,w44,w60,w21,w36],[w0,w26,w1,w44,w2,w36],[w0,w26,w1,w2,w36,w61],[w58,w0,w26,w1,w2,w36],[w45,w0,w26,w1,w2,w36],[w18,w1,w2,w62,w21,w36],[w18,w1,w2,w49,w21,w36],[w18,w63,w1,w44,w2,w21],[w0,w1,w2,w64,w21,w36],[w65,w22,w0,w1,w2,w36],[w0,w1,w66,w2,w21,w36],[w67,w0,w1,w2,w21,w36],[w22,w0,w1,w2,w62,w36],[w67,w22,w0,w1,w2,w36],[w68,w0,w1,w2,w21,w36],[w0,w1,w69,w2,w21,w36],[w70,w0,w1,w2,w21,w36],[w0,w1,w71,w44,w2,w21],[w0,w1,w2,w49,w72,w36],[w22,w0,w1,w2,w49,w36],[w0,w1,w44,w49,w21],[w73,w0,w1,w2,w21,w36],[w63,w0,w1,w44,w6,w21],[w70,w22,w0,w1,w2,w36],[w22,w63,w0,w1,w44,w2],[w22,w0,w1,w44,w6,w36],[w45,w22,w0,w1,w6,w36],[w22,w0,w1,w2,w74,w36],[w75,w22,w0,w1,w2,w36],[w38,w0,w1,w44,w6,w21],[w76,w0,w1,w6,w21,w36],[w22,w77,w1,w2,w36],[w22,w0,w1,w2,w78,w36],[w22,w0,w1,w79,w2,w36],[w22,w80,w1,w2,w36],[w81,w22,w0,w1,w2,w36],[w22,w0,w1,w2,w82,w36],[w52,w53,w0,w1,w2,w36],[w52,w22,w0,w1,w44,w36],[w52,w45,w22,w0,w1,w36],[w22,w0,w1,w2,w83,w36],[w53,w22,w0,w1,w44,w2],[w22,w0,w1,w2,w84,w36],[w22,w38,w0,w1,w44,w2],[w85,w22,w0,w1,w2,w36],[w86,w22,w1,w2,w36],[w22,w0,w1,w2,w87,w36],[w0,w1,w2,w84,w72,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 7) (nx := s42_x_4) (decHints s42_P 91 [0x551fb30eb1242424,0x161ab55ab1bac83b,0xeb4bb44b73312f66,0x76b79bb4b6b799ab,0x400b04bb44b0b0e,0xcc63b660bbc64667,0xb60bcdcb6cb22f0b,0xe640031fcb880b80,0x2]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 55 = s42_d_5.length := by decide +kernel
def s42_d_6 : List (List Nat) := [[w0,w1,w2,w54,w21,w36],[w0,w1,w54,w21,w36],[w88,w0,w1,w21,w36],[w56,w0,w1,w2,w36],[w89,w0,w1,w2,w21,w36],[w89,w0,w1,w2,w21],[w19,w0,w1,w44,w2,w21,w36],[w45,w19,w0,w1,w2,w21,w36],[w25,w0,w1,w2,w21,w36],[w0,w1,w90,w2,w21,w36],[w0,w1,w4,w44,w2,w21,w36],[w45,w0,w1,w4,w2,w21,w36],[w5,w0,w1,w44,w2,w21,w36],[w45,w5,w0,w1,w2,w21,w36],[w0,w1,w2,w60,w21,w36],[w0,w26,w1,w2,w36],[w0,w91,w1,w2,w21,w36],[w8,w18,w1,w2,w21,w36],[w18,w63,w1,w2,w21,w36],[w18,w0,w1,w44,w2,w21,w36],[w45,w18,w0,w1,w2,w21,w36],[w0,w1,w92,w2,w21,w36],[w22,w15,w0,w1,w2,w36],[w0,w1,w2,w39,w21,w36],[w0,w1,w2,w39,w21],[w0,w1,w13,w2,w21,w36],[w0,w1,w2,w62,w21,w36],[w8,w22,w0,w1,w2,w36],[w8,w38,w0,w1,w2,w21,w36],[w0,w1,w71,w2,w21,w36],[w0,w1,w2,w49,w21,w36],[w63,w0,w1,w2,w6,w21,w36],[w22,w63,w0,w1,w2,w36],[w63,w0,w1,w44,w2,w21],[w0,w1,w2,w42,w21,w36],[w93,w0,w1,w2,w36],[w14,w0,w1,w2,w6,w21,w36],[w22,w0,w1,w2,w6,w36],[w38,w0,w1,w2,w6,w21,w36],[w0,w1,w44,w6,w21,w36],[w45,w0,w1,w6,w21,w36],[w0,w1,w2,w74,w6,w21,w36],[w0,w1,w2,w74,w21,w36],[w75,w0,w1,w2,w21,w36],[w0,w1,w2,w94,w36],[w0,w1,w2,w95,w21,w36],[w0,w1,w2,w95,w21],[w96,w1,w2,w21,w36],[w77,w1,w2,w21,w36],[w3,w22,w0,w1,w2,w36],[w97,w22,w0,w1,w2,w36],[w98,w22,w0,w1,w2,w36],[w52,w22,w0,w1,w2,w36],[w53,w22,w0,w1,w2,w36],[w22,w38,w0,w1,w2,w36],[w22,w0,w1,w44,w2,w36],[w45,w22,w0,w1,w2,w36],[w0,w1,w2,w99,w21,w36],[w100,w0,w1,w2,w36],[w38,w101,w0,w1,w2,w21,w36],[w0,w1,w2,w84,w21,w36],[w38,w0,w1,w44,w2,w21],[w1,w2,w102,w21,w36],[w86,w1,w2,w21,w36],[w0,w1,w2,w87,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 55) (nx := s42_x_5) (decHints s42_P 1443 [0x81e01012e01212e2,0x3397aa877b7fb787,0xac7878be09e21e07,0x21e000fe11e877b7,0xa0a001e21e67e05e,0xbab5e05e21e05e80,0x77103302332bb7b7,0x6b93e01e2008aa91,0x6b91e01e2988996b,0x7e05e21e089896b9,0x3ab0b1fb10bc11e8,0xb1752071b0eb259,0xa7551221100193bb,0xb0e470e5493372ba,0x32355030354cc772,0x552baa9177190e42,0x7391cb51252b96b9,0x2742253912411b55,0xc1e01010e0515155,0x1e01e573397aa870,0xc5e05e80a0a005e5,0x3300e53531cecddd,0x26b93e08aa917710,0x511222c22b252245,0x2433550e254451b5,0xd1ed4c44522b223c,0x4c2593dc0b10c10f,0xe21c0b1752071b0,0x6aa61e1462e12020,0x64041e600f869339,0x540e645b0b0b0e60,0x4451b91e51931513,0x2b23239449449040,0xb9552baa971b792b,0x742e51b9e54592b2,0x71b793e494494474,0x2b92b92b72b72b2b,0x771e2401012140e2,0x93390daafc155144,0xb0229231219312c2,0x77535391b1d4b907,0xf883b1b9224baa9,0xd0b0b3b440440661,0x23b4644644663b41,0x40e241725939241f,0x7199441e24030323,0xf533551faa20f17,0x21b1313223c240f3,0x2250f61f6b0701b7,0x577aa6b772d9771b,0xd5260f2721753735,0xe0b3b4871f83b393,0xb2e463b50f604401,0x95930f338b5c40b0,0x4ceb4b9972d79575,0x1b335c4b1b3d5995,0x741b531310e544b,0x327aa2b79550e407,0xe61e10a0a001e623,0x1e01e11e41e11e01,0x8a688062775101e1,0x7c6c006060e03e4a,0xd3731178c0b0b70f,0x11011b3d11414394,0x7667180f14d1b6c6,0x3033007707466733,0x3737781f7c81f1e1,0x131b952527737013,0x77030391b70f4b13,0xb725521b9774baa9,0x778c4b974baa0e71,0xa3e05e467761e0,0x21e8767676761e0a,0x3e03131009449525,0x8aa971b79887373,0x944947741e098890,0x7878871b79de01e4,0xe15e51e11e589898,0x1e21e65e12e42e61,0xd2e61e15e20e1211,0x8aa2e65e11b41b45,0xb60e065d4664466,0x60644068065b0b,0x90f62b42b48445b6,0x80e4a0f0b0b3b63b,0x1f3b664466860e48,0x665b0b0b0e69b869,0xb665b686632f0e68,0xb0b6d880e63b443,0xcdcd8b0f6880e67d,0x443b0b0bd0fc0f88,0xb8866da1f60e0b3b,0xf8b80b0b8b0f80b0,0xba0ba88be0f8831,0x68c8d600b1e4880,0xb8b9d000b00e40e,0xbe0fc0f66b1f860b,0x5b5c6f0f63b46465,0xb0b9d5b66c6001f0,0x5b886d60b0b65b60,0xb0b08c5b03b443b,0x65b7cd0f5b0b0b66,0x313005252470b60b,0xe473397aa8791e01,0x90b0b91e80a0a001,0x95e090b0b91e41e0,0x5271b90392590b0b,0x778d11f31311b752,0x30077aa6b779771b,0x7790709033eb9037,0xb4d9090994944b99,0xe14114b1b339d4b1,0xe1490e4942e61e50,0x1e291e697e51e166,0x9f0f2e61e15e21e1,0x525296695e191b1b,0x613139901f1e61e1,0x73396aa]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 65 = s42_d_6.length := by decide +kernel
def s42_d_7 : List (List Nat) := [[w19,w0,w1,w2,w21,w36],[w0,w1,w4,w2,w21,w36],[w5,w0,w1,w2,w21,w36],[w18,w0,w1,w2,w21,w36],[w15,w0,w1,w2,w21,w36],[w0,w1,w2,w7,w21,w36],[w8,w0,w1,w2,w21,w36],[w12,w0,w1,w2,w21,w36],[w63,w0,w1,w2,w21,w36],[w46,w0,w1,w2,w21,w36],[w0,w20,w1,w2,w21,w36],[w0,w1,w2,w6,w21,w36],[w9,w0,w1,w2,w21,w36],[w3,w0,w1,w2,w21,w36],[w22,w0,w1,w2,w36],[w0,w40,w1,w2,w21,w36],[w38,w0,w1,w2,w21,w36],[w0,w1,w44,w2,w21,w36],[w45,w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 65) (nx := s42_x_6) (decHints s42_P 1134 [0x1e0acfb0011e0200,0xbb800a0aa1e0ab1,0xe020ccbc0030331e,0x8be042e245e24222,0x201e80c7b7bcb1e,0x252525252522e022,0x4044044040400e25,0xa52b515dc0e51540,0x82b553535dd0e5a5,0x82b1c40f40fec2b8,0xe242125220e082b,0x23230e242a2a0e21,0x40409e202022004,0x1f8821f404044044,0x87b821f3c7b7b2c2,0xe010e04c011e0500,0x3030e0fd800a0aa1,0x5fc2552022e000f0,0xbe055250d2552582,0x11e810feded1d1e8,0xa3e100e141f0e121,0x1e21b13130e161a1,0xf2e61e15e22e121,0x5421e65e11b41b42,0x252522e122121552,0xe50541747151b255,0xb10e23e464644500,0x5a52b571712b7172,0x33553530f51f1e5a,0x1f2020e162b62b55,0xd2a2a0e252200e26,0xfc2e250f23230e2a,0x10e21b3e21212211,0x41b42dad6ad64177,0x1b6ad7171717160f,0xa3e100e140e15116,0x2521b13130e161a1,0x1152525252122e15,0xe162e12e42e60e14,0xe23d2020e31e61,0xa2a0e210e271f212,0xe35e20d2e2323bd2,0xd0bbd0b41b45c423,0xc3bd0b0b1b1e36cb,0xf51500e545058e37,0x32b5a5a0e510e570,0x5252525255254232,0x3440b40b2e42e323,0x2b2e32b0b0b2b42e,0xe11e0112150e11e3,0x1aa4e10111e41e61,0x11b13130e18c611a,0xe61e162e17e02e10,0x5724d41747104401,0x141b45c4669b5427,0x80f809b602e10010,0xf171710e05d01b0,0x7a6a79b9ba0f7179,0xb7d731b376d91f9b,0xe120e050e061b69,0xf800a0aa1e09b00,0xd0fc0f0030331e0b,0x112e466417711e0,0x1718717817e01010,0x21e1a1f51e168687,0x161a1a3e19b11e0f,0x141104401b13130e,0x102e141b41b1e60e,0x6e11b01b08d60660,0xb1f0ea8449d1e61b,0x44088b801f8f0f8,0xf048b46c42d420f,0x8bc1f11f08b08d08,0xe43e02050e0d1f8b,0x42f0104e340b0b2,0x52f800a0aa1e010e,0x80b0b803e37e0303,0x62f5954291e382e3,0x1b7d972f6b190e32,0x3039c4ba9a0b9c91,0xb0b9c460f41b0440,0xc0b01b05d042e340,0xb0b1b2e30311f809,0x2ceccb5e3e1f39c0,0x92f12182f150e11d,0x11e37c360b0b63e1,0xe190f1e101a2f0e,0xe1f2e3c1f60b60b6,0xe131361a1a0e10e3,0x51b271e36313e362,0x1b7d71b1b0721b57,0x1b1ba7a0bdb70e30,0x177110f3c1c0c313,0xa0f711e3db0b0bdb,0x1fdb0bdb0bdb1b17,0xe313db7171b11e3d,0x6]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 19 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 19) (nx := s42_x_7) (decHints s42_P 33 [0xccbccbcbbabacfb,0xc2c1cecdd33dc1ea,0x1ea00f33fd4c2ea3,0x1ea0d33fc]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 0x51c0010051c00100
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s43_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s43_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s43_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (0xff00ff00ff00ff00,4,[0,1,2,4],true) := mkSlice (w := 8) s43_B s25_B s25_L (by decide +kernel)
def s43_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],true)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,3)]),(0,[(0,1,2)]),(1,[(3,0,2)]),(1,[(0,1,3)])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[8,22,23,24,28,30],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,25,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x100,0x400000,0x800000,0x1000000,0x10000000,0x40000000]
def s43_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 8 8 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0,1,2,9,3,8,10,11,14,4,12,13,7,5,6]]
def s43_d_3 : List (List Nat) := [[w103,w27,w2,w36],[w27,w1,w104,w44],[w0,w44,w105,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
def s43_x_3 := toC16 s43_d_3
theorem s43_n_3 : 3 = s43_d_3.length := rfl
def s43_d_4 : List (List Nat) := [[w27,w35,w1,w2,w36],[w27,w1,w104,w2,w36],[w27,w1,w44,w2,w21],[w3,w0,w1,w44,w21],[w0,w2,w105,w21,w36],[w103,w0,w2,w21,w36],[w0,w1,w104,w44,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 3) (nx := s43_x_3) (decHints s43_P 7 [0x6356335]) s43_cfg s43_l_3 s43_n_3 rfl (by decide +kernel)
def s43_x_4 := toC16 s43_d_4
theorem s43_n_4 : 7 = s43_d_4.length := rfl
def s43_d_5 : List (List Nat) := [[w27,w1,w2,w21,w36],[w0,w20,w1,w2,w21,w36],[w3,w0,w1,w2,w21,w36],[w0,w35,w1,w2,w21,w36],[w22,w0,w1,w2,w21,w36],[w0,w1,w104,w2,w21,w36],[w0,w1,w44,w2,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 7) (nx := s43_x_4) (decHints s43_P 28 [0x3b572b4996434511,0x8007261b1b280ba3,0x2]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 7 = s43_d_5.length := rfl
def s43_d_6 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 7) (nx := s43_x_5) (decHints s43_P 23 [0xa44762231e05ae1,0x5e0802420b1e]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 0x54cc45cc54cc45cc
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xff00ff00ff00ff00,5,[0,1,2,4],true) := mkSlice (w := 8) s44_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s44_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s44_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s44_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s44_B s31_B s31_L (by decide +kernel)
def s44_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2,4],true),(0x3333333333333333,5,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,3,6,7,8,10,14,18,19,22,23,26,28,30],[0,1,4,5,9,11,12,13,15,16,17,20,21,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x400,0x4000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x10000000,0x40000000]
def s44_QM : List Nat := [0x1,0x2,0x10,0x20,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 5 5 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0,1,2,3,4]]
def s44_d_6 : List (List Nat) := [[w0,w1,w2,w21,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 22 [0x3e13e23e03e21e1,0x3e043433e03e11e]) s44_cfg (LevelN_nil true s44_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def stop_T : Nat := 0x3321f0a02023a0a0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,16,24),(4,0,16),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0x3333333333333333,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,1,2,3,5],true) := mkSlice (w := 16) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x3333000033330000,7,[0,2,3,5],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xffffffff,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x3333333300000000,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x33003300330033,5,[0,2,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],true) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x2222222222222222,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xffff000000000000,5,[0,1,2,3],true) := mkSlice (w := 48) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,3,5],true) := mkSlice (w := 17) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x5555000055550000,4,[1,2,3,5],true) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x33333333,4,[0,2,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[1,2,3,4],false) := mkSlice (w := 33) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x3300330033003300,4,[0,2,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x5500550055005500,4,[1,2,4,5],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,4,[1,2,4,5],false) := mkSlice (w := 9) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,3,5],true) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x3333000000000000,4,[0,2,3],true) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x2222000022220000,4,[2,3,5],true) := mkSlice (w := 17) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x33000000330000,4,[0,2,5],true) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x303000003030000,4,[0,3,5],true) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x202020202020202,4,[3,4,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x5500550000000000,3,[1,2,4],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xaa00aa0000000000,3,[1,2,4],false) := mkSlice (w := 41) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x33330000,3,[0,2,3],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xaa00aa,3,[1,2,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x1111000011110000,3,[2,3,5],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(0x3333333333333333,9,[0,2,3,4,5],false),(0xffff0000ffff0000,8,[0,1,2,3,5],true),(0xffffffff00000000,8,[0,1,2,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0x3333000033330000,7,[0,2,3,5],true),(0xffffffff,6,[0,1,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0x3333333300000000,6,[0,2,3,4],false),(0xff00ff00000000,6,[0,1,2,4],false),(0x33003300330033,5,[0,2,4,5],false),(0xff00ff,5,[0,1,2,4],false),(0xff000000ff0000,5,[0,1,2,5],true),(0x303030303030303,5,[0,3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],true),(0x1111111111111111,5,[2,3,4,5],false),(0x2222222222222222,5,[2,3,4,5],false),(0xffff000000000000,5,[0,1,2,3],true),(0xaaaa0000aaaa0000,5,[1,2,3,5],true),(0x5555555500000000,5,[1,2,3,4],false),(0x5555000055550000,4,[1,2,3,5],true),(0xaaaaaaaa,4,[1,2,3,4],false),(0xffff0000,4,[0,1,2,3],true),(0x33333333,4,[0,2,3,4],false),(0xaa00aa00aa00aa,4,[1,2,4,5],false),(0xaaaaaaaa00000000,4,[1,2,3,4],false),(0x3300330033003300,4,[0,2,4,5],false),(0x5500550055005500,4,[1,2,4,5],false),(0xaa00aa00aa00aa00,4,[1,2,4,5],false),(0xa0a00000a0a0000,4,[1,3,5],true),(0x3333000000000000,4,[0,2,3],true),(0x2222000022220000,4,[2,3,5],true),(0xff000000000000,4,[0,1,2],true),(0x33000000330000,4,[0,2,5],true),(0x303000003030000,4,[0,3,5],true),(0x202020202020202,4,[3,4,5],false),(0x5500550000000000,3,[1,2,4],false),(0xaa00aa0000000000,3,[1,2,4],false),(0x33330000,3,[0,2,3],true),(0xaa00aa,3,[1,2,4],false),(0x1111000011110000,3,[2,3,5],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,5,2)]),(2,[(0,0,2),(1,5,3),(3,1,4)]),(8,[(3,1,3)]),(3,[(0,0,2)]),(11,[(0,0,2)]),(0,[(0,0,1),(1,5,2),(0,2,4)]),(0,[(0,0,1),(3,5,2)]),(0,[(0,0,1),(3,5,3)]),(0,[(0,0,1),(3,5,3),(3,2,4)]),(0,[(0,0,1),(3,5,4)]),(2,[(3,1,4),(0,0,2)]),(13,[(3,1,3)]),(7,[(0,0,2)]),(11,[(0,0,2),(1,0,2)]),(2,[(3,1,4)]),(4,[(3,0,3)]),(4,[(3,0,3),(0,2,4)]),(2,[(3,0,2)]),(4,[(0,2,3),(1,5,1)]),(0,[(0,2,4),(0,0,1)]),(4,[(0,2,4)]),(4,[(0,0,3),(0,2,4)]),(0,[(3,2,4),(0,0,1)]),(0,[(1,0,1)]),(4,[(3,0,3),(0,1,3)]),(2,[(1,0,2),(0,5,4),(3,1,4)]),(2,[(3,1,4),(1,0,2)]),(2,[(1,0,2)]),(0,[(1,0,1),(2,5,2)]),(2,[(1,0,2),(2,5,3)]),(4,[(0,1,3)]),(2,[(1,0,2),(0,5,4)]),(0,[(1,0,1),(0,5,4)]),(0,[(0,2,4),(1,0,1)]),(0,[(1,0,1),(3,2,4)]),(11,[(1,0,2)]),(0,[(2,0,1)]),(6,[(2,0,1)]),(2,[(2,0,2),(3,5,4),(3,1,4)]),(2,[(2,0,2),(3,1,4)]),(3,[(2,0,2)]),(11,[(2,0,2)]),(0,[(0,2,4),(2,0,1)]),(0,[(3,2,4),(2,0,1)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,5,2)]),(0,[(3,0,1),(1,5,2),(0,2,4)]),(0,[(3,0,1),(3,5,3)]),(4,[(3,1,3)]),(4,[(3,1,3),(0,0,3)]),(2,[(3,0,2),(3,5,4)]),(0,[(3,0,1),(3,5,3),(3,2,4)]),(0,[(3,0,1),(3,5,4)]),(0,[(3,0,1),(2,0,2)]),(0,[(2,0,2),(3,5,4),(3,0,1)]),(0,[(3,0,1),(0,0,4)]),(0,[(0,0,4),(1,5,2),(3,0,1)]),(2,[(3,1,4),(3,0,2)]),(0,[(3,0,1),(0,0,4),(0,2,4)]),(0,[(0,2,4),(3,0,1)]),(0,[(3,0,1),(3,2,4)]),(11,[(3,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,5,1)]),(0,[(3,1,3),(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,5,4)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,5,1)]),(0,[(2,0,2),(3,5,3)]),(1,[(2,0,3)]),(0,[(2,0,2),(3,5,4)]),(22,[(3,0,3)]),(0,[(2,0,2),(3,5,4),(3,1,3)]),(6,[(2,0,2)]),(0,[(2,0,2),(3,1,3)]),(0,[(2,0,2),(3,1,4)]),(0,[(3,0,2)]),(0,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(3,1,4)]),(0,[(3,2,4),(0,0,3)]),(2,[(3,0,4),(1,5,2)]),(2,[(3,0,4),(3,5,2)]),(0,[(3,0,3),(3,5,4)]),(1,[(0,0,4)]),(2,[(3,0,4)]),(0,[(3,2,4),(3,0,3)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,5,1)]),(0,[(0,0,4),(1,5,1),(0,2,4)]),(0,[(0,0,4),(1,5,2)]),(0,[(0,0,4),(1,5,2),(3,1,3)]),(0,[(0,0,4),(1,5,2),(0,2,4)]),(0,[(0,0,4),(3,5,3)]),(6,[(0,0,3)]),(2,[(3,1,4),(0,2,4)]),(0,[(0,0,4),(1,1,2)]),(0,[(0,0,4),(0,2,4),(1,1,2)]),(2,[(0,2,4)]),(0,[(3,1,3),(0,0,4)]),(0,[(3,1,3),(0,0,4),(0,2,4)]),(2,[(3,2,4)]),(0,[(0,2,4),(0,0,4)]),(0,[(3,0,4)]),(0,[(3,0,4),(1,5,2)]),(6,[(1,1,2)]),(6,[(3,2,3),(1,1,2)]),(6,[(3,2,3)]),(6,[(3,1,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(3,5,3)]),(0,[(1,1,2)]),(0,[(3,1,3),(1,1,2)]),(0,[(3,1,3),(0,2,4),(1,1,2)]),(0,[(3,2,4),(3,1,3),(1,1,2)]),(0,[(1,1,2),(0,5,4),(3,1,3)]),(0,[(1,1,2),(3,1,4)]),(0,[(0,2,4),(1,1,2),(3,1,4)]),(0,[(0,2,4),(1,1,2)]),(0,[(3,2,4),(1,1,2)]),(0,[(1,1,2),(0,5,4)]),(0,[(1,1,2),(3,5,4)]),(0,[(2,1,2),(3,5,3)]),(0,[(2,1,2),(3,5,4)]),(0,[(3,1,2),(1,5,0)]),(0,[(3,1,2),(3,5,0)]),(0,[(3,1,2),(3,5,0),(3,1,3)]),(0,[(3,1,2)]),(0,[(3,1,2),(3,1,3)]),(2,[(3,2,4),(0,2,4)]),(2,[(3,2,4),(0,1,4)]),(0,[(3,1,3)]),(0,[(3,1,4),(1,5,2),(3,1,3)]),(0,[(3,1,3),(3,1,4)]),(0,[(3,1,3),(3,1,4),(0,2,4)]),(0,[(3,1,3),(0,2,4)]),(0,[(0,2,4),(1,5,1),(3,1,3)]),(0,[(3,2,4),(3,1,3)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,5,2)]),(0,[(0,1,4),(3,5,3)]),(0,[(3,1,4)]),(0,[(3,1,4),(1,5,2)]),(0,[(0,2,4),(3,1,4)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,5,0)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4),(1,5,1)]),(0,[(3,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,13,15,16,17,21,29,37,39,44,45,46,47,48,53,56,57,60,61],[0,1,2,3,4,6,8,9,10,11,12,14,18,19,20,22,23,24,25,26,27,28,30,31,32,33,34,35,36,38,40,41,42,43,49,50,51,52,54,55,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x10000,0x20000,0x200000,0x20000000,0x2000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 195 195 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,7,14,17,3,4,11,5,9,16,32,15,1,21,2,13],[12,22,35,10,6,25,0,24,18,20,19,30,36,34,37,38],[27,39,31,40,23,150,28,42,33,47,29,48,60,153,26,41],[152,85,49,82,59,143,56,169,86,123,157,195,196,198,204,207],[208,209,211,212,129,197,69,205,210,237,271,140,277,278,328,115],[187,199,201,203,206,214,215,217,224,225,229,119,252,267,273,276],[279,280,285,286,302,305,319,62,72,146,155,190,202,216,65,75],[231,93,234,235,236,238,250,251,266,272,282,295,296,310,311,312],[313,323,326,327,337,339,340,45,111,375,407,164,112,194,200,213],[218,222,223,226,228,233,253,257,258,259,260,268,269,270,139,275],[281,287,288,292,293,294,298,301,303,309,314,316,318,324,325,329],[330,332,333,336,349,356,401,416,166,189,193,44,68,81,89,132],[173,61,63,219,220,221,241,242,243,244,245,248,249,254,255,261],[262,264,283,151,289,290,291,297,300,304,306,307,308,315,321,331],[334,341,113,133,352,147,362,363,364,369,376,379,380,381,386,393],[402,409,411,446,447,110,184,46,55,57,227,230,232,239,240,246],[247,256,263,265,274,284,299,163,317,320,322]]
def stop_d_5 : List (List Nat) := [[w38,w0,w2,w106,w107,w108],[w38,w0,w2,w107,w109,w108],[w38,w0,w2,w21,w110,w108],[w38,w12,w2,w106,w111,w36],[w12,w40,w2,w106,w111,w36],[w38,w0,w112,w2,w21,w108],[w38,w0,w2,w113,w21,w108],[w38,w0,w114,w2,w21,w108],[w38,w0,w2,w115,w21,w108],[w38,w0,w2,w116,w106,w21],[w38,w0,w44,w2,w106,w111],[w45,w0,w40,w2,w106,w111],[w38,w117,w0,w2,w106,w118],[w38,w0,w119,w2,w106,w120],[w121,w38,w0,w2,w106,w118],[w122,w38,w0,w2,w118,w108],[w123,w38,w0,w2,w106,w118],[w124,w125,w0,w40,w2,w106]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 11 [0xa7b3a3aabbbbaa]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 18 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w38,w0,w2,w106,w126,w36,w108],[w38,w0,w2,w21,w107,w108],[w121,w0,w1,w2,w106,w126,w36],[w0,w1,w2,w106,w107,w36,w108],[w0,w1,w2,w106,w126,w127,w36],[w38,w0,w2,w107,w126,w108],[w38,w0,w2,w109,w126,w36,w108],[w0,w1,w128,w2,w126,w36,w108],[w121,w0,w1,w2,w109,w126,w36],[w0,w1,w2,w129,w126,w36,w108],[w130,w0,w1,w2,w126,w36,w108],[w0,w1,w2,w107,w109,w36,w108],[w131,w0,w1,w2,w126,w36,w108],[w132,w0,w1,w2,w109,w36,w108],[w0,w40,w2,w109,w126,w36,w108],[w133,w0,w1,w2,w109,w126,w36],[w0,w1,w2,w109,w126,w127,w36],[w134,w0,w1,w2,w126,w36,w108],[w135,w0,w40,w2,w106,w21,w108],[w136,w1,w2,w106,w21,w36,w108],[w137,w136,w1,w2,w21,w36,w108],[w38,w0,w2,w21,w138,w36,w108],[w121,w0,w1,w2,w21,w138,w36],[w139,w0,w1,w2,w21,w36,w108],[w0,w40,w2,w21,w138,w36,w108],[w133,w0,w1,w2,w21,w138,w36],[w0,w1,w2,w21,w110,w36,w108],[w0,w1,w2,w21,w138,w127,w36],[w140,w37,w38,w0,w2,w36,w108],[w38,w0,w2,w39,w106,w21,w108],[w137,w38,w0,w2,w39,w21,w108],[w141,w38,w0,w2,w21,w36,w108],[w141,w0,w40,w2,w21,w36,w108],[w38,w0,w2,w62,w106,w21,w108],[w137,w38,w0,w2,w62,w21,w108],[w0,w1,w2,w62,w142,w21,w108],[w38,w0,w2,w106,w143,w36,w108],[w0,w41,w40,w2,w106,w21,w108],[w0,w41,w1,w2,w142,w21,w108],[w38,w12,w2,w21,w144,w36,w108],[w38,w12,w2,w21,w111,w36,w108],[w12,w1,w2,w106,w111,w36],[w38,w12,w117,w2,w106,w21,w36],[w38,w0,w2,w21,w145,w36,w108],[w0,w40,w2,w21,w145,w36,w108],[w38,w0,w2,w146,w30,w21,w108],[w38,w0,w2,w146,w21,w108],[w147,w38,w0,w2,w21,w36,w108],[w148,w38,w0,w2,w21,w36,w108],[w38,w0,w2,w149,w150,w21,w108],[w38,w0,w2,w149,w21,w108],[w0,w1,w2,w151,w21,w36,w108],[w147,w0,w1,w2,w21,w36,w108],[w38,w0,w1,w2,w149,w21,w108],[w0,w1,w152,w2,w21,w36,w108],[w38,w0,w44,w2,w21,w144,w108],[w153,w38,w0,w2,w21,w36,w108],[w154,w38,w0,w119,w2,w21,w108],[w155,w0,w1,w2,w21,w36,w108],[w156,w0,w1,w2,w21,w36,w108],[w153,w0,w40,w2,w21,w36,w108],[w157,w38,w0,w2,w21,w36,w108],[w158,w38,w0,w2,w21,w36,w108],[w38,w0,w2,w116,w159,w21,w108],[w38,w0,w2,w116,w21,w108],[w38,w0,w2,w159,w106,w21,w36],[w0,w1,w2,w160,w21,w36,w108],[w157,w0,w1,w2,w21,w36,w108],[w38,w0,w1,w2,w116,w21,w108],[w0,w1,w2,w116,w106,w21,w36],[w0,w1,w161,w2,w21,w36,w108],[w38,w0,w44,w2,w21,w111,w108],[w38,w0,w2,w106,w111,w36],[w0,w1,w44,w2,w106,w111,w36],[w45,w0,w1,w2,w106,w111,w36],[w38,w162,w0,w2,w21,w36,w108],[w38,w117,w0,w2,w106,w120,w36],[w38,w117,w0,w2,w21,w118,w108],[w38,w117,w0,w44,w2,w106,w21],[w162,w0,w40,w2,w21,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 18) (nx := stop_x_5) (decHints stop_P 202 [0xaabbbb3c3c00fdba,0xa90ec00f330b0b33,0xaa3c3c0b0b0a300f,0xfdbaec10f1e30b0b,0x59310fa80d599010,0xdb2b0a4c0dba4c0b,0xb1ba0f0b68f5b6c9,0xdf5b3b546c186b8,0x4a0f418b6b8b0b24,0x5b5bb0ffb36b13b5,0xb7e50dffbfb5db2b,0xbc1ecb6b6bfb20f7,0x6b6bccbc20f61fcc,0xb1b5b5b20ffbbccc,0x1f5b35f1b1b2abbb,0x1b1eabbbb1bab0f7,0xb13faabeb2bbbb1b,0xeabbbb1bab0f81f8,0xc8b640df30f1b1b1,0xbc0f030fbbbb30fe,0xb20f68fab3d4d4d2,0xecababc0fbdecaba,0x4b6bcb4b0c0fabab,0x40f2ec40feca91f0,0xc0f2b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w117,w0,w1,w2,w106,w118,w36],[w38,w163,w0,w2,w21,w118,w108],[w38,w0,w44,w2,w106,w120,w108],[w137,w38,w0,w44,w2,w120,w108],[w38,w0,w44,w2,w21,w164,w108],[w165,w38,w0,w44,w2,w21,w108],[w38,w0,w119,w2,w21,w120,w108],[w121,w38,w0,w2,w106,w120,w36],[w121,w38,w0,w2,w21,w118,w108],[w122,w38,w0,w2,w120,w36,w108],[w38,w0,w2,w106,w118,w120,w108],[w38,w0,w2,w106,w118,w108],[w137,w38,w0,w2,w118,w108],[w38,w0,w2,w21,w118,w164,w108],[w38,w166,w0,w2,w21,w118,w108],[w167,w38,w0,w2,w21,w118,w108],[w38,w0,w2,w21,w168,w118,w108],[w123,w38,w0,w2,w21,w118,w108],[w38,w0,w2,w21,w169,w108],[w38,w170,w44,w2,w21,w108],[w38,w0,w44,w2,w106,w171,w108],[w137,w38,w0,w44,w2,w171,w108],[w38,w0,w44,w2,w21,w172,w108],[w173,w38,w0,w44,w2,w21,w108],[w38,w0,w44,w2,w21,w174,w108],[w175,w38,w0,w44,w2,w106,w21],[w38,w0,w44,w2,w21,w176,w108],[w121,w38,w0,w44,w2,w106,w21],[w177,w38,w44,w2,w21,w108],[w38,w0,w44,w2,w21,w178,w108],[w38,w0,w44,w2,w21,w179,w108],[w38,w180,w0,w119,w2,w21,w108],[w38,w181,w0,w119,w2,w21,w108],[w182,w38,w0,w119,w2,w21,w108],[w38,w0,w119,w2,w106,w21],[w38,w0,w2,w21,w183,w179,w108],[w38,w0,w2,w21,w183,w108],[w45,w0,w1,w2,w106,w118,w108],[w137,w45,w0,w1,w2,w118,w108],[w45,w0,w1,w2,w21,w169,w108],[w165,w45,w0,w40,w2,w21,w108],[w0,w1,w119,w2,w106,w120,w36],[w122,w121,w0,w1,w2,w120,w36],[w121,w0,w1,w2,w106,w118,w36],[w124,w121,w0,w1,w2,w106,w36],[w122,w184,w0,w1,w2,w36,w108],[w122,w0,w40,w2,w120,w36,w108],[w122,w133,w0,w1,w2,w120,w36],[w122,w0,w1,w2,w118,w36,w108],[w122,w0,w1,w2,w120,w127,w36],[w123,w0,w1,w2,w106,w118,w36],[w175,w0,w1,w2,w106,w171,w36],[w121,w0,w1,w2,w106,w171,w36],[w177,w45,w1,w44,w2,w21,w108],[w45,w185,w40,w2,w21,w108],[w186,w45,w0,w40,w2,w21,w108],[w45,w0,w40,w2,w21,w187,w108],[w124,w125,w0,w40,w2,w21,w108],[w124,w125,w0,w1,w2,w106,w36],[w124,w45,w0,w40,w2,w106,w108],[w124,w137,w45,w0,w40,w2,w108],[w45,w0,w40,w2,w21,w188,w108],[w45,w0,w1,w119,w2,w106,w21],[w125,w45,w0,w40,w2,w106,w21],[w45,w0,w1,w2,w21,w183,w108],[w189,w45,w0,w40,w2,w21,w108],[w177,w45,w40,w2,w21,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 18) (nx := stop_x_5) (decHints stop_P 197 [0x20b2aa2340f8cbc0,0xf0bebab50f227beb,0xb60f2eb2ec60fa50,0x1cec7bd0faecd0f0,0x7b327b40f22a2a7b,0x233aa70f7b7b260f,0xbb70f322a23ec30e,0x1c5b5b7bab1b1bbb,0xbeb0ba0e0ba0e2aa,0x3eb2e21c1c5b5ba0,0xba4d7bab3eb3ebab,0xbeb7b50f331eabaa,0xb21bbbbb1c1c1b2e,0x60fa0050fabba21,0xb4bd0f00fc0b4b0a,0xc221ca4909070f07,0xb1c7b21ca1c2a1c1,0xf280fa07b80f7b27,0x80f33eba3eb23a80,0x20e1c221e1c22bba,0x1c7b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 147 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w38,w0,w2,w21,w126,w36,w108],[w31,w0,w1,w2,w126,w36,w108],[w121,w0,w1,w2,w21,w126,w36,w108],[w0,w1,w2,w190,w126,w36,w108],[w0,w1,w2,w106,w126,w36,w108],[w0,w1,w2,w21,w107,w36,w108],[w0,w1,w2,w21,w126,w127,w36,w108],[w38,w0,w2,w126,w36,w108],[w121,w0,w1,w2,w126,w36,w108],[w0,w1,w2,w107,w126,w36,w108],[w0,w1,w2,w109,w126,w36,w108],[w0,w1,w2,w126,w127,w36,w108],[w38,w191,w0,w2,w36,w108],[w135,w0,w1,w2,w106,w21,w36,w108],[w137,w135,w0,w1,w2,w21,w36,w108],[w38,w192,w0,w2,w21,w36,w108],[w38,w192,w0,w2,w21,w36],[w192,w0,w1,w2,w21,w120,w36],[w193,w192,w0,w1,w2,w21,w36],[w136,w1,w2,w21,w36,w108],[w37,w15,w1,w2,w21,w36,w108],[w15,w1,w2,w194,w21,w36,w108],[w15,w1,w2,w7,w106,w21,w36,w108],[w137,w15,w1,w2,w7,w21,w36,w108],[w15,w1,w2,w21,w195,w36,w108],[w15,w1,w2,w21,w195,w36],[w15,w1,w2,w21,w196,w36,w108],[w15,w197,w1,w2,w21,w36,w108],[w46,w15,w1,w2,w106,w21,w36,w108],[w137,w46,w15,w1,w2,w21,w36,w108],[w38,w15,w0,w2,w106,w21,w36,w108],[w137,w38,w15,w0,w2,w21,w36,w108],[w198,w0,w1,w2,w21,w36,w108],[w0,w199,w1,w2,w21,w36,w108],[w121,w15,w0,w1,w2,w106,w21,w36],[w0,w1,w2,w21,w200,w36,w108],[w15,w0,w1,w21,w201,w36,w108],[w0,w1,w2,w21,w138,w36,w108],[w15,w0,w1,w2,w106,w21,w127,w36],[w37,w38,w0,w2,w21,w36,w108],[w38,w0,w2,w39,w21,w108],[w38,w0,w2,w194,w21,w36,w108],[w38,w0,w2,w7,w106,w21,w36,w108],[w137,w38,w0,w2,w7,w21,w36,w108],[w37,w31,w0,w1,w2,w36,w108],[w0,w1,w2,w21,w202,w36,w108],[w37,w0,w1,w2,w190,w36,w108],[w0,w1,w2,w39,w106,w21,w36,w108],[w137,w0,w1,w2,w39,w21,w36,w108],[w203,w0,w1,w2,w21,w36,w108],[w204,w0,w1,w2,w21,w36,w108],[w141,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w205,w36],[w38,w0,w2,w62,w21,w108],[w0,w1,w2,w62,w106,w21,w36,w108],[w137,w0,w1,w2,w62,w21,w36,w108],[w8,w12,w1,w2,w106,w21,w36,w108],[w137,w8,w12,w1,w2,w21,w36,w108],[w8,w38,w0,w2,w106,w21,w36,w108],[w137,w8,w38,w0,w2,w21,w36,w108],[w8,w121,w0,w1,w2,w106,w21,w36],[w8,w0,w1,w21,w201,w36,w108],[w8,w0,w1,w2,w106,w21,w127,w36],[w38,w0,w2,w21,w143,w36,w108],[w0,w1,w2,w106,w143,w36,w108],[w0,w1,w2,w21,w206,w36,w108],[w0,w41,w1,w2,w190,w21,w108],[w0,w41,w1,w2,w106,w21,w36,w108],[w137,w0,w41,w1,w2,w21,w36,w108],[w0,w41,w1,w2,w21,w127,w108],[w207,w0,w1,w2,w21,w36,w108],[w38,w0,w208,w2,w21,w36,w108],[w12,w1,w2,w150,w21,w36,w108],[w12,w1,w2,w21,w209,w36,w108],[w12,w1,w2,w21,w144,w36,w108],[w154,w38,w12,w2,w21,w36,w108],[w12,w63,w1,w2,w106,w21,w36,w108],[w137,w12,w63,w1,w2,w21,w36,w108],[w12,w1,w2,w159,w21,w36,w108],[w12,w1,w2,w21,w111,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 147) (nx := stop_x_6) (decHints stop_P 1989 [0xdb0b0b9b3c9b2e3c,0xb30b5bdb2dbadba,0xf1e31e0b5b0b20b3,0x10f3ececcbfcbf00,0xab8b8bab31b1b31b,0x8001e0b550d1e95,0xb44897d6b6b0d1e3,0xd04b380e0830b80,0xb16ba0f0d1040d00,0x33c0b3c0b4495953,0xb6b0d0e030338383,0x596c9504b1b1b7d6,0xd0b6c0b6b6b956b,0x6b00f230df230df0,0xf6b440d86c8230df,0x20f006c330d06ba0,0x45a06b61f03b3b00,0xf33c333cbb3cbb45,0xb5051b3348480310,0x3b10e020f0300531,0x16b61f00d00d13b,0x330bdbaadb3b11eb,0xb1e3c0e0b1e3c0b,0xadb1e3adbadb0b33,0xb30b0b30b30badb,0x1e335f330b30b30b,0x951e3eccbfcbf71f,0x13f000d86b1e0b59,0xf886b830b99881e3,0xb3c0ba095956b81,0x3383835f33c333c,0xc0f6b6b30f0e00e3,0x6b596c95091f0300,0x40f0b6c0b6b6b95,0xc8d0f6b71f60f50f,0xf06b81f6b4b00d86,0x6b0e091f006c3330,0xb6b6b95956b70f0,0xf0e3838333c0b3c,0x2e36b6b70f080f03,0xbdbaadb5b225b36b,0x25b1e7b0e5b0b330,0x5b25b25b25b225b2,0x1e20b330b25b25b2,0xb30b1e20b2adbadb,0x93b10446c341e230,0xb530df04616145f5,0xc3cab0b0b9b3c9ba,0xb8b0bdb8b8bdbab3,0x1b1b35babec5b0b8,0xe0babdbadb0b0b3,0xe3abdbfdbfab30b3,0xbdbaadbab3c3cab1,0xadb0e0b1e3c0b330,0xabbdab0b330bdbab,0xdbadb0b330b1e3bd,0xb30b0b30b30b1e3a,0x4b14b14b4b2e30b0,0xb0e832e0b95954b9,0x514b4b11e3884b84,0x383380b0c3c0b599,0x34b34b334b0c2e4b,0xe89e91e51e0b4b4b,0x1e39e81e0b36e0b1,0xc991e3b1f6b6ba1f,0x776c0ca0c77550c4,0xc0ca99aa4c0c1e9,0xc6baa4c4c3e9776c,0xebf77aa0c0c99554,0xbf6c758ca1f6ba6b,0x977b1f70c8a30dfe,0xe4c966960e90e60e,0x555e94cfb6bfbaa1,0xba77aa0c6b6b6caa,0x666e90e71e92b6b2,0xc4cfb4c0cfb7e969,0xfb2bafb4cfb4cfb4,0xbaa6b6b0c6cbe9aa,0xe977a2b2baa0c2b2,0xe99c9c4c9c4c0c3,0x999c6c559c9c779c,0x59c0c999c4c1e977,0x6bebf4c6b9c9c775,0x9c758cebf79c6b9c,0x8b5b00f5b0b23f5b,0xbab7b0b68fdb2bab,0x7794ab8b2ec2bdb0,0x5445bb0b0bbb445c,0x3b131b1b34787448,0x395c0e9880b0b13b,0x9450c5c8830b90c9,0x7c0e9880b0b47c54,0x45bb0b0bbb98c939,0x131b1b3480e58454,0x8c7c8c8830b13b3b,0xca6c96a0f1c1f86b,0xcbb3cbb334545aa3,0x31b5351b47471e33,0x3b101b1b07d0d335,0x5c34433433ca313b,0xa0d0ea3ca30e60e3,0xd1e3a7d33778fa7,0x456b6c6b8c6b8c7d,0xf6b6b8c6b46b546c,0xbb6cbb0d6c6b6b33,0x6c98f6b23f88f55f,0x6b53bc1f6b47470d,0xc0e6b6c0d56b3b5,0xe3b6b16c1b1ba8f,0x661f165f6b65f10c,0x2c9b9b2c36b2b1eb,0xfbfb5bdba25b0b32,0xab8b8bab2b1b1b2b,0xafbfb2bafbfb2c2c,0xbfb2b75fec0e2b0e,0xbfbbb2b2b3aa32bf,0xb332bfb335e2cbbf,0xb2bfb2bfb2b33fb2,0x32b1b32b1b3fb2bf,0xdfd1f5e2ba3a3a3a,0xc9babe1f640df640,0x8b2ba2cabfbfb9b2,0xdb8ba8bfbfb0b8b3,0x2b5babec5baba2ba,0x2bbdabfbfb2b1b1b,0xf5b85ffb5b1dfb2b,0xf7bfbfbab8bab2d1,0xe794b04408902e1,0x95cbca5c005c4c5c,0xb2b74742b02b0ea9,0x9c42b2b5cbb2cbb2,0xb3b11e071b71b5c4,0x4b01b1b2b0440313,0x5ca2b2b5c2c772ba,0x2b4d1f43f75cbc00,0x73be1f61613b146c,0xc9c3bbbbcabbb3b7,0xa71b1b71140043bb,0x74114b12b2b12b2b,0x1b4554bb2c5cbb47,0x13b3b101b1b01b77,0x47cb744cb3e2ba2b,0x773b4554bb6ccbbb,0x13b3b1cb1b1b6c3b,0x6c85ffbf5c6ccb6c,0xcb6c5ccb6c5c6ccb,0x5e93e11e07e96c0e,0xaababa3d1e14b2e0,0x1e11e91e14b2e0a,0xdb2b2bdb1e11e04b,0xdbbdbdbbb9ca3aa3,0x32c8d2c8d2c8d2c8,0x2bdb2bdb1e3db2b3,0xc1b32bdb2bdb2bdb,0xcaa3a3a3a32b1b39,0xdf95f9ca9ca9ca9,0x495f59f1f350df35,0xf0cf3616113b499c,0x1f9576ccb59a1ff1,0x8bab95f25bdba5bb,0x1f1f2dbabadbdb2b,0x78fa336c986b193b,0xfaa66aa447744aa4,0xb11add6d31ea7778,0xb0b9b2c9b2c32be,0x20e0bfb2fb5bfbfb,0x1b3ec53f1e0b5b0b,0xb7cb7ab8b8bab31b,0x3fb50df5c0cbcb7c,0xcbcb6c4488cb6c5,0x6ccb03b3b005c0e,0xe35cbb2cbb74742b,0x5c0071b71b484800,0xb75c2b713b3b10e0,0xb0b3003707072b2,0x3f7cc5ccbcb1e388,0xcb1cf3b10446c346,0xf04a5f36161cb5c3,0xe3b72b2b77cc060d,0x33880b0b33b3b370,0x3b773b33cccb5ccb,0x483b3b8bbbcabbb,0x13312b71b1b71140,0xb9b2c9bab114b13,0x8b0b0efb8bfb8b0b,0xb1b35babec5b0b8b,0x5c41e5bdab3e0b31,0xcb5ca7795c55aa4c,0x2b2b5c2c1e2b55cb,0x5cbcb555c2b775ca,0x6bcb666bcb0e66b5,0x6bcb6b73f360dfcb,0x6bcbcb6b77cb6bcb,0xaa2b1d2c2c6bcb55,0xedb73f1d2b2bfbfb,0xb76c2ba2b7b5b5b1,0x4cbc3b1e52b5cb52,0x77bca7cbccb955aa,0xcc7c661ebc55bc8c,0xcc7c83f560dfccbc,0x3fcb5c7ccc55ccbc,0x75c77bcbccccb5c9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w12,w210,w1,w2,w21,w36,w108],[w38,w12,w117,w2,w21,w36,w108],[w12,w117,w1,w2,w106,w21,w36],[w38,w12,w0,w2,w106,w21,w36,w108],[w137,w38,w12,w0,w2,w21,w36,w108],[w0,w1,w2,w21,w211,w36,w108],[w0,w1,w2,w21,w145,w36,w108],[w38,w0,w2,w30,w21,w36,w108],[w0,w1,w2,w146,w30,w21,w36,w108],[w0,w1,w2,w146,w21,w36,w108],[w212,w0,w1,w2,w21,w36,w108],[w38,w34,w0,w44,w2,w21,w108],[w0,w1,w2,w213,w21,w36,w108],[w38,w0,w2,w21,w214,w108],[w38,w0,w2,w21,w195,w36,w108],[w38,w0,w2,w21,w195,w36],[w0,w1,w2,w195,w120,w36,w108],[w0,w1,w2,w195,w120,w36],[w31,w0,w1,w2,w195,w36],[w0,w1,w215,w2,w21,w36,w108],[w0,w1,w2,w190,w195,w36],[w193,w0,w1,w2,w195,w36,w108],[w193,w0,w1,w2,w195,w36],[w0,w1,w2,w21,w216,w36,w108],[w217,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w195,w216,w36],[w217,w0,w1,w2,w21,w195,w36],[w38,w0,w2,w150,w21,w36,w108],[w0,w1,w2,w149,w150,w21,w36,w108],[w0,w1,w2,w149,w21,w36,w108],[w218,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w219,w36,w108],[w38,w0,w2,w21,w144,w36,w108],[w0,w1,w44,w2,w21,w144,w36,w108],[w45,w0,w1,w2,w21,w144,w36,w108],[w154,w38,w0,w44,w2,w21,w108],[w154,w121,w38,w0,w2,w21,w36,w108],[w0,w1,w2,w220,w21,w36,w108],[w0,w1,w2,w221,w21,w36,w108],[w153,w0,w1,w2,w21,w36,w108],[w154,w0,w1,w119,w2,w21,w36,w108],[w222,w0,w1,w2,w21,w36],[w0,w223,w1,w2,w120,w36,w108],[w0,w1,w2,w49,w106,w21,w36,w108],[w137,w0,w1,w2,w49,w21,w36,w108],[w224,w0,w1,w2,w106,w21,w36,w108],[w137,w224,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w225,w36],[w121,w63,w0,w1,w2,w106,w21,w36],[w0,w1,w42,w21,w120,w36,w108],[w0,w1,w2,w42,w106,w21,w36,w108],[w137,w0,w1,w2,w42,w21,w36,w108],[w43,w0,w1,w21,w120,w36,w108],[w43,w0,w1,w2,w106,w21,w36,w108],[w137,w43,w0,w1,w2,w21,w36,w108],[w226,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w227,w21,w36,w108],[w228,w0,w1,w2,w21,w36,w108],[w229,w0,w1,w2,w21,w36,w108],[w230,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w231,w36,w108],[w38,w0,w2,w159,w21,w36,w108],[w0,w1,w2,w116,w159,w21,w36,w108],[w0,w1,w2,w116,w21,w36,w108],[w232,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w159,w106,w21,w36],[w38,w0,w2,w21,w111,w36,w108],[w0,w1,w44,w2,w21,w111,w36,w108],[w45,w0,w1,w2,w21,w111,w36,w108],[w0,w1,w2,w106,w111,w36],[w0,w1,w2,w233,w21,w36,w108],[w210,w0,w1,w2,w106,w21,w36],[w38,w117,w0,w2,w21,w120,w36,w108],[w38,w117,w0,w44,w2,w21,w108],[w38,w117,w0,w2,w106,w21,w36],[w162,w0,w1,w2,w21,w36,w108],[w117,w0,w1,w2,w106,w120,w36],[w117,w0,w1,w2,w21,w118,w36,w108],[w0,w234,w1,w2,w21,w36,w108],[w0,w1,w2,w235,w21,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 147) (nx := stop_x_6) (decHints stop_P 2203 [0xcabc2c2b2b552b2b,0xc8c2b2b7755bc7cb,0xd2bdbdb2c2c2bcbb,0x1d83faa8b8bdbdb1,0xdfe0f2bafbfb2b2b,0xc1ecb6b6bcbcb660,0xcb7cb7cb7cb8ccb8,0xf5c8c8c0ecb93f5c,0xc6b6b5c8ce0f760d,0xb53f5b0ba3f5b8c5,0x7b0be0f1dfbab8b5,0x32c2b2ecfb1d0bab,0xbb2cbb3374740e2b,0xb71b31b45451e35c,0x3b101b1b0cc5c371,0x45ccb6ccb6ccb13b,0xbb0ecb6c74cb4cb7,0x4545a3f2cfcbbb6c,0xb16c1b1bcb73b73b,0x5b5b9b1c9b1c13b3,0xa1e5b2a0bdb30edb,0x1bb8f23cf5b225b2,0xcfab8b8bab21b1b2,0x1cbb2a75757c21b3,0xb41bb8f21c221cbb,0x3b3b127c4004a241,0x422bb7c1cbb57751,0xe27c13b3b127c400,0xa2a2c5b5b9b1c9b1,0x2eb0e20b2a20b2a2,0xcbb2975752e22b7b,0x441b41b221cbb7,0xb2b13b3b121b1b24,0x2b22c2c21ea2bfbf,0x2b1e2cbbfbfbbb2b,0xb22bfb22bfb2bfba,0xaa2fb2bfb2b22fb2,0x1ea2b0b2b2b0b2b2,0x1e2b7b27b22b22b2,0xfbfb9b2c9bab2c2c,0x2b28b2baab2c2cab,0xb2b2bfb2b5bab8b2,0xbaab0ba0baafb7ba,0xbdb8b7b8babaaab2,0xb1b2bab7b7bab2b2,0xbfbfb2e2bfbfb2b1,0xab2c2cab3e2c1ea2,0xb2bfb2bfba2b0efb,0xb2b2bfb2bfb2bfb2,0xab3eafb2bfb2bfb7,0xbecab1e2ba2babaa,0x46464997e2bab7,0x664baa4c04b2e64b,0xa1e04b664b06884b,0x994b7e94b664b2e0,0xbfc4c4b5e93e00e6,0x4baafcaafc4c2e04,0xa4b1e01e90604b99,0xe64c5e61e0a0a4b,0x5e93e67e9a6e60e0,0x4b1e91e4b3ea1e4b,0xcbbb4b994b45451e,0x73b3b7aa4b4c4cbb,0x3b14bcb1b1ba4554,0xba4b94b4b913b3b9,0xb7e61e2ba2e2b4b4,0xe4b0e62c661ea1e2,0xb1e4b0e6a663e2b1,0x2c1e4b0e01e61e2,0x464642ba1e061e0a,0xb664b2b2b4b2e64b,0x1b1b4b664b34b4,0xa2e02c3e04b664b,0x2b4b1e2ba2e2b66e,0xbafcafc1e2b0e62b,0xbaa4b3e2b4bfc2c4,0xb992b4b2b4b1e2b4,0xbcbb19973b73bbc3,0x3b03b191e1aa4cbb,0x3b771bc1b1ba4b10,0xbcabbb3b773b73b9,0x113b003b8bcab8bb,0x12b2ba7711b1b2b7,0x9112b14b1bc12b2b,0xc797676bc611910e,0x4b9aa4cfbbcfb4b4,0x1a4b06064b1e1911,0xabfb6776bc2b2ba9,0x2b60069bcab9fbbc,0xb2c112b12b2ba0e1,0x4b4b1bc14ba2b2b4,0xbd8f9bc8f112b12b,0x5b321d2adba0edb9,0x5b0eaecdbdb0ea0b,0xa1bf8fae8f5b2bfb,0x43fab8b8baba1b1b,0x7575aa5c5c1be8fa,0x9faa5cfbb4cfbbaa,0x4aa51b51bf8fa0,0x775c413b3b15c5c4,0xc9cbb5c19fbb445c,0xca13b3b1a5c47749,0xb9c59c9ca9caa0e5,0xbbab20df1b9c1b51,0xc5c9c9cb20dfbb9c,0x59c01b01b9c1b0e9,0xd9bab13b3b151b1b,0x73f1d7babdbdb9b4,0xabdb8b2ab2ab8b5b,0xfab0b570df0babdb,0xfb8b2b8bab7babb3,0xdbdbab1b1babab7b,0xb16186b1b3f2abab,0xf670df26116b315c,0xbaa0b2202f9b9bb0,0xebb0f2b2b0baa0b0,0xb20ea2c5bdbb3feb,0xdbc3fdb227ba22b2,0x2f22ecdb2bab8bab,0xbb5cbb99747499a1,0xba477451b51baa4c,0x4749913b3b15c1b1,0x6baa4cbb5cbb4b97,0xa47744b953b53b4b,0x6b4b13b3b15c1b1b,0x3b5bbb5f5cbb4774,0x5c1b1b29f477453b,0x5ab5c3f39f13b3b1,0x2fe112fa1ebcc35c,0xe81e91e61e81e0b0,0x7e832e0b0e60b661,0x4c0661e490e032e6,0xb496c592600a44aa,0x86c4261613b146c2,0x816186c5913b404,0x3e11e01e2ba2e2b4,0x14b2e0a3da3d1e2b,0x2b1e14b2e03e2b1e,0x6b2e11e04b01e11e,0x7c79777c2e91a96b,0xc99474474949aa4c,0x48c98c9c727ca7c8,0x447c2616113b499c,0x8c8830e0b77995c8,0xc713b40486c4337c,0x947c4081618c88c9,0xbb5c4cbb445c77,0x3b3b1a1b1b5c4774,0xbc3b9900aa901e91,0xcbbbcbb19973b73b,0xc1b1ba40041e1aa4,0x51b1b54b173b3b7b,0x40047447bb9c7cbb,0x9c9913b3b151b1b5,0xc9cbb4421b1b249c,0x1b1b547747007bb5,0x1b54e20e913b3b15,0x3b3b7bbcb9cbb51b,0x3b3b151b1b540047,0x4cb9ccccb9c9c991,0xcbb21c221b42421b,0xb89c8cb7b22cbbb9,0x151b1b52273b73bc,0xbc5f9b6cf2213b3b,0x38b1d8badba0edb9,0xbabaadbdb0ea0b8b,0xe5fad5f5becec5ba,0xfb8b8b2ba1b1ba1b,0xbd5fa43f740dff5f,0xfbbaa7575aabcbc1,0xe5fa7cfaa59fbb49,0xbcbc4004aa51b51b,0x3bc40df69f13b3b1,0xc8cfbb3b3bbc77bc,0xb7abc40049c9cbbb,0xbbc8caa0ebca73b3,0x3b3b8c3b8c6b33f6,0xb8c680df8c0e198c,0x14b8c11f5f680df4,0x4b18c69f4b0e0bc1,0x9bec9bbdec7b8c4b,0x28bdbdb83f1ddbdb,0xec0b7bec7b7b5b8b,0xe7bdbdb7bd3fbd0b,0x1b1b7bab7b22fab0,0xfb8b7b8b2b2bec7b,0xbc906f4b00860d3f,0x6f880df4b004b065,0xb33f6bcb6bcb6b91,0x6b1e03e193fcb6bc,0xf3d980df3dcb6bcb,0xdf3d4b2e01e1980d,0x1e122f4dabab980,0x1116fabab06f4b2e,0x9c5a9c1e04b01e10,0xa4d9c9c1b9c1b51b,0x9cbc9c9c4dbb9cbb,0xb19c51b1b540040e,0xbe70dfab11b1b9c1,0x4b118cab8cab3b3,0xe12b8c33f1100ab,0x4b8cabab4b8c6b6b,0xdbecdb2ecab4b4b1,0xbebe3ff0f2bdb26f,0xb8b9b36f9bb0f8ba,0xb0baa0bebebadc8,0x2b2b2b0fd3f20baa,0x2febeb2bebeb2baa,0x1e8b4d7b4dab01f3,0xbfbab2bab2babf5f,0xe0f68f1eab22f7ba,0x32f7bf0ffbababfb,0x3b773babab8b8bab,0x40045445bbbc0cbb,0xcf73b3b70c1b1bbc,0x8c4b8c664b4b26f9,0xb4b0e04b60e04b4b,0xf0e0c0e698c0c8c4,0xc0e6f0fe80dfe80d,0xc2bc5bc5200c46f0,0xe973b73b46fe3f8,0x44554bb0cbcbb4b,0xe3b97bc1b1b0c40,0xc4b4b9aa4b0c74b,0xbb9973b73b994b4b,0x451b51baa4cbbbc,0xc73b3b7bc1b1ba40,0xbc8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w117,w0,w1,w44,w2,w106,w21,w36],[w45,w117,w0,w1,w2,w106,w21,w36],[w193,w117,w0,w1,w2,w106,w36],[w0,w1,w2,w236,w36,w108],[w38,w0,w2,w21,w237,w36,w108],[w38,w163,w0,w2,w21,w120,w36,w108],[w38,w0,w44,w2,w21,w120,w108],[w121,w38,w0,w2,w21,w120,w36,w108],[w38,w0,w2,w106,w120,w36,w108],[w137,w38,w0,w2,w120,w36,w108],[w38,w0,w2,w21,w118,w120,w108],[w38,w0,w2,w21,w118,w108],[w38,w0,w2,w21,w164,w120,w36,w108],[w38,w0,w2,w21,w164,w36,w108],[w165,w38,w0,w2,w21,w36,w108],[w38,w0,w2,w21,w238,w36,w108],[w38,w0,w2,w21,w238,w36],[w38,w239,w2,w21,w36,w108],[w38,w170,w2,w21,w36,w108],[w38,w0,w2,w240,w21,w108],[w31,w38,w0,w44,w2,w21,w108],[w38,w0,w44,w2,w21,w171,w108],[w241,w38,w0,w44,w2,w21,w108],[w175,w38,w0,w44,w2,w21,w108],[w121,w38,w0,w44,w2,w21,w108],[w38,w0,w44,w2,w106,w21,w108],[w137,w38,w0,w44,w2,w21,w108],[w38,w0,w2,w21,w242,w36,w108],[w121,w38,w180,w0,w2,w21,w36,w108],[w38,w0,w2,w21,w176,w36,w108],[w121,w38,w0,w119,w2,w21,w108],[w38,w0,w119,w2,w21,w108],[w121,w38,w0,w2,w106,w21,w36],[w38,w2,w21,w243,w36,w108],[w177,w38,w2,w21,w36,w108],[w38,w0,w2,w21,w179,w36,w108],[w244,w0,w1,w2,w120,w36,w108],[w244,w0,w1,w2,w36,w108],[w184,w163,w0,w1,w2,w21,w36,w108],[w163,w0,w40,w2,w21,w120,w36,w108],[w163,w0,w1,w2,w21,w118,w36,w108],[w0,w1,w2,w238,w120,w36,w108],[w0,w1,w2,w238,w120,w36],[w0,w1,w44,w2,w106,w120,w36,w108],[w137,w0,w1,w44,w2,w120,w36,w108],[w0,w1,w44,w2,w21,w164,w36,w108],[w165,w0,w1,w44,w2,w21,w36,w108],[w45,w0,w1,w2,w106,w120,w36,w108],[w137,w45,w0,w1,w2,w120,w36,w108],[w45,w0,w1,w2,w21,w118,w120,w108],[w45,w0,w1,w2,w21,w118,w108],[w45,w0,w1,w2,w21,w164,w36,w108],[w165,w45,w0,w1,w2,w21,w36,w108],[w0,w1,w119,w2,w21,w120,w36,w108],[w121,w0,w1,w2,w106,w120,w36],[w121,w0,w1,w2,w21,w118,w36,w108],[w124,w121,w0,w1,w2,w21,w36,w108],[w1,w2,w243,w120,w36,w108],[w122,w0,w1,w2,w120,w36,w108],[w0,w1,w2,w106,w118,w120,w36,w108],[w0,w1,w2,w106,w118,w36,w108],[w124,w0,w1,w2,w106,w36,w108],[w0,w1,w2,w106,w120,w127,w36],[w137,w0,w1,w2,w118,w36,w108],[w0,w1,w2,w21,w118,w164,w36,w108],[w166,w0,w1,w2,w21,w118,w36,w108],[w167,w0,w1,w2,w21,w118,w36,w108],[w0,w1,w2,w21,w168,w118,w36,w108],[w123,w0,w1,w2,w21,w118,w36,w108],[w184,w0,w1,w2,w21,w164,w36,w108],[w0,w40,w2,w21,w164,w120,w36,w108],[w245,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w169,w36,w108],[w0,w1,w2,w21,w246,w36],[w193,w0,w1,w2,w238,w36,w108],[w247,w0,w1,w2,w21,w36,w108],[w248,w0,w1,w2,w21,w238,w36],[w31,w0,w1,w2,w238,w36],[w0,w1,w2,w190,w238,w36],[w193,w0,w1,w2,w238,w36]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 147) (nx := stop_x_6) (decHints stop_P 2140 [0x8c160c32f06f918c,0x190df16f90c66bcb,0xb0c7b0c7b04b04b0,0xe04b4b8c4b8c2e6e,0xb0e62b8c0cab4b60,0x1e91e01e81e0baba,0x2e0b1e01e84b994b,0x5e81e04b0b0b4b3,0x9b2c9b2c4b334b5e,0x28b5bfbfb2bafbfb,0xbaa0ba0baa7b2b8b,0xb1b1b2bababfbfb2,0xbaafb23db8b8bab2,0x3c0b1c5b1c9c42fd,0xe22ba2b0ea9b3c9b,0x11f0b0b0e20b20b2,0x2ec62febeb52f21f,0xff3f56f28bab8b5b,0xc5b5b1c1c8bab379,0xb27bf0f22a2a7b1,0xcf2f3f7b211f5b5b,0xb7b2282f272f7b2a,0xb7b7b0baa22ec8b8,0xc89f228b38b8b0b0,0x7bec7b21f22fcfce,0xb8b7b8bec7b7b66f,0xfaa1cec1cac5b1c8,0x30e20b2323aeca42,0x7b76f1b22ec72f0e,0x33c1c31caaacec7b,0x1cecbb1cac21c1c2,0xa23aa31c7b7bacbb,0xe3faa9fa99fa2eca,0xac1b3233ec32a7ba,0x32ec279f37b321b2,0xbb9f66f7b27b82f2,0x76f8bec0b286f7b7,0x3d9b4d9babab7bab,0xabfbdbfbdb7babab,0x7bab52f5b8b28b7b,0xbabab7b0b8b38bab,0xbdb4d9b9b3eab1b1,0xbab7bab7babdbfbf,0xabab96fabab0e1ba,0xc7b7babab62fab3d,0xbab0b0b9b3c9bab3,0xaabfbdbfbdbab7b7,0xe0b8b28b5b33aba,0xab33ab8b7b8b30b3,0xb0b31b1b3ab7b7b,0x3c7b0b330b1ea1e3,0x1e0bab3c3cab7b1e,0x1e3abaaab1ea0b33,0xb30b30b330b330b,0xab7becab30b0b30b,0x5b1ea2bfbfb2b7e3,0x2bfb2b1e2c1e5b22,0xbfb2b1e25b225bfb,0xea1e2a25b225bfb2,0xb2e25b25b25b25b1,0x25ba1c1cadb1c1cd,0xadb1ddb1e7b1e5b2,0xdb7bdb2e25b2a25b,0xa1e2a6f25b225b7b,0x5b25b25b25b7ba7b,0x231c1c31caa1c2e2,0xb5b225bbb5b5bbb2,0xb2a25b1e23aa31e7,0x21b221b2a7ba7b25,0x5b7b37b35b30e25b,0x7b25b225b1e25b22,0xfa22a2b221c9b9b2,0x2eb0e20b2ac0b2a6,0xe2aa0b0b1c5b5b7b,0xc0b1c0b1c7b220b2,0xba2b0ea9b3c9b0e3,0xb0b0b0e20b20b222,0x14f04f0b0b21b0b1,0xc9b9b2b6febebc9f,0x1b20b1b0b2a22b21,0xb1c5b5b7b2eb0e2,0xb220b2e2aa0b1c2,0x2b2ba3c9b9b3c7b2,0xcf21b0b0b1b0beba,0xbdc0bdc0b0b2b6fb,0xeb0e0b0ea0b3c3c0,0x9b9b3c01fd9f1e0b,0xebeb0beba2b2ba3c,0x8b0b0b262fc6f20b,0xb0e0b0ea0b0bdc8b,0xc8b8b01f92f0b0be,0xb1c1c29b1c9b2dcd,0x2f2d6f2b0fa22b27,0x204f20be9f0e27b3,0x211f20ba2f2d9f7b,0xd22eb27b0e292f7b,0x7b2b2bb0f7b9b9b5,0x62f7b0b0bb6f7b0b,0xdcdc8b8b22ebeb0b,0x7b21f7b14f225d7b,0xb9b3c9b3ceb2eb2,0xb0bfbdbfbdbaa0b,0x3abab1e0b5b8b28b,0xbfbab8b8bab31b1b,0xc7bab38bf9f9cabd,0xc7bfcfc9bec9bbde,0xb5b7becfbdbfbdbe,0xe7babab7bc6f8b28,0xc7b1b1b7bab7bab0,0xbdcab0b8b7b8b33e,0xb1b33f9fabaab4da,0x8b0e37babbdabebe,0xbeb3eb30b0baba8b,0xbbbab4ddcaa2dbda,0xddc7b33cdc3bbdca,0xab0afabebebabdc2,0xaba12fa7b3aa3aab,0x3ebab1b3aabebaeb,0xbeb33ab1afab7b1b,0xab33eb337b356f3a,0xabab01febebe6fab,0xb3ab38b8b68fab4d,0x7be6f3eab7bab0ba,0xbababaaba8b8b4d,0xab92f7bf3fab0bab,0xe25b1eaabab8b8b,0xe5b2bfbfb2b5b2c,0x25b2a25bab1e2cab,0xaab1e2a22bfbfb2b,0xb225b25b25baab0e,0xb1e22b225b25b225,0xdb3e2fb2b2bfb2b2,0x5b1ddb1ddb1cdb1c,0xcabdb7bdb1e25b22,0xb7bab1e5b225b1e1,0x1e2d6f25b225bab7,0x5b25b25bab7b7bab,0x9b1c9b0e1c2e25b2,0x1e5bfbdbfbdb5b5b,0x28b28babab1e2a2f,0xb21b1b21b34f224f,0x9663e499ab8b8ba,0x2034430b0b005b90,0x5b0b0b5b1e906060,0xb0b5b1e632231e4,0xb1e81e692291e85b,0x65e81e630b5b20b5,0xb05b7c59bb75b51e,0x20dbfcfcfb5b0b05,0xb942f5907c271b25,0x64b30b0b04b664b4,0x300441e808444b6,0xb1e81e0b4b664b2e,0x4b1e81e91e04b994,0xe833e0b2e04b0b0b,0x34b34b1e01e80801,0x1f84b6211f91e030,0x7b1613b6152feb22,0xf90df964b044362f,0x54f0a0df0480644f,0x3223c31b30040eb,0x9b9baa1b0bb01b30,0x454f44f21bac1b33,0x61b1b11a0df61123,0x23b0256f2aff6f1b,0x64bccf0c4beb107f,0x7f4b3b003b80e086,0xf0eccf669696c6c0,0x2f17fdcf1e6868f3,0xb117f79f21eb420b,0xb95bb2f2013b13b3,0x5b4c7c5b95b95b95,0xc2e6aa5b2a5b4c4c,0xe92e692290e43e94,0xa7c22aa1e6969223,0xc2e01e4991e6a2e6,0x6acf3afecf060c06,0xe06064fdcf644fcf,0x4b664f72fa627f1,0x1c1c7b46f22a2a0e,0x44321c7b82f21c22,0xb1e01e217f7b44f2,0x2001c2237f3b3b7,0xc22a27c3b03b0202,0xb2f7b321c7b220c0,0xc1c0c4b66a6a2200,0xb4b7b6636224b7b1,0x4b0660027f64b4b7,0xf20e0300a662204b,0x6f7b89f7b7b89f89,0x6f3b3b0054f7b446,0x6c2161b3b610027,0x9fa572099f5a7c72,0xf3b17b6c3b32b9fa,0x16bb3b617b137f86,0x8bfc0b5b005b5b6c,0xbb6cabbb5775abfc,0xb0e13b003b3b223b,0xcb757511abab11b1,0x4dabab4dbbabbbcb,0xf6fab61b61b96fab,0xb1b0e1010e01b01b,0xe11e01e81e0b0e11,0xe0b1e11e01e81e91,0xe01e11e81e11e032,0xb1e061e0307b1e11,0xb664b334b664b4b2,0xb001b1b4b664b444,0xb3cabbb57754b664,0xe13b003b83b3b8b,0xb131331a0e11b1b3,0x680b0ccb0b1e1314,0xc9cb330c19600686,0xc90c11914b4b990,0xe60c4b4b14b9aa4b,0xe0b36e60e00e60b5,0x4b1e81e91e4b1e81,0xea1e4b5e832e0b1e,0x665e31e4b1e61e31,0x63663e31e4b0e63c,0x1e4b0e01e61e34e,0x7cfc66e032e03c3e,0x34b0c7c4b1e3fc0c,0x3663e34bfc3c4b5e,0x34b34b1e34b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w247,w0,w1,w2,w21,w238,w36],[w170,w1,w44,w2,w21,w36,w108],[w45,w170,w1,w2,w21,w36,w108],[w45,w0,w1,w2,w240,w21,w108],[w175,w0,w1,w2,w21,w171,w36,w108],[w0,w1,w44,w2,w106,w171,w36,w108],[w137,w0,w1,w44,w2,w171,w36,w108],[w0,w1,w44,w2,w21,w172,w36,w108],[w173,w0,w1,w44,w2,w21,w36,w108],[w121,w0,w1,w2,w21,w171,w36,w108],[w0,w1,w2,w106,w171,w36,w108],[w45,w0,w1,w44,w2,w106,w21,w108],[w137,w45,w0,w1,w44,w2,w21,w108],[w0,w1,w44,w2,w21,w174,w36,w108],[w175,w0,w1,w44,w2,w106,w21,w36],[w0,w1,w44,w2,w21,w176,w36,w108],[w121,w0,w1,w44,w2,w106,w21,w36],[w177,w1,w44,w2,w21,w36,w108],[w0,w1,w44,w2,w21,w178,w36,w108],[w0,w1,w2,w21,w178,w36,w108],[w0,w1,w44,w2,w21,w179,w36,w108],[w45,w185,w1,w2,w21,w36,w108],[w249,w45,w0,w40,w2,w21,w108],[w0,w1,w2,w21,w250,w36],[w124,w45,w0,w1,w2,w21,w118,w108],[w186,w45,w0,w1,w2,w21,w36,w108],[w45,w0,w1,w2,w21,w187,w36,w108],[w124,w125,w0,w1,w2,w21,w36,w108],[w124,w45,w0,w40,w2,w21,w108],[w124,w45,w0,w1,w2,w106,w36,w108],[w124,w137,w45,w0,w1,w2,w36,w108],[w45,w0,w1,w2,w21,w188,w36,w108],[w125,w45,w0,w1,w119,w2,w21,w108],[w45,w0,w1,w119,w2,w21,w108],[w125,w45,w0,w40,w2,w21,w108],[w125,w45,w0,w1,w2,w106,w21,w36],[w45,w0,w1,w2,w21,w176,w36,w108],[w45,w121,w0,w1,w119,w2,w21,w108],[w45,w121,w0,w1,w2,w106,w21,w36],[w189,w45,w0,w1,w2,w21,w36,w108],[w189,w0,w1,w2,w21,w36,w108],[w177,w45,w1,w2,w21,w36,w108],[w45,w0,w1,w2,w21,w179,w36,w108],[w180,w0,w1,w251,w2,w21,w36,w108],[w180,w0,w1,w119,w2,w21,w36,w108],[w121,w180,w0,w40,w2,w21,w36,w108],[w181,w0,w1,w119,w2,w21,w36,w108],[w182,w0,w1,w119,w2,w21,w36,w108],[w0,w1,w119,w2,w106,w21,w36],[w193,w121,w0,w1,w2,w106,w36],[w121,w1,w2,w21,w243,w36],[w252,w0,w1,w2,w21,w201,w36,w108],[w253,w0,w1,w2,w21,w201,w36,w108],[w0,w1,w2,w21,w254,w36,w108],[w193,w1,w2,w243,w36,w108],[w1,w2,w21,w243,w127,w36],[w0,w1,w2,w21,w183,w179,w36,w108],[w0,w1,w2,w21,w183,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 147) (nx := stop_x_6) (decHints stop_P 1001 [0x680b3cab0bab990c,0x4b3c1a0e13600686,0x13134b4b1314b0e3,0x295b1c5b29955c51,0xb29422422a6f21c2,0xb55c5c590e24b664,0x4b294224225b1ca5,0x22ca0df21c294b66,0xb4bb41b221c30e29,0xb9b9b2a4b4b42341,0x13b4207b23221b21,0x7b48804f9eb174f2,0xb21c9f414f88074f,0xf210420b6f617b43,0x1c0c0c229293b184,0x7b44881c7b221c02,0x3b3b00200220284f,0xb0bcf3b31f93b220,0x1d9f983b84b03b44,0x8600460c6f4b74f8,0xb5cb5684f92f98eb,0x6f21c221c5b1c5bc,0x21661231f422422d,0x1c757542e9f31f0e,0xb1c7b221cbb1cbb2,0xe203b03b2241b41,0xa2f2213b3b121b1b,0x25b1ca5b55c5c522,0xc2a4b664b2a42242,0x2b2231e2a2247f21,0x329b21c9b47fa22a,0x3221c37b2eb0e2ac,0x7b21c31c2a1ca0e2,0x3cb0ccb3d7b2321c,0x4b2e05e31e11e01e,0xe31e14b2e03e31e1,0xb321e11e04b01e11,0x3b457ff6f7b60301,0x1eb43b214af7b112,0xb2ba2277f67f207b,0xf330e29b3c3c9ba2,0x30e23c34afebeb57,0x3c33caa3ca367f23,0x4f24f41df5af331e,0xf2435afa7b77f234,0x4b04bf41df03eb54,0x1313eb1b387f43b0,0x331331b1bb11b3c3,0x331b3ab1b9b9baa1,0x2b2ba3ebfa0df94f,0xf2eb3eb9b3c3c9ba,0x7f0e33c0e3257f87,0x3c33caa3ca3eb336,0x3b0b0df251df331e,0xdfa77f4b1394f3eb,0xb0df4b3b04b06251,0x6133b131b13b1182,0xf244b0df994f8b2f,0x1c1cbb5775b4f2a4,0x3b126c3b003b22bb,0x1c5bcb5cb51e213b,0x61231f4224225b1c,0x1e231f226af21c16,0x1ba4f6b0df1b21b4,0x19518b8b57bb8bcb,0x9f1591ebcb371b95,0xcb7ab0b8babdbfbf,0xf1eb4b40af5ab1eb,0x11a1a6b6bab4b01a,0xab4dabab4b4d4dab,0x10ab04b113b3be6f,0x4b194fab4b07f30e,0x7b4d7b4b04b0ab4b,0x4b4d0c4b0e6ebb2f,0x6a6aab4b60e04b66,0x2e14c116366abab6,0x4c661e9a2e196e16,0x6aaababa3d1e90e6,0x31e9a6e65e90e696,0x4a5c9c5aa78f7434,0x1cbb75759ca578f7,0xb03b112211221cbb,0x5b13b3b121b1b203,0xe42e2a1e25b2c0e2,0x5b2b5ba5ba5b1e60,0xb2c2e6225b225b2b,0x1e22b2a2e61e21e2,0xa3da3d1e622e62b6,0x12c111e2b0e62c66,0x11e2b0e6a663e20e,0xe61e11e61e20e1a1,0x4f6111e212b1e122,0xcbb75756c21b2242,0x41b34f21c221cbb1,0x404a4f0e2421b42,0x13b3b126c22]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 298 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w1,w2,w21,w126,w36,w108],[w0,w1,w2,w126,w36,w108],[w191,w0,w1,w2,w36,w108],[w135,w0,w1,w2,w21,w36,w108],[w192,w0,w1,w2,w21,w36,w108],[w192,w0,w1,w2,w21,w36],[w15,w1,w2,w7,w21,w36,w108],[w15,w1,w2,w21,w255,w36,w108],[w46,w15,w1,w2,w21,w36,w108],[w256,w15,w1,w2,w21,w36,w108],[w38,w15,w0,w2,w21,w36,w108],[w15,w0,w1,w2,w21,w120,w36,w108],[w31,w15,w0,w1,w2,w21,w36,w108],[w121,w15,w0,w1,w2,w21,w36,w108],[w15,w0,w1,w2,w190,w21,w36,w108],[w193,w15,w0,w1,w2,w21,w36,w108],[w15,w0,w1,w2,w106,w21,w36,w108],[w137,w15,w0,w1,w2,w21,w36,w108],[w15,w0,w1,w2,w21,w127,w36,w108],[w38,w0,w2,w7,w21,w36,w108],[w0,w1,w2,w7,w21,w120,w36,w108],[w31,w0,w1,w2,w7,w21,w36,w108],[w121,w0,w1,w2,w7,w21,w36,w108],[w37,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w39,w21,w36,w108],[w0,w1,w2,w194,w21,w36,w108],[w0,w1,w2,w7,w190,w21,w36,w108],[w193,w0,w1,w2,w7,w21,w36,w108],[w0,w1,w2,w7,w106,w21,w36,w108],[w137,w0,w1,w2,w7,w21,w36,w108],[w0,w1,w2,w7,w21,w127,w36,w108],[w0,w1,w2,w21,w257,w36,w108],[w0,w1,w2,w62,w21,w36,w108],[w0,w1,w2,w258,w21,w36,w108],[w8,w12,w1,w2,w21,w36,w108],[w8,w38,w0,w2,w21,w36,w108],[w8,w0,w1,w2,w21,w120,w36,w108],[w8,w31,w0,w1,w2,w21,w36,w108],[w8,w121,w0,w1,w2,w21,w36,w108],[w8,w0,w1,w2,w190,w21,w36,w108],[w193,w8,w0,w1,w2,w21,w36,w108],[w8,w0,w1,w2,w106,w21,w36,w108],[w137,w8,w0,w1,w2,w21,w36,w108],[w8,w0,w1,w2,w21,w127,w36,w108],[w0,w1,w2,w21,w143,w36,w108],[w0,w41,w1,w2,w21,w36,w108],[w0,w208,w1,w2,w21,w36,w108],[w154,w12,w1,w2,w21,w36,w108],[w12,w63,w1,w2,w21,w36,w108],[w12,w117,w1,w2,w21,w36,w108],[w38,w12,w0,w2,w21,w36,w108],[w12,w0,w1,w2,w21,w120,w36,w108],[w31,w12,w0,w1,w2,w21,w36,w108],[w121,w12,w0,w1,w2,w21,w36,w108],[w12,w0,w1,w2,w190,w21,w36,w108],[w193,w12,w0,w1,w2,w21,w36,w108],[w12,w0,w1,w2,w106,w21,w36,w108],[w137,w12,w0,w1,w2,w21,w36,w108],[w12,w0,w1,w2,w21,w127,w36,w108],[w0,w1,w2,w30,w21,w36,w108],[w259,w0,w1,w2,w21,w36,w108],[w260,w0,w1,w2,w21,w36,w108],[w38,w34,w0,w2,w21,w36,w108],[w34,w0,w1,w44,w2,w21,w36,w108],[w45,w34,w0,w1,w2,w21,w36,w108],[w38,w0,w2,w21,w255,w36,w108],[w0,w1,w2,w255,w120,w36,w108],[w31,w0,w1,w2,w255,w36,w108],[w0,w1,w261,w2,w21,w36,w108],[w262,w0,w1,w2,w21,w36,w108],[w121,w0,w1,w2,w21,w255,w36,w108],[w0,w1,w2,w190,w255,w36,w108],[w193,w0,w1,w2,w255,w36,w108],[w0,w1,w2,w21,w214,w36,w108],[w0,w1,w2,w21,w195,w36,w108],[w0,w1,w2,w21,w195,w36],[w0,w1,w2,w21,w255,w127,w36,w108],[w0,w1,w2,w150,w21,w36,w108],[w0,w1,w263,w2,w21,w36,w108],[w0,w1,w2,w21,w209,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 298) (nx := stop_x_7) (decHints stop_P 6010 [0xb85e540e5401fe5,0xbb0c4f2e00b080b,0xb3c4f0bc4f0bb0e,0x80c4f0b6b0b00f3c,0x384070407010f2e0,0x20f00e5a0f86b838,0x6b0e061f0e030e0,0x10e01b01b035f0e,0xe536b371f103b03b,0xc4f000b80b0b802f,0xb0b13f3c0b3c4f0b,0x383810f008c4f0b6,0xc0f03030f81f86b8,0x4fe436b391f06b0,0x330df5b85b0b8de5,0x838281e640f1c5b2,0xb551b51b0e52e686,0xb378bb0b3c0e3bb0,0xe543030343781b31,0x4fe5133b33b3130,0xb3c0b3c0b80b0b8,0xb330b0b3430df30b,0x8838838383c0b6b0,0xf6b6b50f2e38383,0xb1553b53b0e51e36,0xb13b171bb0e16b1b,0x1b0e140e10141713,0xb0b809fe56b11b1,0xc0b3630df0b1e4b8,0xb8110b16b0e1d0f3,0x1816b0e138384b84,0x2e14b14b0e11e4b1,0x10b16b11e5116b13,0x56b1314b14b1816b,0xb630df4b80b0b8de,0xf3c0b3630df0b4b0,0x34b38384b880f870,0x5a1f75573e545f4b,0xe0b37e0b2e71e8de,0x377b1f1e79e80e51,0xbc1f1e31e723f2e7,0x54573e51e355f6b6,0x91e5664e5755442e,0xe74c4cdb4c0cdb1e,0x6bdbaadb2badb4c2,0xe56e92e73e94cdb,0xc6b6b6ca0c2b2baa,0xa2e798f88f3e7a70,0x2e73c775752b6b2b,0x2e70e50e7a8f2e79,0x51b51b5e573e565f,0x3e33cdb3cdb1e94e,0x5f1e39e93cdb6bdb,0x775751e3d1f6b6b7,0x6b5e76b2e792e76b,0x553b53b3bae576e5,0x2badb4cdb4cdb1e9,0x4c6bdb6b6bdbaadb,0x2ba2e6ba2b2babe9,0xb3c39b330b2b6b6b,0xbdba2b2b3cdb9b0,0xe0b2c3c2c3c0b33,0xb330ba332c3c2c3c,0x20e30b13f00f3320,0xb331b0b1b330b40f,0xf338b0b9d8b0e30,0xbdb30b0e32b370fd,0xb1ddb3e32b1ddba2,0xb0b30b30ba2bdb2,0x1f2e30b30b30b0b3,0x8981e385fdbfdbfe,0x84480e084885b80b,0xb8866883828fbf0c,0xc0e90e890b0b80f4,0x90c93750c5797590,0x8830c80c0e832e0b,0xb6b6c1e30c6c886c,0xd0e79595f80d0c6,0xd1e30e80c1e0b55,0x885b80b8987d6b6b,0x883828448010f084,0xe890b0b4b4b8866,0xb80b97d9390d0e9,0x8c2f7d0d30e80c83,0x1e0b57797556bc2f,0xe81e30d0c0c0d86b,0x1fa0f1e88b80b890,0x80e3b81383866888,0xb936b90e890b0b11,0x83886c30b80b1e96,0x33c9ba36bf1f886b,0x5350cf0d3445339b,0x1b3443020f030e43,0xca4b4b30e634b31b,0xb750d57a750e32b3,0x3c0ba7d332b0daa2,0x83853f0d38333c0b,0xe37d6b6b0d30c2e3,0x302325507d0d0c0,0xc0b5770c7550c552,0xc30c3383380b0c3,0x9b33c9b0c36c6b6b,0x31b1b34430e03433,0xb0ca45f4b30e634b,0xc332b0ca0c2b0e32,0x6b0c6c0e30c1e3a0,0xb6b8b6b040df8b6b,0xb56b51cf6c6b445c,0xb446b061f06b0e46,0x16b0e3b6b150f226,0xb6bc1f6b6b040df1,0xb6b6c756b576c756,0xb6b6b33f6b6b75f6,0x40df0d6c0d0b6c0,0xd86c8040df6be1f,0x30d6b6bf1f6b0d6c,0xc0e6b6c0d6b0c6c3,0x6b166b65516ba5f0,0xb5770c7556b5561,0x6b6b80c7d80b0c7d,0xdf8b0e6b0c7d330c,0xe06b4cb6b8b6b340,0xb6b160f226b446b0,0x6b6b340df116b0e3,0xd1f6b6b0c6b6b55f,0x85f340df7d0c6b6b,0xb30e6b0c0c7d7d0c,0xf71f36339b33c9b6,0x35ebeb3515663391,0xe3b3131b1b31135,0xb56ba0e32b6ba113,0xb2b2b6b337a75756,0x3838333c0b3c0ba6,0xb6ba5f0c0d0c0d0e,0x32bfbfb2b36b2e36,0xb2bfb9bfb2c2b3aa,0x31e2c0efb1e2c9b2,0x2bfb2b2e32b2b32b,0xfb2bfb2bfb332bfb,0x32b33a3a3a32ba2b,0x73f2b2bfb22ba3a3,0x2b31b383f0e2b2fb,0xbfb93f2b2bfb1b1b,0xf2b332b2bfb8b2b8,0xba3f740df740dfe0,0x7c5990e898932b32,0xc0b4c5b95b797575,0xc95c89899aa4c0b7,0x5707445400904495,0x84b664b922a44750,0x6b6bcb7c33a7c8c8,0xc4c0b555c0e795cb,0xc47477045495c0b5,0x6b6bcba335c88555,0xc5b95b990e8989cb,0x90449985c899aa4,0x5c4b664b922a42cf,0xb4c0b55cb0e795cc,0x713b73b55196b0bc,0xcb5ccb7ccb3b53b7,0x98b990e898988a33,0xc96986b899aa4c8b,0x3b3b93b119939a6c,0xf0bb042e747cccb1,0x505040bb0e0940d,0x3cf01b01b0e00e74,0xb1f2e7103b03b010,0xdf2e09fb4c900fe7,0x2cfb2b940dffb940,0xcf2e0ccfb6cfb73f,0xb8f0cc96c9a92b92,0xb6c2bcc0a40df5e0,0x71b0e71b2e732e72,0xb2b2bbbfb9fba9de,0xb2cfb2cfb2c2bbbf,0x83f2b2c2b32b32bf,0xb952b1b92cfb2cfb,0x9a392b39a9a952b1,0x742b02b02b42ba9a,0x12b3b2b3b2b12b0e,0xdfc40dfc8f2b332b,0xf2e732b32bd8fc40,0x9de73b0e73b2e723,0xb1d40df1bb19fb4c,0x2bd40dffb1e4b11b,0xb1e1d2f1193f2cfb,0x92b91e4b513b1513,0x40e10141e1d2f11a,0xb0e7e8f11b11b0e1,0xb1d2f2e14b1e11e4,0xb2b2b75750e32b32,0xb5c0b2c0b2c9b2b9,0x42b335c8a82ba2b2,0xb447f8f5c2b72b74,0xb1b2b4b8f02b0442,0xb2b5c334b664b2b1,0xc5c5c332bcb6b6bc,0xca80b7c2c0b5775c,0x22b277077202b087,0x2bcb6b6bcb2b5c33,0x9b2b9b2b2b0e32b3,0x442b332b0c2b2b2c,0x4b2b1b1b2b4002b0,0x6b7c8c32b35c4b66,0xb57cb750ecb6bc1f,0xdf8bcb8bcbcb75c,0xdf5c8ccb0b8c0be4,0xc86b6bcb8ce0fe40,0x44cbcb8c5c8ccb88,0xe474cfcbcb7cb7,0xb3b11cbcb22c8f40,0x8c33cb6b6b13b3bc,0xcb6b6b5c8c5ccbcb,0xbf40df0b57758ccb,0x1cb18cb050df80bc,0xcb6b6b6cb6771776,0x55f6bcbcb050df33,0x40df8bcb8b0ecb6b,0xb6ba3ff40dfcc7cf,0xcb22d8f4004cc7c6,0x5c6bcb7ccc13b3b1,0x2b75750e32b32b6b,0xb2c0b2c9b2b9b2b,0x3cb8a82b6b2b2bcb,0xb7eb7112b6cc2b63,0x2b1b1b2b717ebeb2,0xccb13b3b2b3b112b,0xe32b6bcccbcb5c7,0xe546e596e536b2b,0xbb04c2e01e95e54,0xbaadbaadb4c0bb0e,0x704092e04cdb6bd,0xa6e0a00e55e9704,0x3b05cf11e01b01b,0x6e5a6b6ba103b3b0,0xe9be51b0e51b0e59,0xb4cdb99bb94c9bb2,0x9fa4ca3a3adb4cd,0x1b9791b94cdb6bdb,0x90e54909094ce979,0x19fa33a193b93b91,0x96e536b3ab3f6b6b,0x1e9be53b0e53b0e5,0xb1e4b11bb16b1bb1,0xb1e16b11aadbabad,0x11e91e4b713b1713,0xb0e140e10141e191,0xe11e4b0e56b11b11,0xe50b55a1f75516b5,0x1e792e595e595572,0xb36e0b1e89e70e5,0xf6b6bc3f1e39e81e,0x9bdb9ba1ddb1e312,0xdbaa2db0e2b0e3aa,0x1b31b1ba3adb2a1d,0xdb8ba1ddb09faa9c,0x3aa3db2b2bdbaa8b,0x2c8d0edb2c8d2c8d,0xdb32b32b2b332c8d,0x2bdb2b33db2bdb2b,0xa33a33a3a3a32bdb,0xdf450dfb5fa33aa3,0xc95b883a3a29f450,0x4454490e094995b0,0x4b9220c447505707,0x5750c59989984b66,0x898aa4c0b0c0b797,0xc6c886c99a0c90c,0x4450c6b6b6c0c33a,0x4c95b88447505797,0x922a44909094995b,0xb556d0e7954b664b,0xa33a8890c0b4c4c0,0x4c998998dd6b6b6d,0x15dd6da9980c8aa9,0x887173b3b53b3b75,0x6b66b96998b6b98b,0xe7951190e3b91939,0x96b0b4c4c0b556b0,0x90e8a33a6d0c0c6d,0xb8a996caa94c9989,0xb8da9b336b39f986,0x956d59a94452b2b9,0xa1b1ba44a0a0a0e4,0x757532b2b34b664b,0xa8aa8d0b8d0b2b2b,0xc0c1e3a9a86cf6d,0x6d0c330cdd6b6b6d,0x70e52090292550dd,0x380ca80b0c8d0b57,0x9b336c6b6b0ca0c3,0xc0e00c42b2b9b0ca,0x4b664ba1b1b0c440,0xc33aa2b2b32b2b3,0xdf8b6b6b0c6c30c3,0xc9445cb6b8b6b750,0x26b4000e4956b596,0x3b3b6b3b116b19f2,0x6b576c75c3f0e6b1,0x6c6d0b6c0b6b6b75,0x50df6bb5f750df6d,0x39f6b6d6c6d86c87,0x6d6b0c6c336d6b6b,0x5516bc5f0c0e6b6c,0xd0b5770e56191696,0xc6b6b80cdd80b0cd,0xdf8b0e6b0cdd330,0x6b4004cb6b8b6b85,0xf0e6b13b3b1b3f22,0xc29f850dfdd0c12,0x9b330e6b0c0cdddd,0x1566ba62b2b9b6ba,0x1b6b1195eb59eb95,0xb3116b0e3b6b1a1b,0x8d0b2b2b757532b2,0xc6d33a8a8aa8d0b,0x6b0e30e6bc5f0c6d,0xb87e740e74ce736b,0xf0bb0e0bb2e080b0,0x2c0b3a50df0ba50d,0x2e080cc0b6c0bd5f,0xc86c838384050405,0xf5f2e0e5f2e00e7c,0x3b03b010e01b01b0,0x1b0e71b736c3cc10,0xb2c0e3bb0b06fe7,0x343581b31b358bb,0x33b33b3130e74303,0xb2c0b2c0b80b0b81,0x330b0b3c50df30b0,0x838838382c0b2c0b,0x59f1e349f3383838,0x9f37cff50dff50df,0x6fe73b0e73b71e36,0x1bb0e1160df1bb10,0xe10141513b13b15,0xe78cf11b11b0e14,0x60df0b1e4b80b0b8,0x84b81e1d3f2c0b31,0x11e4b181e138384b,0x60df557552e14b1e,0x6f2e572e522f2e52,0x7470e51e716f2e50,0x9db4c90e763e740e,0xb260dfdb5cdb7cdb,0xccdb6bdb26f2cdb2,0xc96b9a92b95c97c9,0xc6b6b5c7c2b2b5cc,0x51e75752b6b2bcc7,0xb552e71b71b3e70e,0xe572e52b2e532e52,0x32cdb2cdb93392b2,0x3939392cdb6bdb3e,0xf6b6bf0f2e393939,0xe70e51e75751e3e3,0xe5460df5573b73b7,0x46f5e59cf2e532f2,0xcdb8cdb9db4c9755,0x2f2cdb2b460dfdbc,0x9cc98c9cbdb6bdb4,0x2b2bcccb96b9a92b,0xcbc2f6b6b11fcb8c,0xc39b330b2b6b2bcb,0xb2bfbfb2c2b9b0b2,0xc0e0b1e2c0b330b2,0xf320b330b2b331e2,0xb0b1b330b2330bd5,0x3f38b0b8b330b331,0xb2bfb2b32b1e30bd,0xfb42f2b3e3fb26f2,0xb0b30b30b2bfb2b,0x1f2e30b30b30b0b3,0xe352f660df660df2,0x80440e85b80b8981,0x868382895f7c8400,0x97c0e989880b0b4b,0xb98c93757c57975,0xc8c885c85c0e832e,0xf85ccb6b6bcb1e37,0xc1e0b555c0e795fb,0x8cb6b6bcb1e30e85,0x8080440e85b80b89,0x880b0b4b86838284,0x30b9cc9395c0e989,0xcb6b86bcc5c885c8,0xcb86b1e0b5779755,0xb890e81e35ccb7c,0x18383868cc0e88b8,0x9880b0b13b3b83b1,0xb830b1e9cb93cc98,0xb32c9b2b3cccb886,0x373762f5c3447339,0xe1b334303044344,0x32c2b4b664b49f33,0x2b755c572b7532b3,0x2c0b2bcc332b5c0e,0xb35c2e3838335c0b,0xcc5c5c0e3cb6b6bc,0x557c772030232770,0x380b7c2c0b5772b7,0x3cb6b6bcb35c3383,0x30440e39b32c9b2b,0xb4b664b31b1b3400,0x2b7c0e2b32b332c2,0x8c0e35c1e32b8c33,0xbcb860df8bcbcb7c,0x756fcbcb4476b6b8,0xb0e5f0cb0e4cb7cb,0xe3bcb159f22cb44c,0xcb6b860dfcb11cb0,0xb75cb57cb75c3f6b,0xbcb11f0ecbf0f5cc,0xdf5c8ccb0b8c0bc,0xccb88c8cb8c21f86,0xc33cb6b6bcb8c5c8,0xb6b6b5c8c5ccbcb8,0x1cb16cb67718ccbc,0xf0b577cb755cb776,0xcba60df80bcb960d,0xcba60df33cb6b6b8,0xb6b8bcb960df8b1e,0xf22cb44cb0e0cb46,0xb960dfcb13b3b17c,0xbe3f7ccb12f6bcb6,0xc52f960dfcc7c0ec,0x36b5c6bcb7ccccc7,0x63cc6339b32c9b2b,0x33113737ebeb3717,0xb33b11369f330e1b,0xc2b32b332c2b13b3,0xbcb3372b7575cb5c,0x83833cb0b2c0b1e2,0xbcccbcb5c7ccb0e3,0x454400fe536b2e36,0xbb5b95b4c5b5e50e,0xc60dfbb5bc60df7c,0x2c60df5b1e4c60df,0x2296e41e6f3f1c5b,0x1b2acf79f5e41e6a,0x3b63b61672f7c1b2,0xb8bb85e51e65e416,0xb81b0e88e4bb0e80,0x7e5183b83b818381,0xb5b1e41e85e53e4,0x45e83e41e630b5b2,0xb551b51b0e51e65e,0xe282bb5b1c0e2bb5,0xe41b41b0e48272f0,0x445e5163b63b6162,0xe4a5b1c5b7e50e45,0x21e41e6225b225b1,0xb225b1e67e41e61e,0xdb2b2bdb9b5b1c29,0x7b1e5b225ba1c2ca,0x3f225b1d222c7b2c,0x1b225b225b3225bf,0x8b5b8b225b221b5b,0xe22b22bdb2bdb7b2,0x5b2bdb2bdb2e25b0,0xba7ba1e282f25b22,0x93e25b25b25b25b7,0x466f924849b21c9b,0x1b1b0e28290e8242,0xb0e2975757b2eb22,0x2282f21c2295b1c5,0x90e24b664b294004,0x7544272f2a323442,0x94004225b1ca5b57,0x9b21c9ba24b664b2,0x2eb221b1b0e282a8,0x22d60df21c0e297b,0x21ea2bfbfb2b0e29,0xbfb9bfb2c2b21e2c,0xa2b1e2c0efb9b2b2,0x2b2b22b22bfb2bfb,0xb2bfb2bfb222b2e2,0xfb32ba20ea2fb7b2,0xb2b22a2ba2b3fb2b,0xe22b22b1d2b1ea2,0x276f0e2b7b27b22b,0xf0e2bfb1b1b2b21b,0xd8b2b2b8bfba9f99,0xe47e922b22b2bfb9,0x91e62e90050e0500,0xcaafcaafc4c6e02e,0x2e90e43e0804c66f,0xb9f5e05005050966,0xe4a66a5e0a3e086f,0xe494402e44c44554,0xe43e95b995b1e4a2,0x5b95b95b3e692290,0x891e6aa5b2a5b900,0x602091e692299800,0x52e72e6066096f69,0xb8bb800fe7475747,0xb00b0e80b1e8bb80,0x480e71e0b34e0b00,0xb81b0e8488505580,0x808183b83b818381,0x3030331e834e80e0,0x74477571e300d00d,0x7bb94c0e9bb95974,0x91b9a9495050490e,0xe7193b93b910e91b,0xfb0e94c9900fe792,0xcfbaafb2bafb4c00,0x1e9a3e91e094cfb4,0xba2ba06d06d02b0a,0xb4c5b554b0e74b52,0x74b14b14004665b4,0xa4b24ba6f94b7717,0x64c4b4e69669964b,0xb989869aa4c8b98b,0x14b939a66a691e64,0xb2b2b5b13b3b63b1,0xb1e451e41e2ba2b5,0x44a5ba5b3e62b222,0x22b5b2b005b0e42c,0xb0e4a441e62b2b5b,0x1e62b222b2b30032,0x21b02b1e40442b44,0xe6066004f62b601b,0xa2e02c0052e0502,0xe41b51b001b051e,0xb0e41e2ba2e2b1e0,0xcafc2b1e62b2b222,0xc2b2b222b2b1e0af,0x2b222b1e0302c66f,0xe01b001b0e0a66a,0xe72662b2e0c9f14f,0xe7471b7471b6e7a2,0x2bbbfb20029fba97,0xb22bfb2c2bbbfb2b,0xb2cfb76f2b2c2b22,0xb892b2b8920022cf,0xb2a9a9a2b22b29a2,0x2002002501b2501,0x3b2b3b2b12b0e702,0x788f2e722b22b12b,0xe74713b747473b6e,0xd4f069fb4c977618,0xb11bb1d4f1bb1660,0xe199f2cfb2bd4ff,0xe1660b9f0611616,0x60e1a92b91181b6f,0x66513b1513b0e161,0xb2e16100e114f060,0x160e10e7bcf11b11,0x2e769e798f2e7116,0xd4f60d4f069fb4c9,0xfb2bd4ffb1fbd4f1,0x196f6086f06a9f2c,0xf61601a92b919d9f,0xac6f12b1c9f06004,0xb574b750e62b662b,0xb2b9b62c4b1e6754,0xa2b2b4b5b2c5b2c9,0x664b4b9a4ba32b36,0x7114b662b604042b,0x1b2b717eb4b2b74b,0x13b3b63b114b2b1b,0x522f8e54b1e64b66,0x9be522f5540e5454,0xdb7af5cbbdb9db4c,0xdb5c00db7af7afbb,0x6bdb92f7afdba7af,0x9a95c1e090e5ccdb,0x45c707049cc96b9a,0xf5c1ba1b5ce9fd6f,0x15c3b6b3b6b1cca2,0x6bcc06b05c05c05c,0x2fe540e542e5a6b,0xb3e8bb80b8bb8,0x70480e51e0b33e0b,0x18381b81b0e84870,0x36e81e08183b83b8,0xf6e51e306b05c030,0xe51b5451b544e506,0xb2002adb270dfdb7,0x5cbbdb270df9cbbd,0x2c22270dfdb270df,0xc2002ccdb6bdb41f,0xaa2f5c89cf9f9c85,0x2701b2cc6b6baa22,0xe50202002002701b,0xb19c3b6b3b6b15c0,0x26b27]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w21,w144,w36,w108],[w154,w38,w0,w2,w21,w36,w108],[w154,w0,w1,w44,w2,w21,w36,w108],[w154,w45,w0,w1,w2,w21,w36,w108],[w154,w0,w1,w264,w2,w21,w36,w108],[w154,w121,w0,w1,w2,w21,w36,w108],[w154,w0,w1,w2,w21,w127,w36,w108],[w0,w1,w2,w265,w21,w36,w108],[w266,w0,w1,w2,w21,w36,w108],[w0,w267,w1,w2,w21,w36,w108],[w38,w27,w0,w2,w21,w36,w108],[w27,w0,w1,w2,w120,w36,w108],[w193,w27,w0,w1,w2,w36,w108],[w0,w1,w2,w49,w21,w36,w108],[w224,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w268,w36,w108],[w269,w0,w1,w2,w21,w36,w108],[w63,w0,w1,w2,w21,w120,w36,w108],[w31,w63,w0,w1,w2,w21,w36,w108],[w121,w63,w0,w1,w2,w21,w36,w108],[w63,w0,w1,w2,w106,w21,w36,w108],[w137,w63,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w42,w21,w36,w108],[w43,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w196,w36,w108],[w0,w197,w1,w2,w21,w36,w108],[w46,w0,w1,w2,w21,w120,w36,w108],[w31,w46,w0,w1,w2,w21,w36,w108],[w121,w46,w0,w1,w2,w21,w36,w108],[w46,w0,w1,w2,w106,w21,w36,w108],[w137,w46,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w159,w21,w36,w108],[w270,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w111,w36,w108],[w210,w0,w1,w2,w21,w36,w108],[w38,w117,w0,w2,w21,w36,w108],[w117,w0,w1,w2,w21,w120,w36,w108],[w271,w117,w0,w1,w2,w21,w36,w108],[w117,w0,w1,w44,w2,w21,w36,w108],[w45,w117,w0,w1,w2,w21,w36,w108],[w193,w117,w0,w1,w2,w21,w36,w108],[w117,w0,w1,w2,w106,w21,w36],[w0,w1,w2,w272,w21,w36,w108],[w273,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w237,w36,w108],[w274,w0,w1,w2,w21,w36,w108],[w38,w256,w0,w2,w21,w36,w108],[w256,w0,w1,w2,w21,w120,w36,w108],[w121,w256,w0,w1,w2,w21,w36],[w193,w256,w0,w1,w2,w21,w36,w108],[w256,w0,w1,w2,w21,w127,w36],[w38,w0,w104,w2,w21,w36,w108],[w38,w0,w2,w21,w120,w36,w108],[w271,w38,w0,w2,w21,w36,w108],[w31,w38,w0,w2,w21,w36,w108],[w38,w0,w44,w2,w21,w108],[w38,w0,w264,w2,w21,w36,w108],[w121,w38,w0,w2,w21,w36,w108],[w38,w0,w2,w106,w21,w36,w108],[w137,w38,w0,w2,w21,w36,w108],[w275,w0,w1,w2,w21,w36,w108],[w0,w1,w104,w2,w120,w36,w108],[w193,w0,w1,w104,w2,w36,w108],[w163,w0,w1,w2,w21,w120,w36,w108],[w276,w0,w1,w2,w21,w120,w36,w108],[w271,w0,w1,w2,w120,w36,w108],[w0,w1,w44,w2,w21,w120,w36,w108],[w45,w0,w1,w2,w21,w120,w36,w108],[w0,w1,w264,w2,w21,w120,w36,w108],[w121,w0,w1,w2,w21,w120,w36,w108],[w0,w1,w2,w106,w120,w36,w108],[w137,w0,w1,w2,w120,w36,w108],[w0,w1,w2,w21,w118,w120,w36,w108],[w0,w1,w2,w21,w118,w36,w108],[w124,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w164,w120,w36,w108],[w0,w1,w2,w21,w164,w36,w108],[w165,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w120,w127,w36,w108],[w277,w0,w1,w2,w21,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 298) (nx := stop_x_7) (decHints stop_P 6260 [0x4513b542e516f6e5,0xdfdb1e514e53b545,0xb16006470dfdb470,0x470dfdb11bb16b1b,0x60e16110af4ddbab,0xb1af11816b0e1600,0x713b1e1611e6faba,0xb3e10110606713b1,0xb161e10e56b11b11,0xb20df9bdb9b2c1dd,0xdb92f1d3db0e202f,0x21b21ddb0e2b3a1d,0xb8b7b1ddb41f9c1b,0xdb2b2bdb0af1d8bd,0xedb21c2c2a02f2ca,0x2b1ddb2c7b2c02f0,0x2b22b2b2226f2bdb,0xbdb7b2bdb2b22db2,0x1f2224fa2aec22b7,0xb27b2e234fa7baa4,0xb4c4c9b0e27b27b7,0xe8959544f95c5859,0xb43fa1b1ba998990,0x29929975751afebe,0xfa4caa95b4c5b7b9,0x4b664ba940042224,0x5c535335c5a59229,0x9b63f02f9b22a2fa,0xb63fa1b1ba998aa8,0x5b55a0e7a5e6febe,0x4b994004225b02fa,0xa4c7ba2992aa4b66,0xc8b662929aa870df,0x554f4b6b5158b6b4,0x36b698998114b54b,0x4b574b7513b3b1a3,0xb5b4c5b1e6969975,0xb24b4004664b6aa4,0xb51564b4b1e64ba4,0x66114b54b5f6f4b6,0x6986bcc88b6bcc8b,0x114b0e3b61cc336b,0x70df5b554b0e74b5,0x4460e04b4665b4b9,0x6cc6b64b2af4b24b,0x4b34f970df4b3e69,0x6bcc39b6bcc9b4e6,0x4b5eb4b6b51562b3,0xb617b1b1b6b114b5,0x662b6cc6b114b0e3,0xb4b1e6754b574b75,0x97b4b7b7b4b5b7b5,0xe64b1e6040464b4b,0x1e47750e758e74b1,0x4c9bb5b95b95b5e7,0xa5b2a5b1e499bb5b,0x43e691e296e41e6a,0xb616a91b21b2995e,0xe7571e65e4163b63,0x3e4bb0e80b8bb852,0x18381b81b0e84e48,0x707f1883b83b3b88,0x40b441e85e73e47e,0x41e630b5b20b5b0e,0x2e465e82881e480e,0x71b0e71b71e61e43,0xc0e2bb5b7e71e47e,0xe482a0e282bb5b2,0x3b63b6162e41b41b,0xb225b1e495ba5b16,0x41e61e21e41e6225,0x5b2c29b225b3e67e,0x25b1ea2bfbfb2b9b,0x2b221e2c1e5b2c0e,0x5b225b3225ba225b,0x8b225b221b5b1b22,0xbfb2bfb2b7b28b5b,0xb2bfb2b2e22b1e25,0xea1e2a225b2a25bf,0xe25b25b225b225b1,0x6e4dcf4486e40442,0x9950052e95b995b6,0xc05b95b95b1e6922,0xe6aa5b2a5b4c4c04,0x20aa1e692290e41,0x202504241e60606a,0x42a02205b2c02205,0xb4436e404460600e,0x5b2b2b5b63e41b41,0xa5ba5b1e61e21e2b,0xe61e21e6225b225b,0x1b0e51b51b538e55,0xdba9db2ca99e5355,0xdb2c2bbbdb2b2bbb,0x2b2b332bdb2cdb2c,0x9a9a90e52cdb6bdb,0xb42ba96b92b3932b,0xb91b372b42b02b02,0x2b3b2b3b2b12b791,0x2f6b6b17f2b332b1,0x81b2e51b532b32bb,0x8480e5bb0e80b8bb,0x8781b81b87848080,0x8804fe5183b83b81,0xe81e0b36e0b0e80b,0xf6b6becf1e31e836,0x51b4e52b6e51e33a,0xadbadb5e5451b54,0xb2c0bb0e0bb02c2e,0xcdb6bdb2b2b222bd,0xb222ba2e080a2e02,0x6e02b00e5a6b6ba2,0xfcf100701b01b07,0x22b22b103b3b003b,0x1bb11b53b53b51b5,0x80e16b0e1bb0e16b,0x1b11b17140e10141,0xadbadbbe52b9e571,0x2b2bdbeb2bdb1e4b,0xbeb2b1e4b0e16b11,0xe11e4b0e16b112be,0xca85b0ca5b2212b5,0x50c5440c0e00c480,0xb992b0c2b505002b,0x75750c599334b664,0xaed9b0c9b922970c,0x1ba0c6c990e2929a,0x24540cebeb6c0c1b,0x20e720e524242b2b,0xb0e20c29b21c9b55,0xca5b227b2eb221b1,0x94420a0a48aa85b1,0xe291e29334b664b2,0xb12b2ba5517b2291,0xb556b0e7a0e56b12,0xbeb9bc70dfc70df9,0x399a1b1ba20c0c2e,0xba686ba88b6ba8b3,0x3116b0e3b6b19966,0xfeb9eb9aa0e93393,0x6b8b6b1c8b226b64,0x2b22b445ecf6b17f,0x16b26b4000e42525,0x5f0f6b13b3b6b3b1,0x9b0e6b0e27525727,0xc21c6b0e21c29b1c,0x1b0e264f6b26c296,0x511e2eb0e26b221b,0x5770e5612b162b65,0xeb90c7b99b0c7b9b,0xf8b1e27b1b1b0ceb,0xf6bb2f6b8b6bd70d,0x13b3b1cb6b40043a,0xe7b0c6b226be3f6b,0x7eb2eb20c7b7b0c0,0x1b7571b7954e792e,0x9bb1e94c999e71b7,0xb4cfb4cfb99bb94c,0xe74cfb4cfbaa33af,0x942e9a5e927f990,0x19591b91b9594909,0xf37fa33a193b93b9,0x3a3a74fe70dfe70d,0xb8bb8571b71b757,0x480808480e7bb0e8,0x83b818581b81b858,0xe80b8804fe7183b,0xe884f881e0b36e0b,0xf70df31f1e31e835,0x8f2e71e347ff70df,0x5e71b7471b748e7a,0xbb002f2e09fb4c9,0xc2241ffb02f0bb0e,0x82e0ccfb7bfb41f2,0xcc97b9a22957f2e0,0xb01b056e041f00e7,0x27b103b03b010501,0x71b73b71b73b727b,0xdf1bb100fe765f2e,0xe14af0e1bb0e1080,0x11b15140e1014180,0xe4b9fb4c90e7511b,0xfdcfbeb080dffb1,0x91e4b0e1080df119,0x4b1e11e4b1e1a9eb,0x5b94c5b22190f2e1,0x400484f89927f998,0x967f7c9707009797,0x757c51e94b664b0c,0x4c9b7c9b29297975,0xba7c8c990e2929aa,0x474cbebebcb7c1b1,0xe72577242477f92,0xb0e2929b21c9b552,0x1c5b22cb2eb221b1,0x64b29400489985b9,0x7b2294e2920e94b6,0x57791915af9cb771,0x9bcb4c9b55cb0e79,0xa1b1bcb2cb7c29eb,0xc689988b94c8b1e9,0x32e913b3b16b969c,0xb22cccb99eb9aa99,0x1fcb37fcb8bcb1c8,0x2727f41df29c4473,0xe3bcb126b4000e4,0x5257275cb75f11cb,0x9b1c9bcbcb0e26b7,0xc298c2cb7b0e21c2,0xb221b1b0e2cb7b28,0x69c67711e2eb0e2c,0xb7b9b577577619c1,0xbcbebeb9cb7b99bc,0xb380df8b1e27b1b1,0x447fcb74fcb8bc,0xcbd1f13b3b16b6b4,0x7b7c0e7b7c26b26b,0x32f8e5eb2eb27c7b,0x32f553b0e53b53b5,0xfbcbbdb9db4c9be5,0x8c4b8af8afbbdb8a,0xf8afdba8afdb4bdb,0x98c4b0e51db6b187,0x44b1196b11a9a94b,0x51df94f44b08c0bc,0xb71a4fbc1ba1bbc2,0x18c4ba4b713b93b6,0x6b6b11d2f4b4bb4f,0x80b8bb83b2e53b51,0x8480808480e5bb0e,0xb83b871381b81b0e,0xb0b4b1e804fe5713,0xe810b0b132e0b4b0,0x4b134b34b1188115,0x4e59cf6e5133114b,0xe563e5453b5453b,0xe0780dfdb780dfdb,0xfdb4b0bb0e0bb062,0x6af780dfdb7b780d,0xf4b2e08062e01661,0x661751df7b7b651d,0x51df1011e0600e51,0x1b01b04b0110e08,0x61713b003b077010,0xdb3b51b51b53b516,0xa80dfbca80df9cbb,0xbc951df9c8bcbbdb,0xb0bc09c44b89ca4f,0x11beb1beb710e544,0x80dfdbde546f6e57,0xfdb4bdb8c4badba,0x1dbeb190fdcdbeb9,0xeb1aebeba4ba8c4b,0x51df17b4beb4b1eb,0xbeb0e1280df4b4ba,0x36f4d9bdc1ddb11e,0xfdcadb2b2bdb9bdb,0xe8bdc36fdc7ba36,0xd3db0e8bab8b8bab,0xfbd2db3a1ddb87f1,0xbeb1ddb27b1ddb6a,0xdb0e2b90f9c1bdb1,0xb2bdb42f2bdb2b1d,0xb2b8b2bdbebdb2bd,0x7bab51dfa2b2b0e8,0xaba90febebc51dfa,0xab7bebeb7bab8b8b,0xb8bebab9d8b8b97f,0x8c85b4b8c5b66eb8,0x54b54460e04b484b,0xe51df0c4b505004b,0x698c0c64b8c4b24b,0xb4b0e670c75750c5,0xfd80dfd80df8b0c8,0x1df6691e6966b51d,0x14b0cebeb9af66f5,0xf4b955013b3b63b1,0x5770e54b04b0161d,0xa9eb969668b94c8b,0x4c5b66114b0e3b61,0x24b400484b985b4b,0x60c4b0e69964ba4b,0x9b9eb660c0e696aa,0x61df9bc5859b4c4c,0x51df28990e895952,0x57599a1b1ba243f6,0xaa98b4c8b9eb1e97,0x9690c699c51dfa4c,0x61df99eb913b3b1a,0xa4fbca3bc355aad3,0x6fa8b55a0e7a0e53,0x19960c0c6ebeb8b3,0x3f36f9bebeb13b3b,0x63f751df28aa89b6,0xebeb9aa99a1b1ba2,0xb9eb9aa090dfa4c9,0xb024b2550e2fa7fe,0xc7b8b5770e54b04,0xb610e6eb90c7b98b,0xb4b8c9b66114b0e3,0x460e04b434b8c4b9,0x8c0c64b7b1b1b4b4,0xb60c67b7b4b1e62b,0x10e3b66561df1e6e,0x7172e1b4f2e1aaf1,0x6e1851df00e170e1,0xf6b8b6bcb8ba51df,0xe171111fcb6bcb33,0xf8bcb6bcb6b1e671,0xaaf68b1e1aaf8baa,0xf4d8babaaf8b668b,0xf0e6f51df661e197,0x10e3ba7fabab361d,0xe792e7561df2e61e,0xe73b73b7573b7954,0x4b99bb96b9bb2e99,0x1aafb2bafb4bfb4c,0xe94b994b0e71fb6b,0x4b090944b1199111,0xb9516b91b91b0e94,0x4b1a4b2b4b513b93,0xb73b75716b2b114b,0xe7bb0e80b8bb8573,0x48808661df088480,0xb8851381b81b0e84,0x1e804fe755813b83,0xb132e0b4b0b0b4b,0x1810e8115e80b10e,0x1e3114b4b134b34b,0x7473b748e76b2e71,0x2e09fb4c9765e73b,0x90dffb4b0bb0e0bb,0x1661761df2cfb2b5,0xa92b94b2e082e060,0x1100111e00e71661,0x3b051001b01b04b0,0x73b71b71661513b0,0xb6b0e2bbbfb1b73b,0x44b896b0e2b89bbf,0xeb510e744b02b02b,0xfe76b2e7511beb1b,0xb4bfb2c4b9fba900,0xfbeb12b2bfbeb2bf,0xeb12b9eb94b9a4b1,0x14b4b12b4beb4b19,0x9b2b2bfb11ebeb0e,0x2bfbfb2b9bfb2c2b,0xb0e8bdc2cdc2c1ea,0xb0e8bab2c8b8b2ca,0xb2fb32b2bfba2b3f,0xbfb22b2bfb761df2,0xb9d1e2b1bfb1beb2,0x2bfb2b2bfb2bfba2,0x8b2b2bfbebfb2bfb,0xebeba2b1ea8b2b0e,0x2baab8ba8bab2b2b,0xebab8b8bab2bebeb,0x4c5b66eb2b8b8b2b,0x4b044684b985b4b,0xc4b707004b74b740,0x60e964ba4b24b6b7,0x8b0e64b7975757c5,0xe69664b6aa4c8b7c,0xb17cebeba66964b1,0xe151550e164b13b3,0xe3b0e14c1152e150,0x2e188e10e3ba6e10,0x4b63e98b998b1e16,0x4b8b98b98b1e964b,0xb4b6aa8baba8b68b,0xb27704b64b61e964,0x8b5775774b04b024,0xe6eb97ca98b7c2c,0x9b4b2c9b6613b3b1,0xb4004b044634ba4b,0x62b2ba64b2b1b1b4,0x67c64b62b2b0e64b,0x10e3b64b1e6eb64b,0xb11b1b51162e136e,0xb8b111b11b0e1511,0xb4b61e2ba2b8b2b2,0xebeb2b1150e15164,0x168b4b8ba8ba8b2b,0x2b8beb2b8b0e12c1,0x2b0e1a1164b4b62b,0xb4b64b61e12bebeb,0xb1c29b225b1ea0e3,0x1c0e25b0b330b9b5,0xa22b225b1e7b1e5b,0x25b225b0b330b25b,0x225b225b3221ea1e,0x5b8b225b221b5b1b,0xb225b0e2327b28b,0x25b225b30b30b1e2,0x31caaac2e25b25b2,0xcacac21c1c233c1c,0xded1c9b1cacec9b1,0xaa23aa31c7b7bace,0xec2ba1d861dfa2ec,0xbab51dfa22a2ba1d,0x961df32e233232a7,0x20e3baf37b33ac22,0xfacdaf7b27bcaf2e,0xc21b2e61dfacd61d,0xdff61dfacec1b1ba,0xeafec8b7b8b7b071,0x9b0b9b330b27b27b,0xe2a330b2b330b3c3,0x331b21b230bac330,0xf338b0b9d8b0e30b,0x330b1ea371df271d,0xe0b23c1c1c3c20b,0xa20b330b1c7b7b3c,0x23233221ea32232a,0x230b30b30b220b0b,0xb23237b27b230e23,0xe25b1c29b5b9b225,0xf1d0e25b471df2b0,0xe25b225bac22571d,0x71df0e21b5b1b1b0,0x1c7b28b5b8b225b6,0x5b225b31c1c31caa,0xb2a25b3aa31e7b1e,0x31e25ba7ba7b2e25,0x5b7b37b31e2e4f22,0x1e27b25b225b25b2,0xbe9bbb9b9bbb3e9b,0xa82f0baa0b0baa0b,0x1ba01fac51dfa24f,0xb971df0bfaf0b0e,0x61df0ba71df0b01f,0xbf0b01f0be4f0b9,0xb1ea2bf01f01f1bf,0x330b9b0b3c39b330,0xab0e8bdc3cdc7b0b,0x2b330bab3c8b8b3c,0xe31ea0b330b30ba3,0x20b0e8bab8b8bab1,0xb330b2330be71df3,0x30b30b9d1e31b0b1,0xe8b38b30b0b30b0b,0x8b33ab8b8bab3e30,0x9bab9bdc2dab338b,0xf2bab2ba1dab2d4d,0xfbd2ab0e8b1df71d,0x2dab27beafab081d,0x81dfab1b31b1b2d3,0x3dcaa2d0e33bf2d1,0xe8bdc2ddc7b33cdc,0xa7b3aa3ab8b8bab0,0xb8ba8baba33aa34f,0xd330bf37b3baf3aa,0xb337b8b30e8b0e32,0xab9d8b8b381dfab7,0xcdc1cdc1c38b8beb,0x1c29b225bdc1cdc1,0xe8b5b1c0e25b9b5b,0xe1fab7b8b8b1cab0,0x22b225b21fb5fe0f,0x5b581df21d2481df,0xb97fab1e25b225b2,0x681df225bab7b8b8,0x225b2caf25b25b32,0xab8b7b8bab1e21bf,0xb1b225b0e8b381df,0x225b225b7b1e21b5,0x228b8b1e20e8b28b,0x7b7b9bab9bdc5dab,0x7b7b2bab2b7b1dab,0xb37beafab7b7b3ab,0xbab1b21b27bab0e8,0xdc5ddc5ddc5d0e27,0x8b25d7bdc7b2dc5d,0xa3f85fab8b8bab0e,0x227b27b7b252f29f,0xdaf7b2ab8b8bab7b,0x7b7b222bf7b7b27b,0x7b0e27b2ab8b8bab,0x28b8beb8b20e8b22,0xc0e2bb5b52727252,0x4881b21b208bb5b1,0x63b6162e41b41b0e,0xe489985ba95b163b,0x1e485b0b81e61e21,0x25b5b2c90df25b5b,0x8682882881e41e62,0x45b0b0b5b1e67e46,0x922990091e80e494,0xb00b05b1e81e41e6,0x1e630b5b20b5b0b0,0x4881df781df44044,0x63020335e80e466e,0x1c022020201e6060,0x600e42302204245b,0x30e42b445baa5b60,0x5b35b1e41e61e21e,0x40441e6225b225b3,0x5e61e263e41b41b4,0x484485b0c7c5b00,0x4b7c220c7094491e,0x91e00c7c0c7c4b66,0xb7c0c7c0c95050e0,0x861dfa81df4bf00d,0x81df06c0e00d0e09,0xc5b0e06b06c09c0b,0x941e044984485b90,0xc94b664b0c22950,0x90c0e0707991e099,0x90e09aa4c00fb90c,0xbc0cb02b0a06c0e0,0xf8e0bb3e44e090e0,0x1e81e0bd81dfc81d,0xb2e01e89662e91e0,0x5e80e40b660b33e0,0x3e9899836635e030,0x1e0b9b0b9b85b0b8,0x8228400488961df3,0xe8282820e84b8683,0x1b1b3f81dfe81df1,0x90cb7febeb091df3,0xe034225b3c35b39,0x1b0031b01b442443,0xa9a994b664b881b4,0x90df30b3c9b3c9b9,0x8828280e282830be,0xdf3491df391df5bf,0x691df31b1b31b591,0x969988998f4febeb,0xb8b0b8b85b0b81e,0x40080440e84b630b,0x86860e8683828668,0xb13b3b11e3661e86,0x2a0df5b0c4b94b64,0x14460e04b4665b4b,0xb3b43b1013b03b44,0x96c6c88891df4b24,0xa0df8b4b696b96b6,0xbaf2a0df2a0df8b2,0xbf668868680e6868,0x14b7bf33a91df666,0xb6c8c5b13b3b63b1,0x1df49448c6c8c6c5,0xc226c6c006c1e4c9,0xb05f5b1e6f51df68,0x5f005f05b1e405f5,0xaf1c5b205f5b05f0,0xdf1e481e405f2e6c,0x446bf2e65bf22e81,0xdfe91df03e4d91df,0xb63b006c7f020f91,0x6001e61a1df6003,0x3b03b003b0e08be,0xc0cfc0c7cfc0e41e,0x7c0c7c0c1e07c0c7,0xa0dffc5a0dffc1e6,0x5a0dffc5a0df2e05,0xe41e6daf89ffc7b,0xe6391df7b7bf81df,0x3b003b4e02a1df01,0xdf90c90ca01e603b,0x1cac5bac5ba00b81,0x80e03d61df2eac00,0x404491dfac02484,0x1b020e91df0030e,0xdf0e020e04b664b0,0xaa3aaca1c07b03a1,0xf7a54a1dfa20a023,0xba9afa22a7a55a1d,0xbb1c200231c3c3a7,0xac1cacacbb1cacac,0xce61dfacac1c2ac2,0x1b3230032ac7b7b1,0xdf32ac23421b24ac,0x1b2a91df37b3591,0x1df2002002001b20,0x1df0e02a1df020f9,0x7a1df3b7b3b7b16a,0x5070705027b27b1,0x2e0200bb0e0ac0bb,0x7cfc103b03b010ac,0xca2e030c7c3fc0c,0xc3c37c0c7c0c7c22,0xcac1c22acfc1e03f,0x32231e030acfc7bf,0x1e0c7f2e07bf37b3,0xc4b0c94b6027b27b,0x4b5b6c5b64bcb006,0x6f61dfd7fd7f003d,0x44b60648480e064b,0xb3b061e062e04046,0xab03a1df006c4b24,0x6ccb3d64b11061e0,0x516006cb6ccb6ccb,0xe1cbabcb6c715171,0x6d7f3dd7f3d161,0xf3d11bb1d7f1bb16,0x611071df4dababd7,0x13b1413b160060e1,0x1691dfabab091df4,0x6113b1013b1e161,0xdf11b11b3e101106,0x51717151164e1aa1,0x11bb0e17a0df1bb1,0x1df11b11b0e10116,0xb0ccb0ccb3d0e1ba,0xcbabcb0c1e0cb0cc,0xa0df3d7a0df3d1e1,0xdabab7a0df3d1e07,0xbabb7f1e01e1eaf4,0xe101e11e01e1f4fa,0xc94b2b6b2b6b6a2,0xb5bac9bac9b4b64b,0x80e63667b7b4b5b7,0x64b4b7b4b87b4b7b,0xb661a1df66040436,0x110eb4b7b04b0114,0xb63b114b7b1b1b7b,0x504b1e64b6613b3,0xbb0e00b0bb050707,0x3b3b001032e0800,0xe81e0bca1df1003b,0x1e01e82e92291e01,0x1e01e0b30b220b0b,0x23235e05e8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w21,w278,w36,w108],[w279,w0,w1,w2,w21,w36,w108],[w271,w0,w1,w2,w21,w36,w280],[w271,w0,w1,w2,w21,w238,w36,w108],[w271,w0,w1,w2,w21,w238,w36],[w0,w1,w2,w21,w238,w36,w108],[w0,w1,w2,w21,w238,w36],[w271,w31,w0,w1,w2,w36,w108],[w271,w121,w0,w1,w2,w21,w36,w108],[w271,w0,w1,w2,w190,w36,w108],[w271,w193,w0,w1,w2,w36,w108],[w271,w0,w1,w2,w21,w127,w36,w108],[w239,w1,w2,w21,w36,w108],[w170,w1,w2,w21,w36,w108],[w0,w1,w2,w240,w21,w36,w108],[w31,w0,w1,w44,w2,w21,w36,w108],[w31,w45,w0,w1,w2,w21,w36,w108],[w0,w1,w44,w2,w21,w171,w36,w108],[w0,w1,w2,w21,w171,w36,w108],[w241,w0,w1,w44,w2,w21,w36,w108],[w45,w0,w1,w44,w2,w21,w108],[w0,w1,w281,w2,w21,w36,w108],[w175,w0,w1,w44,w2,w21,w36,w108],[w175,w0,w1,w2,w21,w36,w108],[w121,w0,w1,w44,w2,w21,w36,w108],[w0,w1,w44,w2,w106,w21,w36,w108],[w137,w0,w1,w44,w2,w21,w36,w108],[w249,w45,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w282,w36,w108],[w124,w45,w0,w1,w2,w21,w36,w108],[w125,w45,w0,w1,w2,w21,w36,w108],[w125,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w283,w21,w36,w108],[w45,w121,w0,w1,w2,w21,w36,w108],[w45,w0,w1,w2,w106,w21,w36,w108],[w137,w45,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w242,w36,w108],[w284,w0,w1,w2,w21,w36,w108],[w121,w0,w1,w264,w2,w21,w36],[w193,w0,w1,w264,w2,w21,w36,w108],[w0,w1,w264,w2,w21,w127,w36],[w121,w0,w285,w1,w2,w21,w36,w108],[w121,w180,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w176,w36,w108],[w121,w0,w1,w119,w2,w21,w36,w108],[w0,w1,w119,w2,w21,w36,w108],[w193,w121,w0,w1,w2,w21,w36,w108],[w121,w0,w1,w2,w106,w21,w36],[w0,w1,w2,w21,w201,w36,w108],[w286,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w287,w21,w36,w108],[w0,w1,w288,w2,w21,w36,w108],[w289,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w290,w36,w108],[w193,w0,w1,w2,w106,w36,w108],[w193,w137,w0,w1,w2,w36,w108],[w1,w2,w21,w243,w36,w108],[w177,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w179,w36,w108],[w291,w0,w1,w2,w21,w36,w108],[w292,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w106,w21,w127,w36],[w0,w1,w2,w21,w36,w293,w108],[w294,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w36,w295,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 298) (nx := stop_x_7) (decHints stop_P 4928 [0x53200289980ba90b,0x9a9a9322a3795379,0x33bb0b200280b0b8,0xa0df30b0b3c3bb0b,0x83c0b7b0b330b228,0x2881b3481b248200,0x1b2001b23838388,0x3131e02020020020,0x171512323133b33b,0x11bb0e10b1bb1517,0xe1311b11b0e10118,0x1e91e01e81e0bcd0,0x132e0b62e01e81e1,0x1e0601e12e82e01e,0xb0e090e090e05e1,0x30e033e08008b0e0,0x91e01e81e0bcd600,0x2e0b62e01e81e61e,0xe0605e8082e01e63,0x800b00b090901e65,0x30303b60c81df00,0x4b4b994b0e066011,0xb4b5b0b5b604b66,0xe848408004b664b3,0x34b24b2e0604042,0x90e090e04b664b0,0xf0e08000b0e00b0e,0xe030e03b600d81d,0xb994b1e01e81e0b3,0xb4b0b2e01e81e94,0xe8082e032e0b4b0b,0xb34b34b1e032e05,0x151600689980b4c9,0x16160e1939a71517,0xb1660cd0680b0b81,0xb3cd0b11bb1cd1b,0x8116160e1271df3c,0x413b141660c81df0,0xe18160e138383b1,0xdf06066113b1013b,0xb11b2e16100e1da1,0xb116163e1ea1df11,0x91600689980b4c90,0x80b0b8939a1fa1df,0xb10bcd1cd60cd06,0xdf08371df3c0b3cd,0x3818610b1df60d81,0xf0601b1df6160138,0xf4843b1df1312b1d,0xe48080880980881d,0x1df68800e8080800,0x432e402e40b5e40b,0x2291e85b0b0b5b1e,0xb5b20b5b1e81e69,0x8986681e65e81e63,0x1383860e88b80b89,0x5b94b94b1180e3b8,0xb24b4004865b4b0b,0x830b60b4b690e834,0x2b306636886860e,0x1b20431e45b03033,0xb1df63600e6031b0,0x2231e41e35baa5b1,0xe43c4435b35b1e63,0x43441e6335b235b0,0x61e40441e632230e,0xb1e01b01b1b0e01e,0x1b01b0e00e44e02,0xc3e02b1dfda1df6e,0xfc1e00e41e033e03,0x660c3222e3fc0c7c,0x33c66fc33223e37c,0xb32b326633663322,0x311063669b33c9b6,0xb1b3114b04b0eb4b,0xc94b114b0e3b6131,0xb5b7b5b63c4b64b0,0x4b87b4b386636334,0xb1e636040464b4b8,0xb5e71e45e74b1e64,0xaa0df5b1e495b4c5,0x1e41e6471df2c5b2,0x5e51e65e41e6a229,0xba0df5b5e50e4544,0xa0df5b1e4ba0df5b,0xe41e6571df1c5b2b,0x1e65b1df224b1df1,0xaa35b1ca5b1e65e4,0x20e4a44725272523,0xbb5b35b1c5b1e61e,0xe25b1e41c2bb5b22,0x21e6671df21c25b0,0xe2431e4021b0e21b,0xb41b0e41e66b1df2,0xe4163b63b6162e41,0x4b1df92299224e68,0x20e82ac829b20b9b,0x889987b2eb221b1b,0x4f20b2285b0b8299,0x284b86828400488e,0xb1b24247b28820e8,0xa22a9220301b1b41,0x88329b21c9b5b1df,0xeb26b1df220e1b22,0x225b1c35b399a7b2,0x4b664b8844203034,0x2822ea0df20b29a3,0x3e989987b2282828,0x9b0b9b0b0b80b0b8,0x282003e8faf31e0b,0x1b887b1df87b8384,0x8b1df331e82881b8,0xab1df31b1b39b1df,0xb0c90bbb1dfebeb,0x7050705092e08998,0xb0b890c90c9220c,0xc0bb0e0bb0ac2e08,0xb7b0bac1c22ac0ba,0x1b0401b2e080ac0,0xe0cb1df87b838284,0xac2e0db1df2e0ac1,0x3b03b010e01b01b0,0xb9b929227b27b10,0xb2881b881b0829b2,0x2989987b2eb221b1,0xdf20b0e20b85b0b8,0x86821e82440e8971,0x1e97b0e28820e84b,0xe30e1bbb0e1b3e9b,0xfe9b5e95e81e9b5,0xfa0df8bfde80e1b0,0x71511e0b9bffa0df,0xe11e91e4b1e87151,0x4b1e811bb10b1bb2,0x1014183e132e0b1e,0xb1e15e80e131140e,0xb0b0b9b1e95e11e4,0x1df21b881b3b8eb9,0xe831b1b32bb1df0c,0xe0b80b0b8998990,0x1df0e80b0ba71df3,0x31e8eb118384b87b,0x715133ad1c1df1e8,0x1bb0e12d1bb15171,0x101411b13b13b11b,0xe1ad11b11b0e140e,0x1e4b89980b4c90b0,0x80b0b80e1911939a,0x12ddc0b32d0b1e4b,0x38384b84b80e1ad1,0xe14b1e11e4b181e1,0xb9b0b0b9b1e91ad2,0xb7f2c1df28ebeb8e,0xe988990e831b1b32,0x80bf30e0b88b0b80,0x3b3b13868cb1df0e,0xd3c1df88eb0e8381,0x43f9292cb6bcb6ba,0x8b7b361df24c1df2,0x21c29b1c9b1c8b1c,0x48221c7b1bf21c0e,0x28286c1df25c1df4,0x20db1df08b1df0e4,0x1df0e3b7b128bf44,0x81df287c1df8111c,0xe23c1df7b8bf1e2e,0xe2eb0e27b221b1b0,0x9b5d7b9b7b9943f1,0x861bb1df167b6181,0x1b7bebeb8b7f7b0e,0x8bcb6bcb6b227b1b,0x7b5d0e7b5d5d8b5d,0x7b0e09b1df4222bf,0x1df13b3b17b9bf44,0x27b7b9bf227b7bf8,0xfa22a922032eb2eb,0x2ac329b21c9b8c1d,0xc3a7b2eb26b1df1e,0x22323225b1c35b35,0xf21c2a4b664b2344,0xfc7b1e2330e29c1d,0x7052e01e3fc0c7c,0x37c0c7c0c3223705,0xbb0e0bb03c2e01e,0x3cfc7bfc3322333c,0x231b0401b04032e0,0x1b036e031e02e32,0x3b0ac1df11e01b,0x99a40e2323103b3b,0xdf330e29b3c3c9ba,0xebcc1df591df3bc1,0x3fc37c30cdc1dfeb,0xdf0e3230030e233c,0xc1df33caa37b3ec1,0xd1df0d1df2322e3f,0x3c3c9ba99a3b3eb1,0x1df2d1df2eb3eb9b,0x334d1df33d1df2cc,0x34b0e33c33d3cb3a,0xa113eb2e34bec1df,0xd1df5e35d1df33ca,0x1bb151717151e2f6,0x10141eb11bb0e12d,0x2dcb3d0e1ad1140e,0xcb33a1e4b3acb3cb,0x1e4b33d3c30e1a11,0xe4b1e12ddc332d3d,0x1e11e4b131e11e31,0x11e3cbacb3d2e14b,0xe11e31e4b7151715,0xb11bb13c1bb11e31,0x13b1e13c113e31e4,0x11e31e4b1b13b11b,0xb0e140e10141e131,0x5e11e4b0e1311b11,0x3b3b31b3b1b11313,0xb3c38b3996b1b11b,0xe3b318867bf36338,0x9b3c3c9ba99a1130,0xb332f4f7d1df23eb,0x884d1df38d1df0e1,0x830b3b0df30b99a3,0xe2f9d1df38eb8383,0x8b1c1c8b6bcbcb6b,0xdf2ad1df323440e2,0xd1df0442442bd1,0xb116d1df28bf4c7f,0x263fa29213b3b7b3,0xb1c9b7ba7f2cd1df,0xb225b0df21c21c29,0xf25bf28dd1df81c7,0xb0e29d1df7b0e28b,0x11e2eb0e27b221b1,0x67b61316361cc1df,0x89b5d7b9b7b9963f,0x1b1b7bebeb8f4f7b,0x5d8b6bcbcb6b227b,0x1d1df0447b228b5d,0x5d13b3b17b9bf400,0xf7b7b7b0df7b5d7b,0xb7b27b29bf7b391d,0x980b0c90beb2eb27,0xc7050705062e089,0x2e080b0b81661939,0xb0df0b4b0bb0e0bb,0x1661e71df3c0b39,0x838403b0403b2e08,0x1100111e01e18613,0x3b011001b01b04b0,0x37979531660e13b0,0xb8bb0b3c0e3bb0b5,0x30344b3b81b31b33,0xb111b31b32e144b0,0x34ba94b89980ba90,0x4b80b0b81eb91939,0xab0df30b0b4b0b3c,0x83810beb1330b0b3,0xb34b18313883884b,0xb5e1330e14b4b134,0xe10e3bbb0e3b0e10,0xe19118b0b0b8b36,0x81e11e964b4b61e8,0xb0b0b8b68b4b8b1e,0x81e162e10e3b30b8,0x8b6b996b4b64b65e,0x4b024b21108b3c7b,0x3b10e638338114b0,0xc9b6a4b0c2b4b13b,0x440e64b6334b9b3,0x664b31b1b4b4004b,0x8b64b1e6364b0e63,0x61e30e12b118bacb,0x8b1e11e31e164b4b,0x13c1168b4b8b38b3,0xe10e3b338b338b0e,0xb2e11b11b1b0e162,0x131164b4b6111b11,0x3b4b64b61e11e32e,0xb14c15919771e10e,0xe1a12b14b14b191f,0xe1919a4b4b994c91,0xb683b3b88b4c98b0,0xe10e3b91939a64b4,0x5517914b11911aa0,0x16b1db1ed1df1e19,0xe1fd1df19c14b14b,0x683b3b88b6bcb8b1,0xe3b91cb336b64b4b,0x4b4b6bcb6bcb0e10,0xdf0e1df0e191cb6b,0xc7cfc4b11911f71,0x52e0607c0c7c0cfc,0x617c0c7c0c705070,0xcb0dffccb0dffc16,0xc4b0bb0e0bb062e0,0xfcb0dffc7bcb0dff,0xb04062e01661081d,0xf7b7b2c1df3b0403,0x11e0601e16617d1d,0x1b01b04b0110e010,0xe13b003b0cd10100,0x14d1fd1df1a11660,0x14b14b1eb11b31dc,0xb1a96b96b32e130e,0xfab4dabab4d8bab8,0x64b4b683b3b8181d,0x18d1dfab13b3b0e1,0xdfa2dadc114b1131,0x3aa37a5ab7ab51e1,0xaeb1a33a4b2afa4b,0xbbab2dabbbdca1eb,0xdc2d4b3dc3c32d4d,0x2d2ddc32d32ddc4b,0x3bab1b31ebeb13bf,0x1df0ab44b1b33beb,0x1beb1b32e144b02e,0x2d334b3891df4b11,0x4b133eb314d1df33,0xd4b4b3e1df17b4b3,0x24b211011eb30e1a,0x8b6b996b114b04b0,0xe6387bf7b88b2d7b,0xb2b4b114b0e3b610,0x4b4669b4b2d9b0c4,0x4b7b1b1b4b4460e0,0xe64b367b7b4b66a6,0xf2e1664e1df1e631,0xe10e3b0e1e7f1133,0xb3e1df6e104e1cd1,0x39fcbf1f8be7fcb8,0xe61e15e1df1911cb,0xbe7f8bcbabcb64f1,0x68be7f68b1e1e7f8,0x81df4d8babe7f8b6,0xf0e66bf661182e13,0xe3b9d1dfabab3c1d,0xca5b4e1df2e61e10,0xa4436cfaa53f35ba,0x7e1df7a56e1df0e4,0xac3c5b1e6a22a7a5,0xacacbb5b1e4ac35b,0xc5b2ac5bacacbb5b,0xac32e432e41e6ac1,0xe41b41b43e6ac322,0xb2acac66e43441b0,0x63b63b6160ac1b21,0x8bb8587878581e61,0xb2e41b1e4bb0e80b,0x3b818381b81b8081,0x1e85b0b0b5b183b8,0xb881e692291e489,0x30b5b20b5b1e40e8,0xe868832e83e41e6,0x3aa3a1ca1c1e65e4,0xa02727252725252,0xc30e1c3a7ba7b3e2,0x20021c2bb0e2bb21,0x30e0220e01e7b4e,0x1b04227b37b34e2,0x21b21b242421b1b2,0x20202123b23b2124,0x8581e0b1e27b0202,0xe92e20021e878587,0x80b1e8bb80b8bb81,0x80e01e0b4e20020e,0xb81b848481b01b04,0xe08183b83b818481,0x20202021e823e81,0xb1bb1517171511e2,0x180e17b0e1bb0e17,0xcb0ccb3d0e161101,0xb220c1e0cb0ccb0c,0xd1e05d3d5d3d1e1c,0xb1e01e17bdc227b3,0x101e11e01e17b227,0x6ccb6ccb1ccb3d2e,0xe2715171516006cb,0x61c3d1c3d161e11,0x3e211bb11c1bb160,0x1df0e160060e1611,0xb1e16111e211818e,0x1106061b13b11b13,0x4e1411b11b141e10,0x205b1c0220202016,0x3b6001e4242c7f02,0xc6c5b1c1c5b63b00,0x49e1df42b448c6c8,0x5b1e6561df61e21e,0x25b225b1e41c5b1c,0xe61e2431e41c2e62,0xe41b41b444e1df2,0xb01b3b1b001e6260,0xe07b2e07b3e01b03,0x61e03b03b0e00e40,0xe4001b01b0e069e0,0xc0c7c0cfc0c7cfc0,0xfc5dfc1e67c220c7,0xb1e67bdc227bfc5d,0x495b4c5b5e67b227,0xdf5b1e70e4fb0df4,0xe61481df2c5b2fb0,0xe4c91df44fb0df10,0x1df10e61a2291e70,0x7e71e49e1df6e45e,0x1e45e510e6ae1df1,0xc0df5b0c0df5b5e5,0x1c5b20c0df5b1e40,0xc1df1e41661581df,0x15e41661cd1df224,0xc8c6c5b6c8c5b166,0xc56c76c56c1e48c6,0x7f5b16618c226c76,0xf6cbb5b1e4f7f5bf,0x7f5bf7ff7fbb5bf7,0x41661681df1c5b2f,0x1dd1df1e27c1df6e,0x7e43b0e43b411661,0x1b21b2ce1dfbe1df,0x13b63b611bd1df6c,0xbb8587878581660e,0x4843b1e4bb0e80b8,0x381b81b0e83b3b2e,0x5bcd1813b83b8811,0x92291e41e85b0b0b,0x5b0e40b441e81661,0x40b10e6130b5b20b,0xe8110e82881e480e,0xe6311e432e41810,0xe2bb5b527272521,0xbd1df0e282bb5b1c,0xe43b41b41b43b482,0xc1c5b111b61b6110,0xe21e48c6c8c6c5b1,0x1e41c5b1c5b16611,0x21e41661225b225b,0xb1166117e416611e,0xbc5fcba5f8b1ccb8,0xe61e1ae1df12b11c,0x8b1c8b1e217b1e11,0x11668b1c68b1e11c,0x1e1228b228b0e17b,0x7b110e61a1df6613,0xb1b0e10e3b1e20e1,0x1e11b11b2e11b11,0xdcadc0e3b22e62e1,0x33eb4b7ba4b3aa3a,0xeb5eb7eb5eb5ebeb,0xedc3a10eeb17eb7,0x3ebeb4bdcdc4bdc3,0xcebbb0eebbb0eeb3,0x7b37b7b4b1ebeb1d,0xb131e1eb0e3eb34b,0xb44beb4b34b1133e,0xb4b4b7b10eb44b0e,0x1b33beb1b33beb1e,0x3beb1b1beb11eb31,0x8587878581b13b33,0x8480e1bb0e80b8bb,0xb81b81b83b848080,0xe0b1b13b83b81b13,0x9911e94b994b1e81,0x4b0b0b4b0e80b881,0x87b8810b0b132e0b,0x134b34b11881135e,0xc0c7cfc133114b4b,0x22eb1e07c0c7c0cf,0xfc166170507050eb,0x22ebeb62e0dcfcdc,0x14b0bb0e0bb0ebeb,0xe080eb22eb1e0166,0x1e11e06016614b2,0x3b01b03b0110e01,0x3b01b1b0116611b,0x1b13b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 225 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w15,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w7,w21,w36,w108],[w8,w0,w1,w2,w21,w36,w108],[w12,w0,w1,w2,w21,w36,w108],[w34,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w255,w36,w108],[w154,w0,w1,w2,w21,w36,w108],[w27,w0,w1,w2,w21,w36,w108],[w63,w0,w1,w2,w21,w36,w108],[w46,w0,w1,w2,w21,w36,w108],[w117,w0,w1,w2,w21,w36,w108],[w256,w0,w1,w2,w21,w36,w108],[w38,w0,w2,w21,w36,w108],[w0,w1,w104,w2,w21,w36,w108],[w0,w1,w2,w21,w120,w36,w108],[w271,w0,w1,w2,w21,w36,w108],[w31,w0,w1,w2,w21,w36,w108],[w0,w1,w44,w2,w21,w36,w108],[w45,w0,w1,w2,w21,w36,w108],[w0,w1,w264,w2,w21,w36,w108],[w121,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w190,w21,w36,w108],[w193,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w106,w21,w36,w108],[w137,w0,w1,w2,w21,w36,w108],[w0,w1,w2,w21,w127,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 225) (nx := stop_x_8) (decHints stop_P 2191 [0x55bb0e508f5bb1e5,0xf41e510f00f55457,0xe520f51b51b0e5a0,0x35f61f553b53b3b1,0x3f3e571f2e508f55,0xb830f2e581f5e51,0xf0b08f0b08f0b80b,0xb6b0bc0f3c0b308,0x8383840f891f808f,0xfd0f3360f50f86b,0x536b345f80f6b6b7,0x5752e75571f55757,0x79fb4c9757575757,0x18ffb18f7bb0e7bb,0x2cfb2b18ffb18ffb,0xe518ffb18ffba1f,0x2f9a92b923f9b1f9,0x74755f0e747c1f9d,0x798f0e71b71b788f,0x5f2b2ba8f773b73b,0xe1fd1fd2fd2f75f6,0x28f5bb1e52bd2f2b,0xe585f545755bb0e5,0xe5fbf51b51b0e540,0xf1f7e595f53b53b0,0xdb28fdb9db4c99e5,0xcf28fdba28fdb28f,0xf953f928fdb6bdb0,0x73fa5f96b9a9a91c,0xfe0f6b6b93f83faa,0x38f7bb1e7a6b6ba3,0xe72cf7470e5bb0e7,0xe73cf71b71b0e740,0x8f5775b8f73b73b0,0xf5775f1f55775573,0x7e8f57757d8f57c8,0xb38f0b80b0b8775,0xf8f2c0b338f0b38f,0xf84cf838f0bc2f0b,0x9f09f8c2f838385c,0xfc2fc2fc3fb3f331,0xbb45443c2f3b5f12,0x9f0e4bb0e4b60df4,0x41b41b3e439f0e42,0x5e5643b43b0e46cf,0xbb60df5b5e52e454,0xb60df5b1e4b60df5,0x5f1e41e6c5f1c5b2,0x51e65e41e6e5f22d,0x55454775713f5757,0x4c976577575752e4,0xbb7abf40abf049fb,0x2babffbabf7bb0e7,0x4abf66fbf5f2cfb,0xf2e77cf759f4049f,0xe58cf669a92b969,0xf7040422f040d3f4,0x6f16f1e71b71b706,0x6f0f773b3b773b72,0xe515f5bb50e42b6,0x5532f0e5e3f0e5bb,0xe59cf51b51b0e57,0x4c8f6e546f53b53b,0xfdb0e563e5454554,0x15fdb400415fdb15,0xf66db42f15fdb15f,0xf41f41f11f400415,0x4040462f6652f21,0xbb474441f6656f04,0x3f0e4bb0e4a70df4,0x41b41b3e479f0e4f,0x575643b43b0e4acf,0x757575452e475757,0xa70df4495b4c5b75,0xf2c5b2a70df5b0e4,0x2290e482f441e672,0x1e61e466f2e41e6a,0x5bb0e59b5bb50e1b,0x9f54599f0e576f0e,0x53b0e51b51b40e5a,0xb1e5d8f6e5b9f53b,0x9b3e1b5e9b2e53e1,0xba1e1b96fa86fa1e,0xb6b04f1e1ba6f6b6,0xe79b7bb74e1b14f6,0x7b6f0e7c9f0e7bb0,0xe71b51b40e7bcf74,0xf57575d9f73b73b0,0xe1b51b7575775781,0xe9b3e1b5e9b75752,0xdf91e1b92f9c6f91,0xdfe9f1e1bd6f9280,0xb1e1ba2f280df280,0x5bb0e548f5bb50e3,0xaf5450af0e5f9f0e,0x6f51b51b0e540e51,0xb5e5e8f6e53b53be,0x8b48f8b48f8b53e3,0x8b90f48f8b68b48f,0x4f34f61e3b24f48f,0x3bf6f90f90f54f64,0xb07f3b2af690f61e,0xb0e7490df7bb78e3,0x74717f0e7dcf0e7b,0x71b71b0e740e7b2f,0x30f575753b53becf,0xb53b757575757757,0x90df8b98b4c8b2e3,0xc8b2b490df8b68b4,0xcf6490df2e3b3af2,0x664f2e3ba92b969f,0xe3b37f2e3b27f62b,0xc0f1e9b0ebb9e9b1,0xff5fc5ff8f0cfa1f,0x9d9d24f1e1b72f42,0xb47f31f84f74f3af,0xf9d9d4af1e1b57f1,0x5af9d9d77f1e1b67,0x470e45b4c95b1e1b,0xe6922a1e48998445,0x844bb4a90df4bb41,0xb0e4a90df4485b0b,0xe674f1c5b2a90df5,0xf41b41b3e4f2f441,0xf4643b43b0e4f41d,0x2e4686838282e487,0xdfdfded1e61e494f,0xf044cf53fb1f91fe,0x705251df82f4049,0xfc6facac86f7a4f5,0x4fdedfdedfcf6634,0xdfdbb0fd0bbed400,0xed84facedacfdedf,0x2e4b4f0487f4fd66,0x51df651dfacac6af,0x4b4ff2f0851df667,0x51df040951df4040,0xac1b0c51dfb51dfa,0xf51dfe51df97f01b,0x6161df9af03b63b0,0xbbb059707950ac6,0xf00e4bb0bf2f0f2f,0x1b01b3261df0fdb4,0x561df6a7f0361df3,0x61df661df3b03b3b,0x4c90b961df861df7,0x4f939a400489980b,0xf2f0480b0b89664,0x1f3c0b3f2f0bf2f4,0xf4b4f044f2f660b3,0xaf4caf86838384ba,0x1df0404d61df040d,0xe4f61df71e4366e6,0xe458f4bb4071df51,0x41b41b3e4fd44bb0,0xf5b643b43b0e4eaf,0x1cf23f40f5b58f58,0x2296f0e459f445cf,0x58f5b58f5b1e692f,0x47f1c5b258f5b1e4,0x2271df4baf2e41e6,0xb2e66e41e6371df2,0xf8998785979581e9,0xd954f1e1b911f9d5,0x7e9bbb0e9bbb9b9a,0xb1e9b57f1b9b3e1b,0x8571df471df480e1,0xe4f1b4671df261df,0x1df3b83badfaf81b,0x71df86af8a71df97,0xb0bf8ad8e4f3e1b2,0xe1b2bfadad1bf1e1,0xe9bbb9b537a735a1,0xdf34e71df0e1bbb2,0xf1b4397f081dff71,0xf3b33bf181df1be4,0xa31e9b381df33be2,0x6f1e1ba21fae5f3a,0x1b9b1b5e9bae2faf,0xdf31e9b2e1b1b0df,0x1be4f1b371df3651,0x1e1b481df3e2f32e,0x681dfe2fe2f581df,0x979518b4c98b1e1b,0x39a652f968998715,0xb8bbbf0bbb11e3b9,0xbbf8b88b0b8bbf1b,0x4af3c8b3bbf8b68b,0xf4b410e3bbbf2e3b,0xb3faf146a7f1781d,0xb4bf3b881df31b11,0xe3b383868751df83,0x2e3ba81df6364bf3,0xc81df511e3bb81df,0xf51fbb15d81df717,0x410e3bbb8b51f151,0xbf1469af1e81df4b,0x1dff81df1b11b2d3,0x1f51f8b3b4bf3b09,0x609fa5fc1f50f8b5,0x6f2d2da6f662f8cf,0xf8b51f8b64f2e3bd,0xd51f8b68b51f8b51,0x1df61e3b67f2d8b2,0x1df2d2d0bf6caf85,0xf62d62e3b4bf3b48,0xf1e9b5e3b5bf3bb7,0x470e419f73fa8f60,0xe61e1b0e4d3f1e45,0xe4bb49b4bb41e9b1,0x91df0e41e9b3e1b3,0x1b4daf3e4491df43,0xb0e41b41e1b1e61e,0x1b63e43e1b643b43,0x9bbb9b527072501e,0x591df2261df0bb2e,0xb41e1b691df297f0,0x91df23b03b6f4f01,0x3f83f65fd0f1e9b8,0xf1e1b66f4022f04b,0x9b9b41e9b27f662a,0xf0094f41e9b3e1b4,0x66a81df1e1b4d61d,0x406bf42e1b41bb7f,0xf03f8b1e1ba91df0,0xc3f93f75f70f8b03,0xc91df4547bf470e4,0x7f3be9f2204f3e4,0xb403f8b03f8b1e3b,0xe403f1e4bb403f4b,0x3b77f1c8b203f8b0,0xdf4d91df0e403f2e,0xbf0e4951df1e4e91,0xb5bf2e3b581df221,0x91df41b41b0e40e3,0x3e3b6bf2e43b43bf,0x7176511e3bc7f3b4,0x1bb8b25f166bb156,0x10e3b669af166a7f,0x3b43b661b11b6f4f,0xd1f80f8b25f25f8b,0xb7b14f400412fe0f,0xf8b25f8b1e3ba2f7,0xb25f8b64025f0425,0xdf041e3b5af5d8b7,0x1df7b7b2bf640a51,0xa91df040641e3b68,0x1f45f1e9b6e3b43b,0x1656ff0f6b5fa3fe,0xe3b1e1b715eb7eb5,0xbb0e9bbb6e9b37f2,0x1df61e3b3e1b9b9b,0xdfebfaf16e61df16,0x1b3bf12a1dfeb1a1,0xb411e3bb81df3b1e,0x1e1bf4f1463a1df4,0xe1b3b1b1e3bc7f3b,0x1b1b3b5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w21,w36,w108]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 47 [0x20fa0f10f00f1ebb,0xb81f13f71f35f61f,0x91f3b3bc0f30f1b1,0xf50f1ebb40faebb,0x5f1b1b80f70fd0f6,0x1b23fb1f3b3ba1f4,0xf88f3b3b55fc1f1b,0x1b3b1b98]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0x3321f0a02023a0a0
def wit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 20) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130072__k13

theorem PEqualNP.Outside.V_meta_130072__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684490540690415776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684490540690415776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130072__k13.upper, PEqualNP.Outside.V_meta_130072__k13.lower⟩
