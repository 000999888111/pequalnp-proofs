import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127422__k12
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


def w0 : Nat := 0x88888888

def w1 : Nat := 0xa0a0a0a0

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xc0c0c0c0

def w4 : Nat := 0xcccc0c0c

def w5 : Nat := 0xcccccccc

def w6 : Nat := 0xccccfcfc

def w7 : Nat := 0xeeeeeeee

def w8 : Nat := 0xf0f0f0f0

def w9 : Nat := 0xfafaaaaa

def w10 : Nat := 0xfafafafa

def w11 : Nat := 0xfcfcfcfc

def w12 : Nat := 0xff00ff00

def w13 : Nat := 0xfff0ff00

def w14 : Nat := 0xfff0fff0

def w15 : Nat := 0xffff0000

def w16 : Nat := 0xffffaaaa

def w17 : Nat := 0xffffcccc

def w18 : Nat := 0xfffff0f0

def w19 : Nat := 0xffffff00

def w20 : Nat := 0xaaaa0000aaaa

def w21 : Nat := 0xcccc0000cccc

def w22 : Nat := 0xeeee0000eeee

def w23 : Nat := 0xf0f00000f0f0

def w24 : Nat := 0xf0f0ccccfcfc

def w25 : Nat := 0xfafa0000fafa

def w26 : Nat := 0xfcfc0000fcfc

def w27 : Nat := 0xffaa0000ffaa

def w28 : Nat := 0xfff00000fff0

def w29 : Nat := 0xffff0000f0f0

def w30 : Nat := 0xe00ee000e00ee

def w31 : Nat := 0xaa00aa00aa00aa

def w32 : Nat := 0xaaaaaa00aaaaaa

def w33 : Nat := 0xba00ba00ba00ba

def w34 : Nat := 0xcc00cc00cc00cc

def w35 : Nat := 0xcccccc00cccccc

def w36 : Nat := 0xee00ee00ee00ee

def w37 : Nat := 0xf000f000f000f0

def w38 : Nat := 0xfa00fa00fa00fa

def w39 : Nat := 0xff00ff00cc00cc

def w40 : Nat := 0xa0a0a0a0a0a0a0a

def w41 : Nat := 0xa0aaaaa0a0aaaaa

def w42 : Nat := 0xaaa0aaa0aaa0aaa

def w43 : Nat := 0xc0c0c0c0c0c0c0c

def w44 : Nat := 0xc0ccccc0c0ccccc

def w45 : Nat := 0xccc0ccc0ccc0ccc

def w46 : Nat := 0xe00ee000e00ee00

def w47 : Nat := 0xe0e0e0e0e0e0e0e

def w48 : Nat := 0xe0eeeee0e0eeeee

def w49 : Nat := 0xf000f000f000f00

def w50 : Nat := 0xf005f000f005f00

def w51 : Nat := 0xf00cfcc0f00cfcc

def w52 : Nat := 0xf00ff000f00ff00

def w53 : Nat := 0xf0affaa0f0affaa

def w54 : Nat := 0xf0cffcc0f0cffcc

def w55 : Nat := 0xf0f00000f0f0000

def w56 : Nat := 0xf0f0a0a0f0f0a0a

def w57 : Nat := 0x20f020f020f020f0

def w58 : Nat := 0x2222222222222222

def w59 : Nat := 0x2222a2a22222a2a2

def w60 : Nat := 0x2222aaaa2222aaaa

def w61 : Nat := 0x22aa22aa22aa22aa

def w62 : Nat := 0x2a2a2a2a2a2a2a2a

def w63 : Nat := 0x3030303030303030

def w64 : Nat := 0x3030f0f03030f0f0

def w65 : Nat := 0x30f030f030f030f0

def w66 : Nat := 0x3232323232323232

def w67 : Nat := 0x3300330033003300

def w68 : Nat := 0x3333000033330000

def w69 : Nat := 0x3f003f003f003f00

def w70 : Nat := 0x3f2a3f2a3f2a3f2a

def w71 : Nat := 0x4444444444444444

def w72 : Nat := 0x4444cccc4444cccc

def w73 : Nat := 0x44cc44cc44cc44cc

def w74 : Nat := 0x4c4c4c4c4c4c4c4c

def w75 : Nat := 0x5050505050505050

def w76 : Nat := 0x5050f0f05050f0f0

def w77 : Nat := 0x5500550055005500

def w78 : Nat := 0x5555000055550000

def w79 : Nat := 0x5f005f005f005f00

def w80 : Nat := 0x7070707070707070

def w81 : Nat := 0x8080808080808080

def w82 : Nat := 0x8888888888888888

def w83 : Nat := 0x8888aaaa8888aaaa

def w84 : Nat := 0x8888cccc8888cccc

def w85 : Nat := 0x88aa88aa88aa88aa

def w86 : Nat := 0x8a8a8a8a8a8a8a8a

def w87 : Nat := 0x8c8c8c8c8c8c8c8c

def w88 : Nat := 0xa0a0a0a0a0a0a0a0

def w89 : Nat := 0xa0a0aaaaa0a0aaaa

def w90 : Nat := 0xa0a0f0f0a0a0f0f0

def w91 : Nat := 0xa0aaa0aaa0aaa0aa

def w92 : Nat := 0xa0f0a0f0a0f0a0f0

def w93 : Nat := 0xa8a8a8a8a8a8a8a8

def w94 : Nat := 0xaa00aa00aa00aa00

def w95 : Nat := 0xaaaa0000aaaa0000

def w96 : Nat := 0xaaaa0a0aaaaa0a0a

def w97 : Nat := 0xaaaa2222aaaa2222

def w98 : Nat := 0xaaaa8888aaaa8888

def w99 : Nat := 0xaaaaa0a0aaaaa0a0

def w100 : Nat := 0xaaaaaaaa0000aaaa

def w101 : Nat := 0xaaaaaaaa0a0a0a0a

def w102 : Nat := 0xaaaaaaaa22222222

def w103 : Nat := 0xaaaaaaaa88888888

def w104 : Nat := 0xaaaaaaaaa0a0a0a0

def w105 : Nat := 0xaaaaaaaaaaaaaaaa

def w106 : Nat := 0xaaaafafaaaaafafa

def w107 : Nat := 0xaf00af00af00af00

def w108 : Nat := 0xb0b0b0b0b0b0b0b0

def w109 : Nat := 0xbabababababababa

def w110 : Nat := 0xbb00bb00bb00bb00

def w111 : Nat := 0xc0c0c0c0c0c0c0c0

def w112 : Nat := 0xc4c44444c4c44444

def w113 : Nat := 0xc8c88888c8c88888

def w114 : Nat := 0xcc00cc00cc00cc00

def w115 : Nat := 0xcc00ccc0cc00ccc0

def w116 : Nat := 0xcc00eeaacc00eeaa

def w117 : Nat := 0xcc88cc88cc88cc88

def w118 : Nat := 0xcccc0000cccc0000

def w119 : Nat := 0xcccc0c0ccccc0c0c

def w120 : Nat := 0xcccc4444cccc4444

def w121 : Nat := 0xcccc8888cccc8888

def w122 : Nat := 0xcccccc00cccccc00

def w123 : Nat := 0xcccccccc0000cccc

def w124 : Nat := 0xcccccccc0c0c0c0c

def w125 : Nat := 0xcccccccc44444444

def w126 : Nat := 0xcccccccc4c4c4c4c

def w127 : Nat := 0xcccccccc88888888

def w128 : Nat := 0xcccccccccc00cc00

def w129 : Nat := 0xcccccccccccccccc

def w130 : Nat := 0xccccfcfcccccfcfc

def w131 : Nat := 0xcececececececece

def w132 : Nat := 0xcf00cf00cf00cf00

def w133 : Nat := 0xcfcf0000cfcf0000

def w134 : Nat := 0xdcdcdcdcdcdcdcdc

def w135 : Nat := 0xe0e0e0e0e0e0e0e0

def w136 : Nat := 0xe0ee00eee0ee00ee

def w137 : Nat := 0xeaeaeaeaeaeaeaea

def w138 : Nat := 0xecececececececec

def w139 : Nat := 0xeeee0000eeee0000

def w140 : Nat := 0xeeee0e0eeeee0e0e

def w141 : Nat := 0xeeeeaaaaeeeeaaaa

def w142 : Nat := 0xeeeeaeaeeeeeaeae

def w143 : Nat := 0xeeeeeeeeeeeeeeee

def w144 : Nat := 0xf000f000f000f000

def w145 : Nat := 0xf030f030f030f030

def w146 : Nat := 0xf0a0f0a0f0a0f0a0

def w147 : Nat := 0xf0f00000f0f00000

def w148 : Nat := 0xf0f03030f0f03030

def w149 : Nat := 0xf0f05050f0f05050

def w150 : Nat := 0xf0f0a0a0f0f0a0a0

def w151 : Nat := 0xf0f0f000f0f0f000

def w152 : Nat := 0xf0f0f0f00000f0f0

def w153 : Nat := 0xf0f0f0f030303030

def w154 : Nat := 0xf0f0f0f050505050

def w155 : Nat := 0xf0f0f0f0a0a0a0a0

def w156 : Nat := 0xf0f0f0f0f000f000

def w157 : Nat := 0xf0f0f0f0f0f0f0f0

def w158 : Nat := 0xf0fc00ccf0fc00cc

def w159 : Nat := 0xf0fe00eef0fe00ee

def w160 : Nat := 0xf0ff0000f0ff0000

def w161 : Nat := 0xf0ffa0aaf0ffa0aa

def w162 : Nat := 0xf2f22222f2f22222

def w163 : Nat := 0xf4f44444f4f44444

def w164 : Nat := 0xf5f0f5f0f5f0f5f0

def w165 : Nat := 0xf5f50000f5f50000

def w166 : Nat := 0xf8f88888f8f88888

def w167 : Nat := 0xfa00fa00fa00fa00

def w168 : Nat := 0xfaaafaaafaaafaaa

def w169 : Nat := 0xfafa0000fafa0000

def w170 : Nat := 0xfafa0a0afafa0a0a

def w171 : Nat := 0xfafaaaaafafaaaaa

def w172 : Nat := 0xfafafafafafafafa

def w173 : Nat := 0xfcf0fcf0fcf0fcf0

def w174 : Nat := 0xfcfc0000fcfc0000

def w175 : Nat := 0xfcfcccccfcfccccc

def w176 : Nat := 0xfcfcfcfcfcfcfcfc

def w177 : Nat := 0xff000000ff000000

def w178 : Nat := 0xff00ff00cc00cc00

def w179 : Nat := 0xff00ff00ff00ff00

def w180 : Nat := 0xff00fff0ff00fff0

def w181 : Nat := 0xff22ff22ff22ff22

def w182 : Nat := 0xffa0ffa0ffa0ffa0

def w183 : Nat := 0xffaaffaaffaaffaa

def w184 : Nat := 0xffccffccffccffcc

def w185 : Nat := 0xfff0ff00fff0ff00

def w186 : Nat := 0xfff0ffa0fff0ffa0

def w187 : Nat := 0xfff0fff0fff0fff0

def w188 : Nat := 0xffff0000f0f00000

def w189 : Nat := 0xffff0000ffff0000

def w190 : Nat := 0xffff0a0affff0a0a

def w191 : Nat := 0xffff0f0f00000000

def w192 : Nat := 0xffff3030ffff3030

def w193 : Nat := 0xffffaaaaffffaaaa

def w194 : Nat := 0xffffccccffffcccc

def w195 : Nat := 0xfffff0f0fffff0f0

def w196 : Nat := 0xffffff00ffffff00

def w197 : Nat := 0xffffffff00000000

def w198 : Nat := 0xffffffff0000aaaa

def w199 : Nat := 0xffffffff0000cccc

def w200 : Nat := 0xffffffff0000f0f0

def w201 : Nat := 0xffffffff0a0a0a0a

def w202 : Nat := 0xffffffff0c0ccccc

def w203 : Nat := 0xffffffff0f000f00

def w204 : Nat := 0xffffffff22222222

def w205 : Nat := 0xffffffff33003300

def w206 : Nat := 0xffffffff44444444

def w207 : Nat := 0xffffffff50505050

def w208 : Nat := 0xffffffff88888888

def w209 : Nat := 0xffffffffa0a0a0a0

def w210 : Nat := 0xffffffffaa00aa00

def w211 : Nat := 0xffffffffaaaaaaaa

def w212 : Nat := 0xffffffffc0c0c0c0

def w213 : Nat := 0xffffffffcc00cc00

def w214 : Nat := 0xffffffffcccccccc

def w215 : Nat := 0xfffffffff000f000

def w216 : Nat := 0xfffffffff0f0f0f0

def w217 : Nat := 0xffffffffff00ff00

def w218 : Nat := 0xffffffffffff0000

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80]
def n7_QM : List Nat := [1,2,16,64]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d2_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0xacccacccacccaccc
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n8_B n7_B n7_L (by decide +kernel)
def n8_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n8_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n11_T : Nat := 0x28a028a028a028a
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,0x80,0x200]
def n11_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)

def n16_T : Nat := 0x2a80aa002a80aa
def n16_R : List Nat := [0,1,2,3,4]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaaaaaa,4,[4,3,1,2],true) :=
  mkSlice (w := 1) n16_B n8_B n8_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,1,2],true)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,5,7,15,17,19,21],[0,2,4,6,8,9,10,11,12,13,14,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,32,0x80,0x8000,0x20000,0x80000,0x200000]
def n16_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x2e2e2e2e2e2e2e2e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32]
def n17_QM : List Nat := [1,16,64,0x80]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d2_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 1 = n17_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 3 :=
  lowSearch n17_B n17_l2 (by decide +kernel)

def n18_T : Nat := 0x8f808f808f808f8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,16,32,64,0x80,0x800]
def n18_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n21_T : Nat := 0xaefeaefeaefeaefe
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,0x100,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n23_T : Nat := 0xa8eca8eca8eca8ec
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0xacfcacfcacfcacfc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n17_B n17_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0xaac8aac8aac8aac8
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0xaac8ffc8aac8ffc8
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n27_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xf0f0f0f,4,[0,3,1,4],false) :=
  mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n27_B n26_B n26_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,3,1,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n27_QM : List Nat := [1,2,4,16,32,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w34,w105,w157,w179,w189],[w105,w129,w157,w177,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 2 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 2) (nx := n27_x4) (hintWords 8 21 [0x99aa49000]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)

def n33_T : Nat := 0xaea0aea0aea0aea
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n33_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n34_T : Nat := 0x88a088a088a088a0
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [32,0x80,0x800,0x8000]
def n34_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0xaafcaafcaafcaafc
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n35_B n7_B n7_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n35_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0xaaccfcccaaccfccc
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,8,12),(3,4,12),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x33333333,4,[3,0,2,4],false) :=
  mkSlice (w := 0) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n36_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n36_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xf0f0000,3,[0,1,3],false) :=
  mkSlice (w := 16) n36_B n7_B n7_L (by decide +kernel)
def n36_Z : List SliceD := [(0x33333333,4,[3,0,2,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xf0f0000,3,[0,1,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(1,[]),(2,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,6,7,10,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,16,17,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n36_QM : List Nat := [1,2,16,32,0x100,0x200,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1c8d2240]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)

def n37_T : Nat := 0x2ee02ee02ee02ee
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n37_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x2ca02ca02ca02ca
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n38_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n38_B n7_B n7_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,64,0x80,0x200]
def n38_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w40,w129,w157,w179],[w34,w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 4 32 [0xd8]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n40_T : Nat := 0xa8aca8aca8aca8ac
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n44_T : Nat := 0x2cafafa02cafafa
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,19,27),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n44_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x330033,3,[0,2,4],false) :=
  mkSlice (w := 0) n44_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xff00ff,4,[1,0,2,4],false) :=
  mkSlice (w := 0) n44_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00ff00,4,[0,2,1,4],false) :=
  mkSlice (w := 8) n44_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n44_B n38_B n38_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,2,1],true),(0x330033,3,[0,2,4],false),(0xff00ff,4,[1,0,2,4],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[(2,0,2)]),(2,[]),(3,[]),(1,[]),(4,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,22,23,25],[0,2,8,10,16,18,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000]
def n44_QM : List Nat := [1,4,0x100,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 6 6 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6ac688]) n44_cfg (LevelN_nil true n44_T 4) rfl rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n45_T : Nat := 0xac00ac00ac00ac
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [4,8,32,0x80]
def n45_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x88b088b088b088b0
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n46_B n17_B n17_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n46_s0
  · exact n46_s1
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,0x80,0x800,0x8000]
def n46_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w82,w129,w157,w179],[w37,w105,w129,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 2 = n46_d3.length := by decide +kernel
def n46_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 2) (nx := n46_x3) (hintWords 4 32 [0xd2]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)

def n47_T : Nat := 0x88b0000088b0
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f0f0f0,4,[4,3,1,0],true) :=
  mkSlice (w := 4) n47_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n47_B n46_B n46_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0xf0f0f0f0,4,[4,3,1,0],true),(0xffff,5,[0,1,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(0,0,1)]),(0,[]),(2,[]),(1,[]),(2,[(2,2,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [16,32,0x80,0x800,0x8000]
def n47_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 5 5 134217727 5 27 134217728 0x1000000200000040000008000001 0x7fffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4938d2448]) n47_cfg (LevelN_nil true n47_T 4) rfl rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)

def n48_T : Nat := 0x24e024e024e024e
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n48_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n48_B n17_B n17_L (by decide +kernel)
def n48_Z : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n48_s0
  · exact n48_s1
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,64,0x200]
def n48_QM : List Nat := [1,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w34,w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 1) (nx := n48_x3) (hintWords 4 32 [0x9c]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n49_T : Nat := 0x2e002e002e002e
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,32]
def n49_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)

def n50_T : Nat := 0x244ee000244ee
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xf0f0f0f0,4,[1,0,3,4],false) :=
  mkSlice (w := 4) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n50_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xf0f,3,[1,0,3],false) :=
  mkSlice (w := 0) n50_B n17_B n17_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xf0f,3,[1,0,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[(2,0,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,5,6,7,10,14,17],[0,4,8,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,32,64,0x80,0x400,0x4000,0x20000]
def n50_QM : List Nat := [1,16,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 4 4 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x491e4]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n52_T : Nat := 0xee2ee000ee2ee
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n52_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0x44444444,3,[4,3,2],true) :=
  mkSlice (w := 2) n52_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n52_B n37_B n37_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x44444444,3,[4,3,2],true),(0xf0f0f0f,4,[0,1,4,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,5,6,7,9,13,14,15,17,18,19],[0,4,8,10,11,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def n52_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 3 3 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xa4]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n53_T : Nat := 0x88b0bfb088b0bfb0
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x55555555,5,[2,3,1,4],false) :=
  mkSlice (w := 0) n53_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n53_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0x11111111,3,[2,3,4],false) :=
  mkSlice (w := 0) n53_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xcccccccc,4,[0,3,2,4],false) :=
  mkSlice (w := 2) n53_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s4 : SliceProp true n53_R n53_T (0xf0f0f0f0,4,[3,4,1,0],true) :=
  mkSlice (w := 4) n53_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s5 : SliceProp true n53_R n53_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n53_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s6 : SliceProp true n53_R n53_T (0xffff,4,[0,3,2,1],false) :=
  mkSlice (w := 0) n53_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s7 : SliceProp true n53_R n53_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n53_B n46_B n46_L (by decide +kernel)
def n53_Z : List SliceD := [(0x55555555,5,[2,3,1,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x11111111,3,[2,3,4],false),(0xcccccccc,4,[0,3,2,4],false),(0xf0f0f0f0,4,[3,4,1,0],true),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[0,3,2,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
  · exact n53_s4
  · exact n53_s5
  · exact n53_s6
  · exact n53_s7
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(6,[]),(5,[]),(0,[]),(3,[]),(6,[(3,0,3)]),(7,[(3,0,1)]),(4,[]),(7,[]),(0,[(0,1,3)]),(4,[(0,0,1)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[4,5,7,8,9,10,11,12,13,15,20,21,23,27,31],[0,1,2,3,6,14,16,17,18,19,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n53_QM : List Nat := [1,2,4,8,64,0x4000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 12 12 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w71,w129,w157,w177,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w71,w129,w157,w179,w189],[w105,w129,w144,w157,w179,w189],[w105,w129,w157,w177,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 1) (nx := n53_x4) (hintWords 16 16 [0x32bb22ca7c665001]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 3 = n53_d5.length := by decide +kernel
def n53_d6_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 3) (nx := n53_x5) (hintWords 16 16 [0x1210101810c10140,0x8d20525050588010,0x2993e2898283]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_d6 : List (List Nat) := n53_d6_0
theorem n53_l6 : LevelN true n53_T 6 n53_d6 := n53_l6_0
def n53_x6 := toC16 n53_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len6 : 1 = n53_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 7 :=
  lowSearch n53_B n53_l6 (by decide +kernel)

def n54_T : Nat := 0x2ee000002ee
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n54_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n56_T : Nat := 0xa808a000a808a
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n56_B n24_B n24_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,2,1],true)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[1,3,7,15,17,19],[0,2,4,5,6,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,8,0x80,0x8000,0x20000,0x80000]
def n56_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 1 1 67108863 6 26 67108864 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n60_T : Nat := 0xac0ca000ac0ca
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n60_B n24_B n24_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,2,1],true)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,3)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,3,6,7,14,15,17,19],[0,2,4,5,8,9,10,11,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,8,64,0x80,0x4000,0x8000,0x20000,0x80000]
def n60_QM : List Nat := [1,4,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 2 2 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n62_T : Nat := 0x1a1a1a1a1a1a1a1a
def n62_R : List Nat := [0,1,2]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
def n62_Z : List SliceD := []
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by simp [n62_Z]
def n62_C : List (Nat × List (Nat × Nat × Nat)) := []
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,8,16]
def n62_QM : List Nat := [1,4,32,64,0x80]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 0 0 31 3 5 32 0x421 0x7fff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d1_0 : List (List Nat) := [[w105,w108],[w137,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l1_0 : LevelN true n62_T 1 n62_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n62_cfg (LevelN_nil true n62_T 0) rfl rfl (by decide +kernel)
def n62_d1 : List (List Nat) := n62_d1_0
theorem n62_l1 : LevelN true n62_T 1 n62_d1 := n62_l1_0
def n62_x1 := toC16 n62_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len1 : 2 = n62_d1.length := by decide +kernel
def n62_d2_0 : List (List Nat) := [[w105,w143,w157],[w71,w105,w157],[w105,w111,w157],[w63,w105,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l2_0 : LevelN true n62_T 2 n62_d2_0 :=
  levelStep_fast (nl := 2) (nx := n62_x1) (hintWords 2 64 [2]) n62_cfg n62_l1 n62_len1 rfl (by decide +kernel)
def n62_d2 : List (List Nat) := n62_d2_0
theorem n62_l2 : LevelN true n62_T 2 n62_d2 := n62_l2_0
def n62_x2 := toC16 n62_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len2 : 4 = n62_d2.length := by decide +kernel
def n62_d3_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 4) (nx := n62_x2) (hintWords 4 32 [0xe4]) n62_cfg n62_l2 n62_len2 rfl (by decide +kernel)
def n62_d3 : List (List Nat) := n62_d3_0
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := n62_l3_0
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 1 = n62_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 4 :=
  lowSearch n62_B n62_l3 (by decide +kernel)

def n63_T : Nat := 0x1aa01aa01aa01aa
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n63_B n62_B n62_L (by decide +kernel)
def n63_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,32,0x80,0x100]
def n63_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4600000440]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 1 = n63_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 5 :=
  lowSearch n63_B n63_l4 (by decide +kernel)

def n64_T : Nat := 0xbcbcbcbcbcbcbcbc
def n64_R : List Nat := [0,1,2]
def n64_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,16,32,0x80]
def n64_QM : List Nat := [1,2,64]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 0 7 5 3 8 0x1249 0x7fff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d1_0 : List (List Nat) := [[w74,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l1_0 : LevelN true n64_T 1 n64_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 0) rfl rfl (by decide +kernel)
def n64_d1 : List (List Nat) := n64_d1_0
theorem n64_l1 : LevelN true n64_T 1 n64_d1 := n64_l1_0
def n64_x1 := toC16 n64_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len1 : 1 = n64_d1.length := by decide +kernel
def n64_d2_0 : List (List Nat) := [[w82,w129,w157],[w71,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l2_0 : LevelN true n64_T 2 n64_d2_0 :=
  levelStep_fast (nl := 1) (nx := n64_x1) (hintWords 2 64 [1]) n64_cfg n64_l1 n64_len1 rfl (by decide +kernel)
def n64_d2 : List (List Nat) := n64_d2_0
theorem n64_l2 : LevelN true n64_T 2 n64_d2 := n64_l2_0
def n64_x2 := toC16 n64_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len2 : 2 = n64_d2.length := by decide +kernel
def n64_d3_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 2) (nx := n64_x2) (hintWords 4 32 [0xe4]) n64_cfg n64_l2 n64_len2 rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 :=
  lowSearch n64_B n64_l3 (by decide +kernel)

def n65_T : Nat := 0x2da02da02da02da
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n65_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n65_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n65_B n64_B n64_L (by decide +kernel)
def n65_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0x3333,4,[0,3,2],false),(0xff,4,[1,0,2],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(2,[])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[]],[1,3,4,6,7,9],[0,2,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,8,16,64,0x80,0x200]
def n65_QM : List Nat := [1,4,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d3_0 : List (List Nat) := [[w58,w105,w157,w181],[w40,w58,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n65_cfg (LevelN_nil true n65_T 2) rfl rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 2 = n65_d3.length := by decide +kernel
def n65_d4_0 : List (List Nat) := [[w58,w105,w157,w179],[w88,w105,w129,w157,w179],[w40,w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 2) (nx := n65_x3) (hintWords 8 21 [0x5428501]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 3 = n65_d4.length := by decide +kernel
def n65_d5_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 3) (nx := n65_x4) (hintWords 8 21 [0x12492430c6144209,0x36d9]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 1 = n65_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 6 :=
  lowSearch n65_B n65_l5 (by decide +kernel)

def n66_T : Nat := 0x8bf08bf08bf08bf0
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n66_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n66_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n66_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n66_B n17_B n17_L (by decide +kernel)
def n66_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n66_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d3_0 : List (List Nat) := [[w105,w129,w173,w179],[w65,w105,w129,w179],[w105,w114,w173,w179],[w65,w105,w114,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_0 : LevelN true n66_T 3 n66_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x9898]) n66_cfg (LevelN_nil true n66_T 2) rfl rfl (by decide +kernel)
def n66_d3 : List (List Nat) := n66_d3_0
theorem n66_l3 : LevelN true n66_T 3 n66_d3 := n66_l3_0
def n66_x3 := toC16 n66_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len3 : 4 = n66_d3.length := by decide +kernel
def n66_d4_0 : List (List Nat) := [[w105,w111,w129,w157,w179],[w43,w105,w129,w157,w179],[w105,w114,w129,w157,w179],[w105,w114,w157,w179],[w67,w105,w157,w179],[w105,w129,w144,w157,w179],[w49,w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 4) (nx := n66_x3) (hintWords 16 16 [0xdc11760ba763254,0x1110000]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 7 = n66_d4.length := by decide +kernel
def n66_d5_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_0 : LevelN true n66_T 5 n66_d5_0 :=
  levelStep_fast (nl := 7) (nx := n66_x4) (hintWords 32 12 [0x108421086200042,0x81ac02c0a18821,0x2010bdc0]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5 : List (List Nat) := n66_d5_0
theorem n66_l5 : LevelN true n66_T 5 n66_d5 := n66_l5_0
def n66_x5 := toC16 n66_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len5 : 1 = n66_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 6 :=
  lowSearch n66_B n66_l5 (by decide +kernel)

def n67_T : Nat := 0x2ac5aa002ac5aa
def n67_R : List Nat := [0,1,2,3,4]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,7,23)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xaaaaaaaa,4,[4,3,1,2],true) :=
  mkSlice (w := 1) n67_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s1 : SliceProp true n67_R n67_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n67_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s2 : SliceProp true n67_R n67_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n67_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s3 : SliceProp true n67_R n67_T (0x3030303,4,[0,4,3],false) :=
  mkSlice (w := 0) n67_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s4 : SliceProp true n67_R n67_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n67_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s5 : SliceProp true n67_R n67_T (0xff00ff00,4,[4,0,2,1],true) :=
  mkSlice (w := 8) n67_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s6 : SliceProp true n67_R n67_T (0xffff,6,[1,2,0,3],false) :=
  mkSlice (w := 0) n67_B n66_B n66_L (by decide +kernel)
def n67_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,1,2],true),(0x33333333,5,[0,2,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0x3030303,4,[0,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[4,0,2,1],true),(0xffff,6,[1,2,0,3],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n67_s0
  · exact n67_s1
  · exact n67_s2
  · exact n67_s3
  · exact n67_s4
  · exact n67_s5
  · exact n67_s6
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(6,[(0,2,3)]),(5,[]),(6,[]),(2,[]),(4,[]),(2,[(0,0,2)]),(4,[(1,0,2)]),(6,[(1,2,3)]),(0,[(0,2,3)]),(6,[(0,0,1)]),(2,[(1,0,2)]),(2,[(1,0,2),(3,3,4)]),(6,[(2,2,3)]),(4,[(2,0,2)]),(2,[(2,0,2)]),(6,[(3,2,3)]),(2,[(3,0,2)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[[]],[1,3,5,7,8,10,14,15,17,19,21],[0,2,4,6,9,11,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,8,32,0x80,0x100,0x400,0x4000,0x8000,0x20000,0x80000,0x200000]
def n67_QM : List Nat := [1,4,16,64,0x200,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 20 20 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d4_0 : List (List Nat) := [[w70,w105,w157,w179,w189],[w27,w105,w111,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n67_cfg (LevelN_nil true n67_T 3) rfl rfl (by decide +kernel)
def n67_d4 : List (List Nat) := n67_d4_0
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := n67_l4_0
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 2 = n67_d4.length := by decide +kernel
def n67_d5_0 : List (List Nat) := [[w94,w105,w111,w157,w179,w189],[w105,w111,w157,w179,w183,w189],[w27,w105,w129,w157,w179],[w31,w105,w111,w157,w179,w189],[w77,w105,w111,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5_0 : LevelN true n67_T 5 n67_d5_0 :=
  levelStep_fast (nl := 2) (nx := n67_x4) (hintWords 32 12 [0xa843561c5402c47,0x16b808ee]) n67_cfg n67_l4 n67_len4 rfl (by decide +kernel)
def n67_d5 : List (List Nat) := n67_d5_0
theorem n67_l5 : LevelN true n67_T 5 n67_d5 := n67_l5_0
def n67_x5 := toC16 n67_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len5 : 5 = n67_d5.length := by decide +kernel
def n67_d6_0 : List (List Nat) := [[w94,w105,w129,w157,w179,w189],[w105,w129,w157,w179,w183,w189],[w31,w105,w129,w157,w179,w189],[w77,w105,w129,w157,w179,w189],[w105,w111,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l6_0 : LevelN true n67_T 6 n67_d6_0 :=
  levelStep_fast (nl := 5) (nx := n67_x5) (hintWords 32 12 [0x84473880630084,0x18d140908128c65,0x6d5410842120521,0x8822304c108020,0x5042528424384e1,0x110e4010c419036,0x20424840a479021,0x4c1085e48ddef,0x84a190461104e1,0x11c42000009e081,0x18c63317ad042,0x108400000000002,0x63182108e211c42,12]) n67_cfg n67_l5 n67_len5 rfl (by decide +kernel)
def n67_d6 : List (List Nat) := n67_d6_0
theorem n67_l6 : LevelN true n67_T 6 n67_d6 := n67_l6_0
def n67_x6 := toC16 n67_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len6 : 5 = n67_d6.length := by decide +kernel
def n67_d7_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l7_0 : LevelN true n67_T 7 n67_d7_0 :=
  levelStep_fast (nl := 5) (nx := n67_x6) (hintWords 32 12 [0xbdab411ce2018c0,0x300c200b00294a5,0x388e2388a0280c0,0xa5294e2]) n67_cfg n67_l6 n67_len6 rfl (by decide +kernel)
def n67_d7 : List (List Nat) := n67_d7_0
theorem n67_l7 : LevelN true n67_T 7 n67_d7 := n67_l7_0
def n67_x7 := toC16 n67_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len7 : 1 = n67_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 8 :=
  lowSearch n67_B n67_l7 (by decide +kernel)

def n74_T : Nat := 0x606060606060606
def n74_R : List Nat := [0,1,2]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
def n74_Z : List SliceD := []
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by simp [n74_Z]
def n74_C : List (Nat × List (Nat × Nat × Nat)) := []
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,4]
def n74_QM : List Nat := [1,8,16,32,64,0x80]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 0 0 63 2 6 64 65 0xfff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d1_0 : List (List Nat) := [[w172,w176],[w40,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l1_0 : LevelN true n74_T 1 n74_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n74_cfg (LevelN_nil true n74_T 0) rfl rfl (by decide +kernel)
def n74_d1 : List (List Nat) := n74_d1_0
theorem n74_l1 : LevelN true n74_T 1 n74_d1 := n74_l1_0
def n74_x1 := toC16 n74_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len1 : 2 = n74_d1.length := by decide +kernel
def n74_d2_0 : List (List Nat) := [[w105,w157,w176],[w40,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l2_0 : LevelN true n74_T 2 n74_d2_0 :=
  levelStep_fast (nl := 2) (nx := n74_x1) (hintWords 2 64 [2]) n74_cfg n74_l1 n74_len1 rfl (by decide +kernel)
def n74_d2 : List (List Nat) := n74_d2_0
theorem n74_l2 : LevelN true n74_T 2 n74_d2 := n74_l2_0
def n74_x2 := toC16 n74_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len2 : 2 = n74_d2.length := by decide +kernel
def n74_d3_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 :=
  levelStep_fast (nl := 2) (nx := n74_x2) (hintWords 4 32 [0xc6]) n74_cfg n74_l2 n74_len2 rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len3 : 1 = n74_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 4 :=
  lowSearch n74_B n74_l3 (by decide +kernel)

def n75_T : Nat := 0x25a025a025a025a
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n75_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n75_B n74_B n74_L (by decide +kernel)
def n75_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n75_s0
  · exact n75_s1
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [2,8,16,64,0x200]
def n75_QM : List Nat := [1,4,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d3_0 : List (List Nat) := [[w105,w129,w157,w182],[w79,w105,w129,w157],[w105,w129,w157,w167],[w38,w105,w129,w157],[w40,w75,w129,w179],[w105,w129,w164,w179],[w92,w105,w129,w179],[w129,w157,w168,w179],[w42,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l3_0 : LevelN true n75_T 3 n75_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n75_cfg (LevelN_nil true n75_T 2) rfl rfl (by decide +kernel)
def n75_d3 : List (List Nat) := n75_d3_0
theorem n75_l3 : LevelN true n75_T 3 n75_d3 := n75_l3_0
def n75_x3 := toC16 n75_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len3 : 9 = n75_d3.length := by decide +kernel
def n75_d4_0 : List (List Nat) := [[w88,w105,w129,w157,w179],[w105,w129,w157,w172,w179],[w40,w105,w129,w157,w179],[w75,w105,w129,w157,w179],[w94,w105,w129,w157,w179],[w105,w129,w157,w179,w183],[w31,w105,w129,w157,w179],[w77,w105,w129,w157,w179],[w105,w129,w144,w157,w179],[w105,w129,w157,w179,w187],[w37,w105,w129,w157,w179],[w49,w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 9) (nx := n75_x3) (hintWords 32 12 [0x40017b8016b020,0x10200046200601,0x5280829334a21,0x15a820]) n75_cfg n75_l3 n75_len3 rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 12 = n75_d4.length := by decide +kernel
def n75_d5_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l5_0 : LevelN true n75_T 5 n75_d5_0 :=
  levelStep_fast (nl := 12) (nx := n75_x4) (hintWords 32 12 [0x8c1ee6b00000020,0x200040000272,0x2f6ad000]) n75_cfg n75_l4 n75_len4 rfl (by decide +kernel)
def n75_d5 : List (List Nat) := n75_d5_0
theorem n75_l5 : LevelN true n75_T 5 n75_d5 := n75_l5_0
def n75_x5 := toC16 n75_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len5 : 1 = n75_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 6 :=
  lowSearch n75_B n75_l5 (by decide +kernel)

def n76_T : Nat := 0x1ada1ada1ada1ada
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n76_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n76_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n76_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n76_B n62_B n62_L (by decide +kernel)
def n76_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[(0,0,1)]),(3,[(3,0,1)]),(3,[]),(3,[(0,1,2),(1,0,3)]),(2,[(0,0,2),(2,1,3)]),(2,[]),(2,[(0,0,2)]),(3,[(0,1,2)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x1000]
def n76_QM : List Nat := [1,4,32,0x100,0x400,0x2000,0x4000,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d3_0 : List (List Nat) := [[w129,w137,w157,w179],[w62,w129,w157,w179],[w111,w137,w157,w179],[w62,w111,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xd75]) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len3 : 4 = n76_d3.length := by decide +kernel
def n76_d4_0 : List (List Nat) := [[w82,w105,w129,w157,w179],[w71,w105,w129,w157,w179],[w88,w105,w129,w157,w179],[w75,w105,w129,w157,w179],[w105,w111,w129,w157,w179],[w105,w111,w157,w179],[w63,w105,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 4) (nx := n76_x3) (hintWords 16 16 [0x9811dc98147ba32,0x11010]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4 : List (List Nat) := n76_d4_0
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := n76_l4_0
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 7 = n76_d4.length := by decide +kernel
def n76_d5_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 7) (nx := n76_x4) (hintWords 32 12 [0x210846800c5842a,0x908139201005ee,0x4200e4]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := n76_d5_0
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := n76_l5_0
def n76_x5 := toC16 n76_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len5 : 1 = n76_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 6 :=
  lowSearch n76_B n76_l5 (by decide +kernel)

def n77_T : Nat := 0xabccabccabccabcc
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n77_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s1 : SliceProp true n77_R n77_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n77_B n7_B n7_L (by decide +kernel)
def n77_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n77_s0
  · exact n77_s1
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n77_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n77_cfg (LevelN_nil true n77_T 3) rfl rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 1 = n77_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 5 :=
  lowSearch n77_B n77_l4 (by decide +kernel)

def n78_T : Nat := 0x1a001a001a001a
def n78_R : List Nat := [0,1,2,3]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n78_B n74_B n74_L (by decide +kernel)
def n78_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n78_s0
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,16]
def n78_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_0 : LevelN true n78_T 4 n78_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n78_cfg (LevelN_nil true n78_T 3) rfl rfl (by decide +kernel)
def n78_d4 : List (List Nat) := n78_d4_0
theorem n78_l4 : LevelN true n78_T 4 n78_d4 := n78_l4_0
def n78_x4 := toC16 n78_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len4 : 1 = n78_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 5 :=
  lowSearch n78_B n78_l4 (by decide +kernel)

def n79_T : Nat := 0x1acada001acada
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0x55555555,4,[2,1,3,4],false) :=
  mkSlice (w := 0) n79_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0xaaaaaaaa,4,[4,2,3,1],true) :=
  mkSlice (w := 1) n79_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s2 : SliceProp true n79_R n79_T (0x33333333,6,[0,4,2,3],false) :=
  mkSlice (w := 0) n79_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s3 : SliceProp true n79_R n79_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n79_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s4 : SliceProp true n79_R n79_T (0xf0f0f0f0,4,[4,0,3,1],true) :=
  mkSlice (w := 4) n79_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s5 : SliceProp true n79_R n79_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n79_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s6 : SliceProp true n79_R n79_T (0xff00ff00,4,[1,0,2,4],false) :=
  mkSlice (w := 8) n79_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s7 : SliceProp true n79_R n79_T (0xffff,5,[1,0,3,2],false) :=
  mkSlice (w := 0) n79_B n77_B n77_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s8 : SliceProp true n79_R n79_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n79_B n78_B n78_L (by decide +kernel)
def n79_Z : List SliceD := [(0x55555555,4,[2,1,3,4],false),(0xaaaaaaaa,4,[4,2,3,1],true),(0x33333333,6,[0,4,2,3],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[4,0,3,1],true),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,4,[1,0,2,4],false),(0xffff,5,[1,0,3,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n79_s0
  · exact n79_s1
  · exact n79_s2
  · exact n79_s3
  · exact n79_s4
  · exact n79_s5
  · exact n79_s6
  · exact n79_s7
  · exact n79_s8
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(0,[]),(1,[]),(5,[(0,1,2)]),(5,[(3,1,2)]),(5,[]),(6,[]),(8,[]),(2,[]),(4,[(1,1,2)]),(2,[(0,0,2),(1,3,4)]),(7,[]),(2,[(0,0,2)]),(2,[(1,0,2)]),(5,[(1,0,2)]),(2,[(2,0,2)]),(5,[(2,0,2)]),(2,[(3,0,2)]),(8,[(3,1,2)]),(8,[(0,1,2)]),(5,[(3,1,2),(1,3,4)]),(7,[(3,0,3)]),(7,[(0,0,3)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[[]],[1,3,4,6,7,9,11,14,15,17,19,20],[0,2,5,8,10,12,13,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x4000,0x8000,0x20000,0x80000,0x100000]
def n79_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x2000,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 24 24 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d3_0 : List (List Nat) := [[w33,w105,w157,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l3_0 : LevelN true n79_T 3 n79_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n79_cfg (LevelN_nil true n79_T 2) rfl rfl (by decide +kernel)
def n79_d3 : List (List Nat) := n79_d3_0
theorem n79_l3 : LevelN true n79_T 3 n79_d3 := n79_l3_0
def n79_x3 := toC16 n79_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len3 : 1 = n79_d3.length := by decide +kernel
def n79_d4_0 : List (List Nat) := [[w63,w105,w157,w182,w189],[w105,w109,w157,w179,w192],[w33,w63,w105,w157,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 1) (nx := n79_x3) (hintWords 32 12 [0x318]) n79_cfg n79_l3 n79_len3 rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 3 = n79_d4.length := by decide +kernel
def n79_d5_0 : List (List Nat) := [[w105,w129,w157,w182,w189],[w63,w88,w105,w157,w179,w189],[w66,w105,w157,w179,w189],[w38,w105,w129,w157,w189],[w105,w131,w157,w179,w189],[w63,w75,w105,w157,w179,w189],[w63,w105,w109,w157,w179,w189],[w63,w86,w105,w157,w179,w189],[w63,w105,w157,w179,w192],[w63,w105,w133,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 :=
  levelStep_fast (nl := 3) (nx := n79_x4) (hintWords 32 12 [0x8000004b8c2c4a,0x86b40873a2e421,0x5c330ce73]) n79_cfg n79_l4 n79_len4 rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len5 : 10 = n79_d5.length := by decide +kernel
def n79_d6_0 : List (List Nat) := [[w88,w105,w129,w157,w179,w189],[w105,w129,w157,w172,w179,w189],[w40,w105,w129,w157,w179,w189],[w75,w105,w129,w157,w179,w189],[w63,w105,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 :=
  levelStep_fast (nl := 10) (nx := n79_x5) (hintWords 64 10 [0x820c2242042082,0x302202186082607,0x238364d082002,0xc90003c30c30c2,0x1830826830430c9,0xcc3030db1c30c6,0x7010820820c8203,0x1821c20c2249082,0x2082090302202,0x2430430c3000091,0x3032031831c3082,0x7c17817520020c2,0x813045045044249,0x14515d000661581,0x5801401564d3585,0x164d35804c0]) n79_cfg n79_l5 n79_len5 rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
def n79_x6 := toC16 n79_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len6 : 5 = n79_d6.length := by decide +kernel
def n79_d7_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l7_0 : LevelN true n79_T 7 n79_d7_0 :=
  levelStep_fast (nl := 5) (nx := n79_x6) (hintWords 32 12 [0x318c6deb384a529,0x31b894a5296210c,0x430c631988430c6,0x18843188]) n79_cfg n79_l6 n79_len6 rfl (by decide +kernel)
def n79_d7 : List (List Nat) := n79_d7_0
theorem n79_l7 : LevelN true n79_T 7 n79_d7 := n79_l7_0
def n79_x7 := toC16 n79_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len7 : 1 = n79_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 8 :=
  lowSearch n79_B n79_l7 (by decide +kernel)

def n81_T : Nat := 0x2c2c2c2c2c2c2c2c
def n81_R : List Nat := [0,1,2]
def n81_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
def n81_Z : List SliceD := []
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by simp [n81_Z]
def n81_C : List (Nat × List (Nat × Nat × Nat)) := []
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [4,8,32]
def n81_QM : List Nat := [1,2,16,64,0x80]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 0 0 31 3 5 32 0x421 0x7fff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d1_0 : List (List Nat) := [[w129,w135],[w134,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l1_0 : LevelN true n81_T 1 n81_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n81_cfg (LevelN_nil true n81_T 0) rfl rfl (by decide +kernel)
def n81_d1 : List (List Nat) := n81_d1_0
theorem n81_l1 : LevelN true n81_T 1 n81_d1 := n81_l1_0
def n81_x1 := toC16 n81_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len1 : 2 = n81_d1.length := by decide +kernel
def n81_d2_0 : List (List Nat) := [[w129,w143,w157],[w58,w129,w157],[w88,w129,w157],[w75,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l2_0 : LevelN true n81_T 2 n81_d2_0 :=
  levelStep_fast (nl := 2) (nx := n81_x1) (hintWords 2 64 [2]) n81_cfg n81_l1 n81_len1 rfl (by decide +kernel)
def n81_d2 : List (List Nat) := n81_d2_0
theorem n81_l2 : LevelN true n81_T 2 n81_d2 := n81_l2_0
def n81_x2 := toC16 n81_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len2 : 4 = n81_d2.length := by decide +kernel
def n81_d3_0 : List (List Nat) := [[w105,w129,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l3_0 : LevelN true n81_T 3 n81_d3_0 :=
  levelStep_fast (nl := 4) (nx := n81_x2) (hintWords 4 32 [0xe4]) n81_cfg n81_l2 n81_len2 rfl (by decide +kernel)
def n81_d3 : List (List Nat) := n81_d3_0
theorem n81_l3 : LevelN true n81_T 3 n81_d3 := n81_l3_0
def n81_x3 := toC16 n81_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len3 : 1 = n81_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 4 :=
  lowSearch n81_B n81_l3 (by decide +kernel)

def n96_T : Nat := 0xacf0acf0acf0acf0
def n96_R : List Nat := [0,1,2,3]
def n96_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n96_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s1 : SliceProp true n96_R n96_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n96_B n7_B n7_L (by decide +kernel)
def n96_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n96_s0
  · exact n96_s1
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n96_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_0 : LevelN true n96_T 4 n96_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n96_cfg (LevelN_nil true n96_T 3) rfl rfl (by decide +kernel)
def n96_d4 : List (List Nat) := n96_d4_0
theorem n96_l4 : LevelN true n96_T 4 n96_d4 := n96_l4_0
def n96_x4 := toC16 n96_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len4 : 1 = n96_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 5 :=
  lowSearch n96_B n96_l4 (by decide +kernel)

def n97_T : Nat := 0xaef0aef0aef0aef0
def n97_R : List Nat := [0,1,2,3]
def n97_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n97_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n97_B n64_B n64_L (by decide +kernel)
def n97_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n97_s0
  · exact n97_s1
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,2)]),(1,[(3,0,2)])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n97_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d4_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l4_0 : LevelN true n97_T 4 n97_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n97_cfg (LevelN_nil true n97_T 3) rfl rfl (by decide +kernel)
def n97_d4 : List (List Nat) := n97_d4_0
theorem n97_l4 : LevelN true n97_T 4 n97_d4 := n97_l4_0
def n97_x4 := toC16 n97_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len4 : 1 = n97_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 5 :=
  lowSearch n97_B n97_l4 (by decide +kernel)

def n98_T : Nat := 0x9bd09bd09bd09bd0
def n98_R : List Nat := [0,1,2,3]
def n98_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_B : baseOK n98_T n98_R n98_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s0 : SliceProp true n98_R n98_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n98_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s1 : SliceProp true n98_R n98_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n98_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s2 : SliceProp true n98_R n98_T (0x3333,3,[3,2,0],false) :=
  mkSlice (w := 0) n98_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s3 : SliceProp true n98_R n98_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n98_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s4 : SliceProp true n98_R n98_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n98_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s5 : SliceProp true n98_R n98_T (0xff00,4,[2,1,0],true) :=
  mkSlice (w := 8) n98_B n81_B n81_L (by decide +kernel)
def n98_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0xaaaa,3,[1,3,2],false),(0x3333,3,[3,2,0],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[3,0,1],true),(0xff00,4,[2,1,0],true)]
theorem n98_Z_ok : ∀ s ∈ n98_Z, SliceProp true n98_R n98_T s := by
  simp only [n98_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n98_s0
  · exact n98_s1
  · exact n98_s2
  · exact n98_s3
  · exact n98_s4
  · exact n98_s5
def n98_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(0,0,2)]),(5,[(0,0,2)]),(4,[(2,0,1)]),(5,[(2,0,1)])]
def n98_t : Tabs := (n98_C.map (mkCut true n98_Z),[],[[],[0,2]],[4,6,7,8,9,11,12,15],[0,1,2,3,5,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_tp : TabsP true n98_R n98_T n98_t :=
  mkTabsP (cutsGood n98_Z_ok (by decide +kernel)) (by decide +kernel)
def n98_PM : List Nat := [16,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def n98_QM : List Nat := [1,2,4,8,32,0x400,0x2000,0x4000]
def n98_C16 := toC16 n98_t.cuts
def n98_K16 := toC16 (n98_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_cfg : DagCfg true n98_R n98_T n98_E n98_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n98_PM n98_QM n98_C16 n98_K16 := mkDagCfg n98_B n98_tp (by decide +kernel)
def n98_d3_0 : List (List Nat) := [[w58,w110,w157,w179],[w57,w105,w129,w179],[w65,w105,w129,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l3_0 : LevelN true n98_T 3 n98_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n98_cfg (LevelN_nil true n98_T 2) rfl rfl (by decide +kernel)
def n98_d3 : List (List Nat) := n98_d3_0
theorem n98_l3 : LevelN true n98_T 3 n98_d3 := n98_l3_0
def n98_x3 := toC16 n98_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len3 : 3 = n98_d3.length := by decide +kernel
def n98_d4_0 : List (List Nat) := [[w80,w105,w129,w157,w179],[w67,w82,w105,w157,w179],[w94,w129,w143,w157,w179],[w105,w129,w135,w157,w179],[w105,w110,w129,w157,w179],[w105,w108,w129,w157,w179],[w58,w71,w157,w179],[w58,w77,w129,w157,w179],[w58,w105,w114,w157,w179],[w65,w105,w129,w157,w179],[w65,w105,w129,w179],[w63,w105,w114,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l4_0 : LevelN true n98_T 4 n98_d4_0 :=
  levelStep_fast (nl := 3) (nx := n98_x3) (hintWords 16 16 [0x5c66311a1d010e5a,0x64]) n98_cfg n98_l3 n98_len3 rfl (by decide +kernel)
def n98_d4_1 : List (List Nat) := [[w105,w107,w129,w157,w179],[w67,w105,w111,w157,w179],[w69,w105,w129,w157,w179],[w92,w105,w129,w157,w179],[w92,w105,w129,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l4_1 : LevelN true n98_T 4 n98_d4_1 :=
  levelStep_fast (nl := 3) (nx := n98_x3) (hintWords 16 16 [0xf880]) n98_cfg n98_l3 n98_len3 rfl (by decide +kernel)
def n98_d4 : List (List Nat) := (n98_d4_0 ++ n98_d4_1)
theorem n98_l4 : LevelN true n98_T 4 n98_d4 := (LevelN_append n98_l4_0 n98_l4_1)
def n98_x4 := toC16 n98_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len4 : 17 = n98_d4.length := by decide +kernel
def n98_d5_0 : List (List Nat) := [[w82,w105,w129,w157,w179],[w105,w129,w143,w157,w179],[w58,w105,w129,w157,w179],[w88,w105,w129,w157,w179],[w67,w105,w129,w157,w179],[w94,w105,w129,w157,w179],[w63,w105,w129,w157,w179],[w105,w129,w144,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l5_0 : LevelN true n98_T 5 n98_d5_0 :=
  levelStep_fast (nl := 17) (nx := n98_x4) (hintWords 64 10 [0x140280100040000,0x2c27000000806c0,0x4c041040080,0x4505e04404d0dd,0x1407c0100040000,0x491010080000800,0x1002003000003,0x23025900005140,0x41007126000004,0x2c20a70c40c30c0,0x50830835c3,0x301029004002003,0x41000005028000,0xc51430c20830c0,0x5440830a20eba83,0x83081001009103,0x4144104104143]) n98_cfg n98_l4 n98_len4 rfl (by decide +kernel)
def n98_d5 : List (List Nat) := n98_d5_0
theorem n98_l5 : LevelN true n98_T 5 n98_d5 := n98_l5_0
def n98_x5 := toC16 n98_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len5 : 8 = n98_d5.length := by decide +kernel
def n98_d6_0 : List (List Nat) := [[w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l6_0 : LevelN true n98_T 6 n98_d6_0 :=
  levelStep_fast (nl := 8) (nx := n98_x5) (hintWords 32 12 [0xc14afb108da316a,0x21491714b581097]) n98_cfg n98_l5 n98_len5 rfl (by decide +kernel)
def n98_d6 : List (List Nat) := n98_d6_0
theorem n98_l6 : LevelN true n98_T 6 n98_d6 := n98_l6_0
def n98_x6 := toC16 n98_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len6 : 1 = n98_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_L : LowN true n98_R n98_T 7 :=
  lowSearch n98_B n98_l6 (by decide +kernel)

def n99_T : Nat := 0x2ee42e002ee42e
def n99_R : List Nat := [0,1,2,3,4]
def n99_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_B : baseOK n99_T n99_R n99_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s0 : SliceProp true n99_R n99_T (0xaaaaaaaa,5,[4,1,3,2],true) :=
  mkSlice (w := 1) n99_B n96_B n96_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s1 : SliceProp true n99_R n99_T (0xcccccccc,5,[4,0,2,3],true) :=
  mkSlice (w := 2) n99_B n97_B n97_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s2 : SliceProp true n99_R n99_T (0xf0f0f0f0,5,[0,3,1,4],false) :=
  mkSlice (w := 4) n99_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s3 : SliceProp true n99_R n99_T (0xffff,7,[2,3,1,0],false) :=
  mkSlice (w := 0) n99_B n98_B n98_L (by decide +kernel)
def n99_Z : List SliceD := [(0xaaaaaaaa,5,[4,1,3,2],true),(0xcccccccc,5,[4,0,2,3],true),(0xf0f0f0f0,5,[0,3,1,4],false),(0xffff,7,[2,3,1,0],false)]
theorem n99_Z_ok : ∀ s ∈ n99_Z, SliceProp true n99_R n99_T s := by
  simp only [n99_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n99_s0
  · exact n99_s1
  · exact n99_s2
  · exact n99_s3
def n99_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(0,2,3)]),(3,[(0,0,3)]),(2,[]),(3,[(0,1,3)]),(3,[(3,1,3)]),(3,[(0,0,2)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(3,[(0,0,1)]),(3,[(2,0,1)])]
def n99_t : Tabs := (n99_C.map (mkCut true n99_Z),[],[],[1,2,3,5,10,13,14,15,17,18,19,21],[0,4,6,7,8,9,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_tp : TabsP true n99_R n99_T n99_t :=
  mkTabsP (cutsGood n99_Z_ok (by decide +kernel)) (by decide +kernel)
def n99_PM : List Nat := [2,4,8,32,0x400,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n99_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x800,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n99_C16 := toC16 n99_t.cuts
def n99_K16 := toC16 (n99_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_cfg : DagCfg true n99_R n99_T n99_E n99_t 13 13 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n99_PM n99_QM n99_C16 n99_K16 := mkDagCfg n99_B n99_tp (by decide +kernel)
def n99_d7_0 : List (List Nat) := [[w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l7_0 : LevelN true n99_T 7 n99_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x202070605040103,0x5c5b12121a191518,0x2222225252]) n99_cfg (LevelN_nil true n99_T 6) rfl rfl (by decide +kernel)
def n99_d7 : List (List Nat) := n99_d7_0
theorem n99_l7 : LevelN true n99_T 7 n99_d7 := n99_l7_0
def n99_x7 := toC16 n99_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_len7 : 1 = n99_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_L : LowN true n99_R n99_T 8 :=
  lowSearch n99_B n99_l7 (by decide +kernel)

def n103_T : Nat := 0xe004ee2ee024e
def n103_R : List Nat := [0,1,2,3,4,5]
def n103_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,5,21),(5,9,41)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0x5555555555555555,5,[1,2,4,3,5],false) :=
  mkSlice (w := 0) n103_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0xaaaaaaaaaaaaaaaa,6,[5,3,1,2,4],true) :=
  mkSlice (w := 1) n103_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s2 : SliceProp true n103_R n103_T (0xcccccccccccccccc,6,[5,3,0,2,4],true) :=
  mkSlice (w := 2) n103_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s3 : SliceProp true n103_R n103_T (0xf0f00000f0f,4,[0,1,5,3],false) :=
  mkSlice (w := 0) n103_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s4 : SliceProp true n103_R n103_T (0xff00ff00ff00ff,6,[1,4,0,5,2],false) :=
  mkSlice (w := 0) n103_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s5 : SliceProp true n103_R n103_T (0xff00ff00ff00ff00,6,[4,2,0,1,5],false) :=
  mkSlice (w := 8) n103_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s6 : SliceProp true n103_R n103_T (0xffff0000ffff,6,[0,1,5,2,3],false) :=
  mkSlice (w := 0) n103_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s7 : SliceProp true n103_R n103_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) :=
  mkSlice (w := 16) n103_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s8 : SliceProp true n103_R n103_T (0xffffffff,7,[4,2,0,1,3],false) :=
  mkSlice (w := 0) n103_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s9 : SliceProp true n103_R n103_T (0xffffffff00000000,5,[1,0,4,2,3],false) :=
  mkSlice (w := 32) n103_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s10 : SliceProp true n103_R n103_T (0x9999999999999999,5,[0,4,2,3,5],false) :=
  mkEqSlice (src := 0) (dst := 1) n103_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s11 : SliceProp true n103_R n103_T (0x2222222222222222,4,[5,2,3,4],true) :=
  mkSlice (w := 1) n103_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s12 : SliceProp true n103_R n103_T (0x4444444444444444,4,[5,3,2,4],true) :=
  mkSlice (w := 2) n103_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s13 : SliceProp true n103_R n103_T (0x8888888888888888,4,[5,3,2,4],true) :=
  mkSlice (w := 3) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s14 : SliceProp true n103_R n103_T (0xa5a5a5a5a5a5a5a5,5,[1,4,0,3,5],false) :=
  mkEqSlice (src := 0) (dst := 2) n103_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s15 : SliceProp true n103_R n103_T (0x5050505050505050,4,[1,4,3,5],false) :=
  mkSlice (w := 4) n103_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s16 : SliceProp true n103_R n103_T (0xaa55aa55aa55aa55,8,[1,4,2,0,5],false) :=
  mkEqSlice (src := 0) (dst := 3) n103_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s17 : SliceProp true n103_R n103_T (0xaa00aa00aa00aa00,4,[5,1,2,4],true) :=
  mkSlice (w := 9) n103_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s18 : SliceProp true n103_R n103_T (0x5555000055550000,4,[1,2,3,5],false) :=
  mkSlice (w := 16) n103_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s19 : SliceProp true n103_R n103_T (0xaaaa0000aaaa0000,4,[5,3,1,2],true) :=
  mkSlice (w := 17) n103_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s20 : SliceProp true n103_R n103_T (0xaaaaaaaa,4,[1,3,2,4],true) :=
  mkSlice (w := 1) n103_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s21 : SliceProp true n103_R n103_T (0xc3c3c3c3c3c3c3c3,8,[0,4,1,3,5],false) :=
  mkEqSlice (src := 1) (dst := 2) n103_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s22 : SliceProp true n103_R n103_T (0xc0c0c0c0c0c0c0c0,4,[5,0,3,4],true) :=
  mkSlice (w := 6) n103_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s23 : SliceProp true n103_R n103_T (0xcc00cc00cc00cc,4,[2,5,0,4],true) :=
  mkSlice (w := 2) n103_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s24 : SliceProp true n103_R n103_T (0x4444000044440000,3,[5,3,2],true) :=
  mkSlice (w := 18) n103_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s25 : SliceProp true n103_R n103_T (0xcccccccc,4,[3,0,2,4],true) :=
  mkSlice (w := 2) n103_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s26 : SliceProp true n103_R n103_T (0xf000f000f000f0,5,[1,4,0,5],false) :=
  mkSlice (w := 4) n103_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s27 : SliceProp true n103_R n103_T (0xf0f00f0ff0f00f0f,6,[0,1,2,3,5],false) :=
  mkEqSlice (src := 2) (dst := 4) n103_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s28 : SliceProp true n103_R n103_T (0xf0f00000f0f0000,4,[0,1,5,3],false) :=
  mkSlice (w := 16) n103_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s29 : SliceProp true n103_R n103_T (0xf0f0f0f00f0f0f0f,6,[1,0,4,3,2],false) :=
  mkEqSlice (src := 2) (dst := 5) n103_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s30 : SliceProp true n103_R n103_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n103_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s31 : SliceProp true n103_R n103_T (0xf0f0f0f0,4,[4,1,0,3],false) :=
  mkSlice (w := 4) n103_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s32 : SliceProp true n103_R n103_T (0xff0000ffff0000ff,8,[1,0,2,3,5],false) :=
  mkEqSlice (src := 3) (dst := 4) n103_B n99_B n99_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s33 : SliceProp true n103_R n103_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n103_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s34 : SliceProp true n103_R n103_T (0xff000000ff000000,4,[2,0,1,5],false) :=
  mkSlice (w := 24) n103_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s35 : SliceProp true n103_R n103_T (0xff00ff,4,[4,1,0,2],false) :=
  mkSlice (w := 0) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s36 : SliceProp true n103_R n103_T (0xff00ff00,5,[4,2,0,1],false) :=
  mkSlice (w := 8) n103_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s37 : SliceProp true n103_R n103_T (0xff00ff00000000,4,[1,0,4,2],false) :=
  mkSlice (w := 32) n103_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s38 : SliceProp true n103_R n103_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n103_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s39 : SliceProp true n103_R n103_T (0xffff0000,4,[2,0,1,3],false) :=
  mkSlice (w := 16) n103_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s40 : SliceProp true n103_R n103_T (0xffff00000000,4,[1,0,2,3],false) :=
  mkSlice (w := 32) n103_B n49_B n49_L (by decide +kernel)
def n103_Z : List SliceD := [(0x5555555555555555,5,[1,2,4,3,5],false),(0xaaaaaaaaaaaaaaaa,6,[5,3,1,2,4],true),(0xcccccccccccccccc,6,[5,3,0,2,4],true),(0xf0f00000f0f,4,[0,1,5,3],false),(0xff00ff00ff00ff,6,[1,4,0,5,2],false),(0xff00ff00ff00ff00,6,[4,2,0,1,5],false),(0xffff0000ffff,6,[0,1,5,2,3],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xffffffff,7,[4,2,0,1,3],false),(0xffffffff00000000,5,[1,0,4,2,3],false),(0x9999999999999999,5,[0,4,2,3,5],false),(0x2222222222222222,4,[5,2,3,4],true),(0x4444444444444444,4,[5,3,2,4],true),(0x8888888888888888,4,[5,3,2,4],true),(0xa5a5a5a5a5a5a5a5,5,[1,4,0,3,5],false),(0x5050505050505050,4,[1,4,3,5],false),(0xaa55aa55aa55aa55,8,[1,4,2,0,5],false),(0xaa00aa00aa00aa00,4,[5,1,2,4],true),(0x5555000055550000,4,[1,2,3,5],false),(0xaaaa0000aaaa0000,4,[5,3,1,2],true),(0xaaaaaaaa,4,[1,3,2,4],true),(0xc3c3c3c3c3c3c3c3,8,[0,4,1,3,5],false),(0xc0c0c0c0c0c0c0c0,4,[5,0,3,4],true),(0xcc00cc00cc00cc,4,[2,5,0,4],true),(0x4444000044440000,3,[5,3,2],true),(0xcccccccc,4,[3,0,2,4],true),(0xf000f000f000f0,5,[1,4,0,5],false),(0xf0f00f0ff0f00f0f,6,[0,1,2,3,5],false),(0xf0f00000f0f0000,4,[0,1,5,3],false),(0xf0f0f0f00f0f0f0f,6,[1,0,4,3,2],false),(0xf0f,3,[0,1,3],false),(0xf0f0f0f0,4,[4,1,0,3],false),(0xff0000ffff0000ff,8,[1,0,2,3,5],false),(0xff,3,[1,0,2],false),(0xff000000ff000000,4,[2,0,1,5],false),(0xff00ff,4,[4,1,0,2],false),(0xff00ff00,5,[4,2,0,1],false),(0xff00ff00000000,4,[1,0,4,2],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,4,[2,0,1,3],false),(0xffff00000000,4,[1,0,2,3],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n103_s0
  · exact n103_s1
  · exact n103_s2
  · exact n103_s3
  · exact n103_s4
  · exact n103_s5
  · exact n103_s6
  · exact n103_s7
  · exact n103_s8
  · exact n103_s9
  · exact n103_s10
  · exact n103_s11
  · exact n103_s12
  · exact n103_s13
  · exact n103_s14
  · exact n103_s15
  · exact n103_s16
  · exact n103_s17
  · exact n103_s18
  · exact n103_s19
  · exact n103_s20
  · exact n103_s21
  · exact n103_s22
  · exact n103_s23
  · exact n103_s24
  · exact n103_s25
  · exact n103_s26
  · exact n103_s27
  · exact n103_s28
  · exact n103_s29
  · exact n103_s30
  · exact n103_s31
  · exact n103_s32
  · exact n103_s33
  · exact n103_s34
  · exact n103_s35
  · exact n103_s36
  · exact n103_s37
  · exact n103_s38
  · exact n103_s39
  · exact n103_s40
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(11,[]),(9,[]),(12,[]),(15,[]),(6,[]),(7,[]),(17,[]),(18,[]),(20,[]),(13,[]),(1,[]),(2,[]),(21,[(3,0,2)]),(5,[]),(23,[]),(4,[]),(0,[(0,1,2)]),(12,[(0,2,3)]),(26,[]),(38,[]),(8,[]),(21,[]),(22,[]),(1,[(0,3,4)]),(33,[]),(40,[]),(30,[]),(5,[(0,0,1)]),(24,[]),(34,[]),(39,[]),(19,[]),(4,[(3,1,4)]),(8,[(3,0,1)]),(8,[(0,2,3)]),(28,[]),(32,[(0,0,1)]),(16,[(1,0,3)]),(26,[(1,0,2)]),(36,[(1,2,3)]),(21,[(1,0,2)]),(5,[(1,3,4)]),(20,[(0,0,1)]),(5,[(2,3,4)]),(36,[]),(36,[(0,0,1)]),(36,[(3,0,1)]),(31,[]),(16,[]),(21,[(3,1,2)]),(21,[(0,1,2)]),(37,[]),(16,[(1,0,3),(3,4,5)]),(16,[(1,0,3),(0,1,2)]),(5,[(2,2,3)]),(16,[(3,0,3)]),(14,[]),(10,[]),(32,[(3,0,1)]),(25,[]),(4,[(2,0,2)]),(26,[(2,0,2)]),(1,[(2,1,3)]),(35,[]),(21,[(0,0,2)]),(16,[(0,1,2)]),(6,[(2,0,3)]),(16,[(3,1,2)]),(21,[(1,3,4)]),(38,[(2,0,2)]),(22,[(1,1,2)]),(13,[(3,0,3)]),(5,[(2,0,4)]),(26,[(2,1,3)]),(16,[(0,0,2)]),(16,[(0,0,3)]),(8,[(0,3,4)]),(8,[(2,3,4)]),(38,[(2,1,3)]),(8,[(3,0,1),(2,3,4)]),(32,[]),(21,[(3,1,2),(1,4,5)]),(32,[(2,2,3),(1,4,5)]),(32,[(2,2,3)]),(27,[]),(26,[(0,1,3)]),(29,[]),(21,[(1,1,4)]),(21,[(2,1,4),(2,2,5)]),(21,[(2,1,4)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[[]],[1,2,3,6,9,17,18,19,21,22,23,25,29,30,31,33,34,35,38,49,50,51],[0,4,5,7,8,10,11,12,13,14,15,16,20,24,26,27,28,32,36,37,39,40,41,42,43,44,45,46,47,48,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [2,4,8,64,0x200,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x20000000,0x40000000,0x80000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x2000000000000,0x4000000000000,0x8000000000000]
def n103_QM : List Nat := [1,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x100000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 92 92 4398046511103 22 42 4398046511104 0x40000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d4_0 : List (List Nat) := [[w5,w48,w88,w179,w197],[w88,w143,w147,w179,w202],[w48,w88,w129,w185,w197],[w48,w52,w88,w129,w197],[w46,w48,w88,w129,w197],[w30,w48,w88,w129,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len4 : 6 = n103_d4.length := by decide +kernel
def n103_d5_0 : List (List Nat) := [[w5,w88,w143,w147,w179,w197],[w44,w88,w143,w147,w179,w197],[w48,w88,w129,w147,w179,w197],[w48,w88,w129,w179,w197],[w88,w129,w143,w147,w185,w197],[w52,w88,w129,w143,w147,w197],[w5,w48,w105,w157,w179,w197],[w105,w129,w147,w157,w159,w197],[w7,w31,w129,w147,w157,w179],[w41,w44,w143,w157,w179,w197],[w105,w143,w147,w157,w179,w202],[w48,w105,w129,w157,w185,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_0 : LevelN true n103_T 5 n103_d5_0 :=
  levelStep_fast (nl := 6) (nx := n103_x4) (hintWords 128 9 [0x13264f0e0bf7aedc,0x5d3602e5fbd70993,94]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5_1 : List (List Nat) := [[w48,w52,w105,w129,w157,w197],[w46,w48,w105,w129,w157,w197],[w30,w48,w105,w129,w157,w197],[w105,w129,w136,w147,w157,w197],[w88,w129,w147,w162,w179,w197],[w58,w129,w147,w150,w179,w197],[w58,w88,w129,w147,w185,w197],[w52,w58,w88,w129,w147,w197],[w58,w129,w146,w147,w179,w197],[w58,w129,w150,w186,w189,w197],[w50,w58,w129,w150,w189,w197],[w15,w58,w129,w150,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_1 : LevelN true n103_T 5 n103_d5_1 :=
  levelStep_fast (nl := 6) (nx := n103_x4) (hintWords 128 9 [0x18705f]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5_2 : List (List Nat) := [[w71,w105,w147,w157,w179,w202],[w105,w138,w147,w179,w182,w197],[w105,w138,w147,w182,w197],[w88,w105,w129,w147,w179,w202],[w13,w88,w105,w129,w147,w179],[w13,w88,w105,w129,w147,w185],[w40,w105,w129,w147,w179,w202],[w13,w40,w105,w129,w147,w185],[w12,w15,w105,w129,w150,w179],[w129,w141,w157,w179,w200],[w24,w105,w129,w157,w179,w200],[w129,w142,w157,w179,w197,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_2 : LevelN true n103_T 5 n103_d5_2 :=
  levelStep_fast (nl := 6) (nx := n103_x4) (hintWords 128 9 [0x5d00009802400913,0x3678f00]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5_3 : List (List Nat) := [[w129,w142,w157,w179,w200],[w105,w115,w129,w157,w179,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_3 : LevelN true n103_T 5 n103_d5_3 :=
  levelStep_fast (nl := 6) (nx := n103_x4) (hintWords 32 12 [0xf7bde]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5 : List (List Nat) := ((n103_d5_0 ++ n103_d5_1) ++ (n103_d5_2 ++ n103_d5_3))
theorem n103_l5 : LevelN true n103_T 5 n103_d5 := (LevelN_append (LevelN_append n103_l5_0 n103_l5_1) (LevelN_append n103_l5_2 n103_l5_3))
def n103_x5 := toC16 n103_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len5 : 38 = n103_d5.length := by decide +kernel
def n103_d6_0 : List (List Nat) := [[w88,w105,w129,w147,w179,w197],[w23,w105,w129,w157,w179,w197,w208],[w52,w82,w105,w129,w157,w189,w197],[w105,w129,w147,w157,w166,w179,w197],[w82,w105,w129,w147,w157,w185,w197],[w52,w82,w105,w129,w147,w157,w197],[w74,w143,w157,w179,w189,w197],[w5,w88,w143,w157,w179,w189,w197],[w88,w129,w143,w147,w179,w197],[w129,w143,w149,w157,w179,w189,w197],[w20,w114,w143,w157,w179,w189,w197],[w5,w20,w143,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_0 : LevelN true n103_T 6 n103_d6_0 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x1324489002448912,0x204040800048012,0x2930601020408102,0x13264cc93264c9dc,0x13b84c9a8ba4c912,0x60264c993bf78993,0xf61]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_1 : List (List Nat) := [[w20,w129,w143,w147,w157,w179,w197],[w61,w143,w157,w179,w189,w197],[w105,w143,w157,w179,w189,w197,w213],[w5,w105,w143,w147,w157,w179,w197],[w5,w23,w105,w143,w157,w179,w197],[w15,w47,w105,w129,w179,w189,w197],[w36,w105,w129,w147,w157,w189,w197],[w36,w105,w129,w147,w157,w197],[w23,w36,w105,w129,w157,w197],[w7,w23,w105,w129,w157,w179,w197],[w7,w105,w129,w147,w157,w179],[w7,w23,w105,w129,w157,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_1 : LevelN true n103_T 6 n103_d6_1 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x204081020404113,0x62b8115850a08102,0x1d307c41040c0e2f,0x18307d798264cee3,0x30307cc1f3e60f9f,0x1b3663219264cd9b,0x1e4260d9e3c6cd98]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_2 : List (List Nat) := [[w48,w105,w129,w157,w179,w189,w197],[w41,w129,w143,w147,w157,w179,w197],[w44,w105,w143,w147,w157,w179,w197],[w48,w105,w129,w147,w157,w179,w197],[w48,w105,w129,w157,w179,w197],[w105,w129,w143,w147,w157,w185,w197],[w52,w105,w129,w143,w147,w157,w197],[w105,w129,w140,w157,w179,w197],[w23,w105,w129,w157,w179,w197,w204],[w58,w88,w129,w147,w179,w197],[w58,w129,w146,w157,w179,w189,w197],[w58,w129,w147,w157,w179,w183,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_2 : LevelN true n103_T 6 n103_d6_2 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x652678f000420802,0x1b0002ee5cc6c000,0x1ed19cf5e3a68280,0x13be609ead200c00,0x1a2803380c188c18,0xd0030eb346ce1d,0x183078f18306ce14,0x123c780180078f21,0x12da48912d84c912,0x1c3801dfb8912]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_3 : List (List Nat) := [[w23,w58,w129,w157,w179,w183,w197],[w58,w129,w147,w157,w179,w193,w197],[w58,w129,w150,w157,w179,w189,w197],[w58,w129,w150,w179,w189,w197],[w15,w58,w129,w157,w179,w193,w197],[w105,w129,w147,w157,w162,w179,w197],[w58,w129,w147,w157,w171,w179,w197],[w58,w105,w129,w147,w157,w185,w197],[w52,w58,w105,w129,w147,w157,w197],[w105,w108,w129,w147,w179,w197],[w11,w71,w105,w157,w179,w189,w197],[w71,w105,w157,w179,w189,w197,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_3 : LevelN true n103_T 6 n103_d6_3 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x6de5c410213b5c6d,0x6eda6ce6ce7cc492,0x13264896f,0x100000000000]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_4 : List (List Nat) := [[w71,w105,w157,w179,w189,w197,w205],[w71,w105,w147,w157,w179,w197,w214],[w8,w71,w105,w157,w179,w189,w214],[w71,w105,w157,w178,w189,w197],[w5,w71,w105,w147,w157,w179,w197],[w5,w23,w71,w105,w157,w179,w197],[w71,w105,w129,w157,w160,w179,w197],[w52,w71,w105,w129,w157,w189,w197],[w105,w129,w147,w157,w163,w179,w197],[w71,w105,w147,w157,w175,w179,w197],[w44,w71,w105,w147,w157,w179,w197],[w71,w105,w129,w147,w157,w185,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_4 : LevelN true n103_T 6 n103_d6_4 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x4162c20408fc13f,0x130a14f2c7eb0f3f,0xa00e800000]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_5 : List (List Nat) := [[w52,w71,w105,w129,w147,w157,w197],[w71,w105,w129,w157,w179,w188,w197],[w105,w138,w157,w179,w182,w189,w197],[w105,w138,w157,w182,w189,w197],[w79,w105,w138,w157,w189,w197],[w88,w105,w138,w147,w179,w197],[w74,w105,w157,w179,w182,w189,w197],[w74,w105,w157,w182,w189,w197],[w74,w79,w105,w157,w189,w197],[w74,w88,w105,w147,w179,w197],[w74,w105,w129,w147,w157,w179,w197],[w74,w105,w147,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_5 : LevelN true n103_T 6 n103_d6_5 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x4000400109d4014,0x400000760000200,0x26489120000200,0x244c912edd4912,0x4200004c012,0x12244c9130000084,0x480122448012,0x12004c2982660005,18]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_6 : List (List Nat) := [[w23,w74,w105,w157,w179,w197],[w74,w105,w157,w179,w189,w197,w217],[w88,w105,w129,w147,w179,w182,w197],[w88,w105,w129,w147,w182,w197],[w79,w88,w105,w129,w147,w197],[w105,w126,w157,w179,w189,w197],[w34,w88,w105,w129,w147,w179,w197],[w5,w88,w105,w129,w147,w179,w197],[w105,w129,w147,w150,w179,w197],[w88,w129,w147,w171,w179,w197],[w41,w88,w129,w147,w179,w197],[w44,w88,w105,w129,w147,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_6 : LevelN true n103_T 6 n103_d6_6 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x750a600000000000,0x244bb132448914,0x1200489923850912,0x1224480002450000,0x480122648012,0x1225b4cdc2464919,0x700002448912,0x1326000440000000,0x132448c9c0000912,0x1224489122400912,0x5d39dc9190000980,19]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_7 : List (List Nat) := [[w88,w105,w129,w147,w179,w185,w197],[w88,w105,w129,w147,w185,w197],[w52,w88,w105,w129,w147,w197],[w88,w105,w129,w147,w179,w197,w217],[w5,w105,w129,w157,w179,w190,w197],[w5,w40,w105,w129,w147,w179,w197],[w105,w129,w147,w170,w179,w197],[w40,w44,w105,w129,w147,w179,w197],[w40,w105,w129,w147,w185,w197],[w49,w105,w117,w129,w157,w189,w197],[w105,w117,w129,w147,w157,w179,w197],[w23,w105,w117,w129,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_7 : LevelN true n103_T 6 n103_d6_7 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x4401e0e14,0x1c2800000dd80000,0x440000a0001e4e00,0x1200037e10000000,0x2143122122448912,0x47291221400018fa,0x109a91ee3c4]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_8 : List (List Nat) := [[w105,w129,w146,w147,w179,w197],[w53,w105,w129,w157,w179,w189,w197],[w53,w105,w129,w147,w157,w179,w197],[w105,w121,w129,w147,w157,w179,w197],[w15,w105,w121,w129,w157,w179,w197],[w105,w129,w157,w161,w179,w189,w197],[w49,w105,w129,w150,w179,w189,w197],[w16,w105,w129,w147,w157,w179],[w105,w129,w150,w186,w189,w197],[w50,w105,w129,w150,w179,w189,w197],[w50,w105,w129,w150,w189,w197],[w12,w105,w129,w150,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_8 : LevelN true n103_T 6 n103_d6_8 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x244b819,0x740050000000,0x912244001200000,0x800200711095289,0x2510204000070000,0x4000940081000480,0xf8012800094072]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_9 : List (List Nat) := [[w15,w105,w129,w150,w179,w197],[w15,w105,w129,w157,w179,w193,w216],[w12,w15,w105,w129,w157,w179,w193],[w105,w120,w129,w147,w157,w179,w197],[w105,w116,w129,w157,w179,w189,w197],[w78,w105,w129,w157,w179,w200],[w105,w127,w129,w147,w157,w179,w197],[w23,w105,w127,w129,w157,w179,w197],[w105,w129,w147,w155,w179,w197],[w105,w125,w129,w147,w157,w179,w197],[w2,w105,w129,w153,w157,w179,w189],[w2,w105,w129,w152,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_9 : LevelN true n103_T 6 n103_d6_9 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x9e6284800000912,0x7c14000000126489,0x40007c5c70009,0x900004800024009,0x2852448000,0xd80]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_10 : List (List Nat) := [[w54,w105,w129,w157,w179,w189,w197],[w54,w105,w129,w147,w157,w179,w197],[w105,w129,w147,w157,w158,w179,w197],[w23,w129,w141,w157,w179,w197],[w23,w60,w129,w157,w179,w197],[w105,w118,w129,w157,w179,w200],[w105,w129,w147,w157,w179,w199],[w51,w105,w129,w157,w179,w189,w197],[w15,w21,w105,w129,w157,w179,w216],[w12,w15,w21,w105,w129,w157,w179],[w39,w105,w129,w147,w157,w197],[w23,w39,w105,w129,w157,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_10 : LevelN true n103_T 6 n103_d6_10 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x3c0001d3a00000,0x1e3c00000fa6c000,0xfa00f00000001e,0x200000f800024000,0x900012a51224489,0x1f307c993366d71c,0x7cf98]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_11 : List (List Nat) := [[w15,w105,w129,w157,w178,w189],[w105,w129,w152,w157,w179,w189,w214],[w23,w24,w105,w129,w157,w179,w197],[w4,w23,w105,w129,w157,w179,w197],[w5,w23,w105,w129,w157,w179,w200],[w105,w129,w157,w179,w189,w202],[w105,w129,w147,w157,w179,w200],[w96,w105,w129,w147,w179,w197],[w19,w105,w129,w147,w157,w179],[w105,w113,w129,w147,w157,w179,w197],[w9,w105,w129,w147,w157,w179],[w105,w112,w129,w147,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_11 : LevelN true n103_T 6 n103_d6_11 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 128 9 [0x496ad4f1e820e583,0x356a78d9e36d5ac9,0xfc15080fd2e59b,0x84183a66c102,0xa87c000014c009,0x1224800003e80000,0x44247c9212648921,0x19009528912244c4,0x4c01b3684d99]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_12 : List (List Nat) := [[w41,w44,w105,w129,w157,w179,w197],[w44,w105,w129,w147,w157,w179,w202],[w105,w129,w147,w157,w179,w202],[w13,w105,w129,w147,w157,w179],[w13,w105,w129,w147,w157,w185],[w59,w129,w157,w179,w189,w197],[w15,w105,w119,w129,w157,w179,w197],[w105,w106,w129,w157,w179,w197,w200],[w105,w106,w129,w157,w179,w200],[w6,w23,w105,w129,w157,w179,w197],[w105,w119,w129,w157,w179,w197,w200],[w105,w119,w129,w157,w179,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_12 : LevelN true n103_T 6 n103_d6_12 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 256 8 [0x7a7774661c136518,0x1b1b1b1b1b1b531b,0x1b1b1b1b1f1f4b78,0x1a1b1f1f7b791c1b,0x5200a1805050101,0x91f00001e090000,0x91f00001e092009,0x801e1e18207f2009,0x1e1e1e1e,0x1f1f000020201f1f,0x2020]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_13 : List (List Nat) := [[w23,w129,w142,w157,w179,w197],[w23,w59,w129,w157,w179,w197],[w105,w129,w157,w179,w180,w200],[w23,w105,w115,w129,w157,w179,w197],[w4,w23,w105,w129,w157,w179,w200],[w23,w105,w128,w129,w157,w179,w197],[w23,w105,w129,w156,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_13 : LevelN true n103_T 6 n103_d6_13 :=
  levelStep_fast (nl := 38) (nx := n103_x5) (hintWords 256 8 [0x1e807f1e191e1e1e,0x905091e1e1e1e1e,0x4b211f211f050509,0x1f811f,0x217e811f201f2000,0x1f1f0000000009]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6 : List (List Nat) := (((n103_d6_0 ++ (n103_d6_1 ++ n103_d6_2)) ++ ((n103_d6_3 ++ n103_d6_4) ++ (n103_d6_5 ++ n103_d6_6))) ++ ((n103_d6_7 ++ (n103_d6_8 ++ n103_d6_9)) ++ ((n103_d6_10 ++ n103_d6_11) ++ (n103_d6_12 ++ n103_d6_13))))
theorem n103_l6 : LevelN true n103_T 6 n103_d6 := (LevelN_append (LevelN_append (LevelN_append n103_l6_0 (LevelN_append n103_l6_1 n103_l6_2)) (LevelN_append (LevelN_append n103_l6_3 n103_l6_4) (LevelN_append n103_l6_5 n103_l6_6))) (LevelN_append (LevelN_append n103_l6_7 (LevelN_append n103_l6_8 n103_l6_9)) (LevelN_append (LevelN_append n103_l6_10 n103_l6_11) (LevelN_append n103_l6_12 n103_l6_13))))
def n103_x6 := toC16 n103_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len6 : 163 = n103_d6.length := by decide +kernel
def n103_d7_0 : List (List Nat) := [[w82,w105,w129,w157,w179,w189,w197],[w88,w105,w129,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w197],[w23,w105,w129,w157,w179,w197],[w81,w105,w129,w157,w179,w189,w197],[w80,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w208],[w0,w105,w129,w157,w179,w189,w197],[w82,w105,w129,w144,w157,w179,w189,w197],[w37,w82,w105,w129,w157,w179,w189,w197],[w82,w105,w129,w147,w157,w179,w189,w197],[w82,w105,w129,w147,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_0 : LevelN true n103_T 7 n103_d7_0 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 128 9 [0x100045810404081,0x3020008b022c08b,0x10a140810404581,0xe040408d0804081,0x1002047880204001,0xa020c0800200091,0x4000810004084,0x3214c050002e00,0x28142dc0000286,0x3814d853414c85,0x1834002850000318,0x70e00c1b3070c1d,0x360031a0018d00,0x50014005001401b,0xa00480386cd9c,0x3e003070078018,0x180a1d0000e8001f,0x53e140050a00f05,0xa140200a842a1,0x308cc20307cc22,0x1f40140050014005,0x2381010204fa2,0x122400811e20081,0x104280830200080,0x8000800404000,0x140050004082,0x1162c2830600000,0x1022c5800008001,0x306081820404181,0x5060c0034974d84,0x3060019b100c190,0x502080810204089,0x112048011004001,0xb0214281020c080,0x116040801604001,0x513793000a94000,0x500002df0064285,0x53614d053a14005,0x512489050a6029c,0x30e0]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_1 : List (List Nat) := [[w23,w82,w105,w129,w157,w179,w197],[w8,w82,w105,w129,w157,w179,w189,w197],[w82,w105,w129,w157,w177,w179,w189,w197],[w82,w105,w129,w157,w179,w189,w197,w217],[w12,w82,w105,w129,w157,w179,w189,w197],[w15,w82,w105,w129,w157,w179,w189,w197],[w88,w129,w143,w157,w179,w189,w197],[w20,w129,w143,w157,w179,w189,w197],[w105,w114,w143,w157,w179,w189,w197],[w5,w105,w143,w157,w179,w189,w197],[w47,w105,w129,w179,w189,w197],[w36,w105,w129,w157,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_1 : LevelN true n103_T 7 n103_d7_1 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 128 9 [0x90a242890a00480,0xa1401e0a14289,0x54016e854414f85,0x1c060418b0214298,0x116041810004581,0x400418b020418b,0x409881040809003,0x43c102271010102,0x408a02820808081,0x40810a050810263,0x2306321e3010204,0x204104650810202,0x404082660a10081,0x40c002040810267,0x2020809ed010200,0x804081025008169,0x6a0808105040b302,0x21e201020408102,0x858a14181008102,0x220081050408081,0x6704a4102c608104,0x2e5a081020408102,0x6cd6081151408102,0x40808a040430104,0x528782900a20282,0x204085056214a14,0x208082020808202,0x208082020410104,0x820101040410104,0x6d3c284101028410,0x41e10104040820a,0x820208083020782,0x2040810a1040410,0x404101040410104,0x404101040408202,0x6e08b812e0808202,0xa5c60518e07cc6f,0x14b8f8a]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_2 : List (List Nat) := [[w105,w129,w139,w157,w179,w197],[w22,w105,w129,w157,w179,w197],[w7,w105,w129,w157,w179,w189,w197],[w7,w105,w129,w157,w179,w189],[w105,w129,w143,w147,w157,w179,w189,w197],[w105,w129,w143,w147,w157,w179,w197],[w23,w105,w129,w143,w157,w179,w197],[w8,w105,w129,w143,w157,w179,w189,w197],[w15,w105,w129,w143,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w204],[w58,w88,w129,w157,w179,w189,w197],[w58,w75,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_2 : LevelN true n103_T 7 n103_d7_2 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 128 9 [0x608181000408102,0x208082000808000,0x82000410104,0x404101040400104,0x66000000c00202,0x8002801b0040008,0x1010285003000c00,0x208101040408208,0x81025a251260389,0x2040810a1280490,0x404101040410104,0x404101040408202,0x810402020808202,0x8202050a4a60518,0x30404203020c101,0x906281880600185,0x30611a8a060c003,0x315c4d84060c102,0x306284030628503,0x20610184060818a,0x3140c403140c503,0x20808102042818a,0x404d820c0410104,0x404101040408202,0x810402020808202,0x8206399e31c8d98,0x209a0c9e0808410,0xdc68a0001d0100,0x53c4041b3801298,0x1827d4c983260298,0x7630142b732609e4,0x6006359830a0285,0x56800c00f1dcc18,0x183050d180050298,0x1b3060a9c306379d,0x183c7bd793078c72,0x7b30780180e6001e,0x1e3014c053c78c1e,0x50a1429e4260c18,0x180acc018d860c28,0x1f3060a223000a05,0x73e260c234060c70,0x30c41820608218,0x4040ce2500b9ab1,0x35da00f0a400c103,0x350408103408002e,0x2040c1010604081,0x5060c07c3608183,0x1120c180100c190,0x108040812804081,0x202080810204085,0x2040448102e5c01,0x204081050bf4485,0x5041408104edd02,0x14282]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_3 : List (List Nat) := [[w58,w129,w157,w179,w183,w189,w197],[w58,w129,w157,w179,w189,w193,w197],[w20,w58,w129,w157,w179,w189,w197],[w37,w58,w105,w129,w157,w179,w189,w197],[w58,w105,w129,w147,w157,w179,w189,w197],[w58,w105,w129,w147,w157,w179,w197],[w23,w58,w105,w129,w157,w179,w197],[w8,w58,w105,w129,w157,w179,w189,w197],[w58,w105,w129,w157,w179,w189,w197,w217],[w15,w58,w105,w129,w157,w179,w189,w197],[w105,w108,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_3 : LevelN true n103_T 7 n103_d7_3 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0xb020202020b0202,0x807f027e05053b02,0x20209020101,0x28209813b020202,0x901013802020283,0x101060101020284,0x138050102010101,0x1010104010201,0x100020105050202,0x2500000102010201,0x3c05810901020005,0x8500180505050910,0x1d05000505000005,0x5051c051b051a05,0x127d051205861805,0x88870509057f05,0x905090905050009,0x505001805050509,0x57c0522051f0500,0x8005051805050520,0x103050103020105,0x201030201020103,0x201840309002001,0x1000204040001,0xe02000004,0x111000000f0800,0xa030300000000,0x890000000200,0x302020103010203,0x30a1e1b04010302,0x803030a05030300,0x30309030300030a]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_4 : List (List Nat) := [[w71,w105,w157,w176,w179,w189,w197],[w71,w105,w114,w157,w179,w189,w197],[w67,w71,w105,w157,w179,w189,w197],[w71,w105,w157,w179,w189,w197,w214],[w5,w71,w105,w157,w179,w189,w197],[w71,w105,w129,w144,w157,w179,w189,w197],[w49,w71,w105,w129,w157,w179,w189,w197],[w71,w105,w129,w147,w157,w179,w189,w197],[w71,w105,w129,w147,w157,w179,w197],[w23,w71,w105,w129,w157,w179,w197],[w55,w71,w105,w129,w157,w179,w189,w197],[w71,w105,w129,w157,w179,w189,w197,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_4 : LevelN true n103_T 7 n103_d7_4 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x101040400000404,0x404043e05050202,0x20f020202028a04,0x102010202080201,0x8b04020205020202,0x4082c3f3f3e0802,0x8c02020405010104,0x41e3f0b04040404,0x10404040b0b0404,0x3e05048e0a1e8d01,0x2021e0a04048f04,0x202010201150202,0x204023e02020501,0x20a020202022d02,0x400020400919002,0x1e04020204040202,0x204003e401092,0x20400252500001e,0x50518181e9308,0x514051300001994,0x1c1a191d1a890013,0x13180518051c1b1b,0x8d3f3f0505969513,0x1e0098971e1e90,0x1e191e1e1e1e1e1e,0x50500050518181e,0x211e201e1f1f2100,0x3f05051805180520,0x1902000400911e1e,0x204040303020005,0x1e99]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_5 : List (List Nat) := [[w8,w71,w105,w129,w157,w179,w189,w197],[w71,w105,w129,w157,w177,w179,w189,w197],[w12,w71,w105,w129,w157,w179,w189,w197],[w15,w71,w105,w129,w157,w179,w189,w197],[w88,w105,w138,w157,w179,w189,w197],[w74,w88,w105,w157,w179,w189,w197],[w74,w105,w129,w157,w179,w189,w197],[w74,w105,w157,w179,w189,w197],[w88,w105,w129,w157,w179,w182,w189,w197],[w88,w105,w129,w157,w182,w189,w197],[w79,w88,w105,w129,w157,w189,w197],[w79,w105,w129,w157,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_5 : LevelN true n103_T 7 n103_d7_5 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1c03020402030403,0x30403000204008e,0x2030403040202,0x40101011e20030a,0x19b9a010100010e,0x1000100019c1001,0x1000101041c011c,0x9d00000400040001,0x1040d01040000,0x9e01010001010102,0x10001a03f01019f,0x100011c011c0100,0x2010000a1000001,0x1011401020202,0x4020402000204,0x104030302000204,0x400020201620202,0x400040204020002,0x1ea2040204020002,0x4000e0102620201,0x400040204020002,0x201040204020002,0x201020102010001,0x500020102010001,0xa40000a3000500,0x9090005000500,0x90009001c3fa51c,0x1a6101401019e9a,0x401019b04010101,0x111140100019f,0x1041c011c010001,0x40001010001,0x1010f01140000a7,0xa00401019c040101,0x3501000100010001,0x101000101044101,0x10000a800000400,0x10040410011040,0x1000090900000505,0x104010401411041,0x100010901000105,0x50400410135,0x4350441000904,0x5000014000014,0x900090005]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_6 : List (List Nat) := [[w105,w129,w157,w179,w189,w197,w209],[w1,w105,w129,w157,w179,w189,w197],[w88,w105,w111,w129,w179,w189,w197],[w34,w88,w105,w129,w157,w179,w189,w197],[w5,w88,w105,w129,w157,w179,w189,w197],[w88,w105,w129,w147,w157,w179,w197],[w88,w105,w129,w147,w179,w189,w197],[w88,w105,w129,w147,w179,w197],[w23,w88,w105,w129,w157,w179,w197],[w55,w88,w105,w129,w179,w189,w197],[w88,w105,w129,w157,w179,w189,w197,w217],[w105,w129,w157,w169,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_6 : LevelN true n103_T 7 n103_d7_6 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x302020103010101,0x30003001c1b0403,0x300080303100503,0x101010109030300,0xa90201010d040101,0x1010f0801010001,0x301000100011110,0xc000002000000,0x200000000020000,0x2000202000000,0x10010c0102100100,0x1033d01aa100802,0xab63352e023d010c,0x341800000500,0xa3a2,0x141a0000431d0000,0x5181c001b00,0x1300001400120005,0x500000000000005,0x900050005000500,0x700000000,0x7001200001200,0x91200000002091e,0x9130002000012,0x9090000000000,0x1214141209000900,0xac0012a113129d13,0x1412a7a612000712,0x6413121c121c12a8,0xae12ad1912137d12,0x1219121912191200,0xaa131400af13001c,0xb1b00013ab131c13,0x1c1c001c00b21400,0x1c14b3,0x50000005c000000,0xa41e000033180000,0x451f00000000,0x51820001c001422,0x50000000005,0x5c000002000002,0x1800000000000005,0x103014108a54605,0x20202020500b341,0x200000c05020c00,0x205020502050005,0xb0000020b000205,0xb020b020b020002,0x7000006000b02,0x500050005000500,0xa001b001a000800,0x81b080a]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_7 : List (List Nat) := [[w25,w105,w129,w157,w179,w197],[w10,w105,w129,w157,w179,w189,w197],[w10,w105,w129,w157,w179,w189],[w15,w105,w129,w157,w172,w179,w189,w197],[w105,w129,w157,w179,w190,w197],[w105,w129,w157,w165,w179,w197],[w105,w129,w157,w179,w189,w197,w201],[w40,w105,w111,w129,w179,w189,w197],[w5,w40,w105,w129,w157,w179,w189,w197],[w40,w105,w129,w147,w179,w189,w197],[w40,w105,w129,w147,w179,w197],[w15,w40,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_7 : LevelN true n103_T 7 n103_d7_7 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x20b0b0205020205,0x809062505050709,0x2020a0920091f08,0x205020502050202,0xb02020502050205,0xb020b020b020b02,0x50a050805250b02,0x2010814080a0525,0x503020304030103,0x9030a0308030001,0x203030503030003,0x30a311b0b030302,0x30a0803030a0503,0xb03050302030a03,0x8030a0305030203,0x2020a030a030a03,0x205020502050202,0xb02020502050205,0xb020b020b020b02,0x141b050805350b02,0x835083505142105,0x320200020030203,0x501050104010401,0x901090121011f01,0x405041820012101,0x409041e041f0414,0x525052504b40420,0x705070905070625,0x1f09091f05250525,0x200907201f141f20,0x501040104010907,0x1901000109010001,0x4001c011b011a01,0x41a000904000005,0x600041b041c0414,0x500050000070000,0x900090005000500,0x1c1b1b1c09000900,0x403020103010101,0x503311b04030302,0x310033505030300,0x101090303000803,0x404020202040000,0x3d01180202023a02,0xb51bb4023d0103,0x1207090912210900,0x91209123a020909,0x44441309131e0202,0x931440909440505,0x1213125c14120944,0x14121412b6141413,0x1312131231123112,0x1912191244121912,0x13b7134431121912,0x13b5133113141314,0x4731141444b81444,0x2001311414313144,0x44030900200103]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_8 : List (List Nat) := [[w87,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w207],[w75,w105,w129,w147,w157,w179,w197],[w23,w75,w105,w129,w157,w179,w197],[w73,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w210],[w34,w94,w105,w129,w157,w189,w197],[w105,w117,w129,w157,w179,w189,w197],[w49,w105,w129,w157,w183,w189,w197],[w105,w129,w146,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w183,w189,w197],[w105,w129,w147,w157,w179,w183,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_8 : LevelN true n103_T 7 n103_d7_8 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x102020c020201,0x20b020002040100,0x3030200020b000b,0x202020202020b,0x103010203050500,0x504030302030202,0xa05010300030005,0x303000300080303,0x5000500030309,0x5c00000000000005,0x500050005000500,0x5000000000518,0,0x500000000000000,0x500000005000500,0x518050005000500,0x102020100050000,0x402000204000101,0x302000204000402,0x402020401010403,0x10108081e140204,0x403030202010301,0x30805030300141b,0x903030008030308,0x202020204020101,0x804040802020204,0xc0202011e140204,0x202020202020201,0x200020b00020202,0x200020b0004010b,0xbab90f020b0b0303,0x5400505050101bb,0xb905351005054805,0xc25250505000040,0x2000102017e,0x200000204,0x500010f0800,0x8000a0303000000,0xbc00000000,0xbd00020011080a,0x7f19002525001f14,0x1a1a1a051a051919,0x1f1f181918ba2f19,0x505be001900141d,0x1419050005bc1900,0x1c1b1b1c0505]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_9 : List (List Nat) := [[w23,w105,w129,w157,w179,w183,w197],[w72,w105,w129,w157,w179,w189,w197],[w76,w105,w129,w157,w179,w189,w197],[w34,w95,w105,w129,w157,w179,w189,w197],[w21,w95,w105,w129,w157,w179,w197],[w23,w95,w105,w129,w157,w179,w197],[w105,w121,w129,w157,w179,w189,w197],[w49,w105,w129,w157,w179,w189,w193,w197],[w105,w129,w147,w157,w179,w193,w197],[w105,w129,w150,w157,w179,w189,w197],[w105,w129,w150,w179,w189,w197],[w56,w105,w129,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_9 : LevelN true n103_T 7 n103_d7_9 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1f001f1f191f1f1f,0x1f0580211f1f1f00,0x18bb30211f211f05,0x50005000505181f,0x2011f301f200505,0x2040001010102,0x2040004020402,0x204010104030302,0x1e06020400000402,0x200040001000201,0x50005000101,0x303000007000000,0x25000005010105,0x102100100000600,0x2020402,0x2504020202040202,0x200000200000421,0x1800050000000000,0x1f00000000001e00,0x20120001c002100,0x202020002010602,0x20b000202020202,0x10b000b020b0200,0xb020b0b03030200,0x50609c01e1ebf02,0x41102505c2c10202,0x9090101811935,0x250909182518bf00,0xac25002515050525,0x25251a1425050005,0xc31b2525151c251d,0x10201820c25,0x204000500000902,0x20b0000,0x111000000f0800,0x300000100000600,0xc20008000a03,0x1c000007000000ac,0x20c020200250a00,0x208000902000283,0x709020c000208,0x20b0002090209,0x20b000b020b02,0xc408000b020b02,0x70000ac00c6c5,0x908000a001c00,0x7090008c7080a,0xb020502020509c8,0x90525050805020b,0xa05250514250507,0x205020502020202,0x205020502050205,0xb020b020b020b02,0x809081f0b020b02,0x920090a0814080a]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_10 : List (List Nat) := [[w105,w129,w157,w179,w189,w193,w197,w216],[w12,w105,w129,w157,w179,w189,w193,w197],[w15,w105,w129,w157,w179,w193,w197],[w16,w105,w129,w157,w179,w189,w197],[w16,w105,w129,w157,w179,w189],[w105,w120,w129,w157,w179,w189,w197],[w105,w129,w149,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w198],[w20,w105,w114,w129,w157,w179,w189,w197],[w20,w105,w118,w129,w157,w179,w197],[w5,w20,w105,w129,w157,w179,w189,w197],[w20,w105,w129,w147,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_10 : LevelN true n103_T 7 n103_d7_10 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1c031c0906c9051c,0xc72e030203020303,0x252501010341ca14,0x840a09090a20,0xa0049490ac00909,0xa4a0a0ac90a00c8,0x2010a0a150a0aca,0x503020304030103,0x9030a0308030003,0x203030903030001,0x30a201b0b030302,0x30a0803030a0a03,0xb03090302030903,0x8030a030a030203,0x2020a0309030a03,0x208020902090202,0xb02020902090208,0xb020b020b020b02,0xc325350808250b02,0x809081f25070909,0x102060201020201,0x204000101020102,0x204000402040200,0x202040403030200,0x651ecb0204020404,0x501010001020105,0x125000002040000,0x600000500050001,0x503030000000000,0x10a0a0700000000,0x3201b0201030101,0x3201b0403030204,0x1003350503030005,0x303000903080303,0x100201cc01010109,0x204000066012102,0x202041b00000202,0x20202020202020c,0x3d012101033d0125,0xcb05180500006702,0x512050700122505,0x51b051a051d0500,0x21212020205681c,0x2525050902]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_11 : List (List Nat) := [[w12,w20,w105,w129,w157,w179,w189,w197],[w84,w105,w129,w157,w179,w189,w197],[w90,w105,w129,w157,w179,w189,w197],[w23,w78,w105,w129,w157,w179,w197],[w105,w127,w129,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w197,w211],[w23,w105,w129,w157,w179,w197,w211],[w105,w129,w155,w157,w179,w189,w197],[w105,w125,w129,w157,w179,w189,w197],[w105,w129,w154,w157,w179,w189,w197],[w2,w105,w111,w129,w157,w179,w189,w197],[w2,w5,w105,w129,w157,w179,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_11 : LevelN true n103_T 7 n103_d7_11 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x201410301032e01,0x20b0000000102,0x204010b020b02,0x20202020b030302,0x201060909060000,0x20004000100,0x10010000800,0x20a030300000700,0x600000200050000,0x101000000090000,0xcd1b000000,0x900090009,0x9000900090000,0x202020201020109,0x200020b00030302,0x200020b000b020b,0x1bcfce0303040103,0x51b052f1919191b,0x1b181b18ce1b1c1b,0x1b001b001b1b21,0x1a141b050005d01b,0x211b1b05051d1b1b,0x530212100210021,0x2118cf2020200520,0x211f220500050018,0x20001020105051f,0x20400050500,0x10000800030302,0x5010300000000,0x3030000d0000035,0x101010102010201,0x402040200020400,0x403030200020400,0x1ed1030304020204,0x400010100010201,0x500050001010002,0x503030000000000,0x10a0103030000,0x303030c03030302,0x302030303020302,0x21b03d203020303,0x1e1b0204040202]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_12 : List (List Nat) := [[w2,w105,w129,w147,w157,w179,w197],[w2,w23,w105,w129,w157,w179,w197],[w2,w8,w105,w129,w157,w179,w189],[w2,w15,w105,w129,w157,w179,w189],[w62,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w212],[w3,w105,w129,w157,w179,w189,w197],[w105,w111,w129,w147,w157,w179,w197],[w23,w105,w111,w129,w157,w179,w197],[w105,w111,w129,w157,w179,w189,w197,w217],[w93,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w174,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_12 : LevelN true n103_T 7 n103_d7_12 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1b00d10518050505,0x1d05000505000005,0x1212051b1b051a05,0x1b151b050505052f,0x5051b1b1b1b0509,0x1805050500050900,0x1f05000505001e05,0x909050921052205,0x1e1e200505050530,0x303030c03030505,0x303030503031805,0x302030303020335,0x5350505351b0305,0x903030307030305,0x9033503034b031e,0x203030302030303,0x90909350903d303,0x1013509091b091b,0x1020102010201,0x1020102010201,0x1020102010301,0x301050501020102,0x403030203020201,0x503030003001818,0x300030008030310,0x103020103030903,0x1003080300030203,0x302030300030003,0x5180000000203,0x5001800,0x1800180018000000,0x1800001800,0,0x1800000000000000,0x50018000005,0x1800180018001800,0x1800001800000018,0x101010118030300,0x10b010201010d04,0x10b010b010b0100,0x104010b01030100,0x405050202010b01,0x40b00040404,0x40b040b0400040b,0x504000b040b,0x1c04100410001e04,0x700000600041b04,0x5000500050000,0x1b0010001e0005,0x1c101b101b]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_13 : List (List Nat) := [[w26,w105,w129,w157,w179,w197],[w11,w105,w129,w157,w179,w189,w197],[w15,w105,w129,w157,w176,w179,w189,w197],[w61,w105,w129,w157,w179,w189,w197],[w61,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w213],[w105,w129,w147,w157,w179,w184,w189,w197],[w105,w129,w147,w157,w179,w184,w197],[w23,w105,w129,w157,w179,w184,w197],[w105,w129,w145,w157,w179,w189,w197],[w34,w49,w105,w129,w157,w189,w197],[w34,w105,w129,w147,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_13 : LevelN true n103_T 7 n103_d7_13 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1e040409040b0b04,0x1f09062505050709,0x720090720091009,0xb040b0404040404,0xb040b040b040b04,0x410041004050418,0x5250510043d0420,0x1f101f1005250525,0x203040301030201,0x1003080300030503,0x8a3d030300030903,0x503311b04030304,0x2000200304030310,0x102010101012003,0x1000102010f0201,0x100010201020102,0x169020101020103,0x201020102010201,0x201020102010201,0x169020105050201,0x201020102013902,0x201020102010201,0x402040204020201,0x402040204020402,0x141a051105100402,0x535054105140905,0x411041101a090910,0x3018b6a09350941,0x302030241410201,0x3000341141b0403,0x310030303100503,0x3410308030311,0x10080303090303,0x2518001fd40004,0x1a18190518051313,0x181f2f1818181818,0x500d5001800141d,0x181b181c181d0500,0x1f001800181f1f18,0x1f181e0518051f1f,0x500301818181818,0x18301820181f0500,0x2040000010201,0xf08000000000200,0x50000,0x8000a0303,0x18104010181000,0x804040404251000,0x1835183d18181808,0x2525000002100018,0x1f100800]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_14 : List (List Nat) := [[w34,w105,w129,w147,w157,w179,w197],[w23,w34,w105,w129,w157,w179,w197],[w85,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w205],[w129,w141,w157,w179,w189,w197],[w60,w105,w129,w157,w179,w189,w197],[w60,w129,w157,w179,w189,w197],[w64,w105,w129,w157,w179,w189,w197],[w105,w118,w129,w157,w179,w187,w189,w197],[w23,w105,w118,w129,w157,w179,w197],[w98,w105,w129,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w194,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_14 : LevelN true n103_T 7 n103_d7_14 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0xd6001a1a05191905,0x181800050500001d,0x1d1414aa1c1b1b1c,0x1f1f2f2f1a18181a,0x1f001d501818141d,0x1f1f1d1f1f1f1f00,0x221f051f21051f1f,0x301f181800050500,0x1f18181f1f1e201f,0x1011f5118183030,0x10201010f040101,0x10b01020100010b,0x10b01030100010b,0x2010b0b01010104,0x103048c3d050502,0x204034141020103,0x30300141b040303,0x8030310031005,0x202020303090303,0x20b0200020b0002,0x20b0200020b000b,0x8000c0c020c000b,0xc1e020600020802,0x20c0a020c0a00,0xd7000006001a0008,0x1e08000a001b0000,0x151b00081b080a00,0x1020101010a0600,0x102010001020102,0x103010001020102,0x102010201020102,0x102010201020100,0x105050201020100,0x100010201020102,0x100010201020102,0x200020400020102,0x200020400040204,0x5000500040204,0x50000d8000006,0x1b1b1c0009090005,0x201090009001c,0x200040001,0x100008,0x25000a0303000007,0x6000000180200,0x11080508002500,0x1b1c1e001e0005,0x4000004,0xd7001e000000d91b,0x90000d80005,0x1e001e001f000000,0x201040101012000,0xb010b0100010b01,0xb01030100010b01,0x202010b010b0104,0x1905180513130505,0x2525090900000202,0x181a050005001825,0x181b181c1d18]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_15 : List (List Nat) := [[w17,w105,w129,w157,w179,w189,w197],[w97,w105,w129,w157,w179,w189,w197],[w105,w129,w148,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w199],[w105,w129,w157,w179,w189,w199],[w21,w49,w105,w129,w157,w179,w189,w197],[w21,w105,w129,w147,w157,w179,w197],[w21,w105,w129,w157,w179,w189,w197,w216],[w12,w21,w105,w129,w157,w179,w189,w197],[w15,w21,w105,w129,w157,w179,w197],[w83,w105,w129,w157,w179,w189,w197],[w23,w68,w105,w129,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_15 : LevelN true n103_T 7 n103_d7_15 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x203040301030201,0x1003080300030503,0x304030300030903,0x1803201b0403201b,0x201010109030310,0x201000102010201,0x301000102010201,0x102020102010201,0x1020105050102,0x2040025000900,0x180200,0x111000000f08,0x303000000000006,0x700000000001f0a,0x301020303090025,0x302200303020201,0x20030325201b0403,0x1f03033505030300,0x903032008030310,0x202030309030300,0x209020902090202,0x309020902090209,0x1f0225021e020203,0x3021b0209023502,0xda2535251f252003,0x2003032525070909,0x1f0303351f09091f,0x502db0209030320,0x1905060941352510,0x500181800000525,0x25251a251d250005,0x404151c2525da1b,0x2525090904040909,0x1c0303021c032515,0x302032e030906dc,0x40404042020dd41,0xa0a09092525,0xa20200a204a0000,0x2020dc201e090915,0x1020104010101dd,0x10b010b0100010b,0x40b010301000102,0x5050202000101,0x20000,0x90005001e,0x1c0022001f0000,32]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_16 : List (List Nat) := [[w103,w105,w129,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w197,w214],[w23,w105,w129,w157,w179,w197,w214],[w8,w105,w129,w157,w179,w189,w214],[w105,w129,w157,w178,w189,w197],[w39,w105,w129,w157,w189,w197],[w15,w105,w129,w157,w179,w189,w214],[w102,w105,w129,w157,w179,w189,w197],[w105,w129,w153,w157,w179,w189,w197],[w5,w105,w129,w147,w157,w179,w197],[w5,w105,w129,w157,w179,w189,w195,w197],[w5,w23,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_16 : LevelN true n103_T 7 n103_d7_16 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x101150401010101,0x10b0100010b0102,0x1030100010b010b,0x201030101040102,0x1809090505050502,0x181905180513138d,0x1818181b182f181b,0x1b1b1b1b181b18,0x50018181b0018,0x181d181814181a05,0x1e1e181b181bde,0x518051e181e0018,0x181818201830181e,0x5331800181818,0x1818141822141805,0x303031823df181f,0x303031b03180302,0x351803058e181403,0x303181835180318,0x403031403350305,0x40b048f04040d04,0x40b1104110b040b,0x180b0303040b040b,0x1110110410041804,0x30341041e041b04,0x18141b1811181004,0x1403034e4118141e,0x303101b101e1018,0x441e003034e4141,0x810040408040b0b,0x810081008100818,0x404040404100303,0x40b040b040b040b,0x1b041804180b0303,0x1b0403033d041f04,0x3033d18df1f18de,0x303031f03031b18,0x303031b03e10302,0x30949491e1e0703,0x1e1b03201e1b3535,0x3e0033535354b03,0x101010309030303,0x201150201010201,0x201020102010001,0x101020103010001,0x102010202010201,0x1020105050103,0x20000020400d21c,0x1000080003031818,0x503030000000000,0x51b190503030000,0x500001b1b001c1b,0x18181a1b1d1b0005,0x1b1b1b15b5ab906b,0x231b1b18181b2f2f,0x323000305031b1b,0x30009090000033d,0x1b3d]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_17 : List (List Nat) := [[w5,w23,w105,w129,w157,w179,w197],[w42,w105,w129,w157,w179,w189,w197],[w45,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w215],[w28,w105,w129,w157,w179,w197],[w14,w105,w129,w157,w179,w189],[w91,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w160,w179,w197],[w105,w129,w157,w179,w189,w197,w203],[w49,w105,w129,w157,w189,w196,w197],[w41,w105,w129,w157,w179,w189,w197],[w44,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_17 : LevelN true n103_T 7 n103_d7_17 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x521210500e3e200,0x1f22000505002020,0x23e41b1b1818221f,0x182030301e1e916c,0x201040101012018,0x1001020100010201,0xa01030100010901,0x1100100010104,0x102020105050135,0x402000204000000,0x302000209001002,0x1002000002020a03,0x1414181802100000,0x403030202010301,0x30003001c1b4141,0x803031003100503,0x303090303000300,0x1e09180905080805,0x809062505050709,0x805200920091f08,0x805050505050805,0x518080508050805,0x1820180808221805,0x52505080525182e,0x803082208200525,0x503310318030503,0x1f03350308033103,0x505080508051b03,0x805080508050505,0x835180505180805,0x535181f181b1808,0x5141f05141b0508,0x1010101081f081f,0x5010e0201010d04,0x1001010201010001,0x103010001090111,0x10101010501040a,0x505050404013510,0x50500920518,0x510051105000506,0x50500410535,0x4118101810000618,0x700000600183518,0x5000500050000,0x61000061a0005,0x541104110410035,0x218030201030103,0x3311b4141040303,0x1003100503030005,0x309030300080303,0x6001a2500080803,0x2525251a1a250000,0x2525352510100000,0x201020104010101,0x101100108010001,0x103010600010102,0x10101000101040a,0x105050404011b00,0x204000000010202,0x402001002080200,0xe503020206000202,0x2020202150a0203,0x2020000000202,0x6153306021b]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_18 : List (List Nat) := [[w52,w105,w129,w157,w189,w197],[w23,w105,w129,w147,w157,w179,w197],[w23,w105,w129,w147,w179,w197],[w105,w129,w147,w157,w179,w196,w197],[w105,w129,w147,w157,w171,w179,w197],[w41,w105,w129,w147,w157,w179,w197],[w105,w129,w147,w157,w175,w179,w197],[w44,w105,w129,w147,w157,w179,w197],[w105,w129,w147,w157,w179,w185,w197],[w105,w129,w147,w157,w185,w197],[w52,w105,w129,w147,w157,w197],[w8,w105,w129,w147,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_18 : LevelN true n103_T 7 n103_d7_18 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1010101011101110,0x1011250000101100,0x105e411041100600,0x2500001414009310,0x1000413535410025,0x1041002510000014,0x14000006001035,0x2500250041003500,0x3400180005001900,0xe61b00001a001d00,0x52100151c0000,0x33180000092100,0x551f000000141e00,0x20001c0014220000,0x20001b001a001f00,0x1e00e70900090700,0x1f000607001e00,0x90720000720001f,0x9000921001e091e,0x20091b091a091f,0x201e1f1f1a00061e,0x1a00061f00201b1b,0x1b1f2020001b0006,0x1a1a05250509091f,0x2525100909182518,0x2525253525251110,0x1c25000005000500,0x861925e81b252515,0x19ad001900050005,0x1918e91b1b000000,0x1506060505212118,0x19050005ac190006,0x151c191a1d191a14,0x500001cea1b191b,0x700120605eb0518,0x51d050014051205,0x5751c051b051a,0x12ae0012000505,0x6060509ec06051b,0x1905180513139518,0x180018,0x6061806181e1b18,0x181d181a05000500,0x5191905181b181c,0x5050018180000,0xee1bed1c1a1d1d1a,0xec069676151c151b,0x181800b7af,0x615060633061b1b,0x19051a1d1d1a14b0,0x181a1a1d1d1a1a05,0x1a001a001f1f181d,0x1d001a1a1a1a141a,0x50005001a00,0x1b151c1a1c1b1b1c,0x978779601cef1b1a,0x1414b10000060600,0x1b1c1a1d1d1a00b8,0x1400000606001c1b,0x1b1c1a1d1d1a0014,0x14061a5506001c1b,0x1d001b0600151b00,0x151c1c001b001a00,0x141a141a1cf01b1b,0x6141a141a141a,0x611c1b1b1c001a14,0x6060098887a,0x1b1b1c00141414b2,0x141400000606001c,0x1406001c1b1b1c00,0x1c001b001b001b00,0x3100180005003100,0x3100000000000000,0x505310005001a00,0x1818,0x1b1c1b0000000031]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_19 : List (List Nat) := [[w105,w129,w147,w157,w179,w197,w217],[w99,w105,w129,w157,w179,w189,w197],[w18,w105,w129,w157,w179,w189,w197],[w96,w105,w129,w157,w179,w189,w197],[w105,w119,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w200],[w105,w129,w157,w179,w189,w200],[w15,w23,w105,w129,w157,w179,w197],[w23,w105,w106,w129,w157,w179,w197],[w23,w96,w105,w129,w157,w179,w197],[w23,w105,w129,w130,w157,w179,w197],[w23,w105,w119,w129,w157,w179,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_19 : LevelN true n103_T 7 n103_d7_19 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x181a1a051b0514b3,0x1b001b1b1f1f181b,0x1b1a050005001b00,0x1011b1b1b1c1b1b,0x1000102010401,0x1000110010801,0x10001040a010301,0x201000000000100,0x3020304030103,0x3100308030003,0x1803030503030003,0x3033500030000,0x201020104010101,0x101100108010001,0x103010001010709,0x1011f000104010a,0xe709050404010109,0x2010c0202010505,0x202020202f1,0x1002080200020400,0x200020207090200,0x2021f00000a0303,0x20f21e1e34020209,0x10301200303091b,0x220030320201b02,0x30300201b040303,0x3535350503030020,0x80303101f0303,0x300030903032303,0x903030703090303,0x9000921001e091e,0x907090035091f,0x4b1e0020030309cd,0x9d900351f1f3500,0x20030320000709,0x70000e60035001f,0x709002003030000,0x1f030335540009,0x709030323,0x20001800050020,0x20001f00000000,0x4a0000f200000a09,0x909150a00000000,0x5004b200000201e,0xf309190905050500,0x1e0900000909f4,0x1e091809091f00,0x921091f09000505,0x5000509200921,0x909e705091e0905,0x5001e0518050000,0x210521051f050005,0x51f00001e052005,0x181e181e18001800,0x1e0518051e181e1e,0x5001f1800000000,0x1820181f18220005,0x180018181e1e18f5,0x1ef7f61e341e1800,0xf91e05f81e1e051e,0x5050000001e1e1e,0xe31e201e1f1f2200,0x1f1f000020]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_20 : List (List Nat) := [[w23,w105,w129,w157,w179,w180,w197],[w23,w105,w129,w157,w179,w197,w200],[w23,w105,w129,w157,w179,w200],[w23,w105,w129,w157,w179,w191],[w8,w23,w105,w129,w157,w179,w197],[w23,w105,w129,w157,w179,w197,w217],[w89,w105,w129,w157,w179,w189,w197],[w104,w105,w129,w157,w179,w189,w197],[w15,w105,w129,w157,w179,w189,w216],[w105,w129,w157,w179,w188,w197],[w29,w105,w129,w157,w179,w197],[w101,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_20 : LevelN true n103_T 7 n103_d7_20 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x1f1f1f001f001d1f,0x5211f1f1ffa301f,0x1f18fb1f1421051f,0x5000500000018,0x2020f31f301f2000,0x200020301b20f6,0x921092020232020,0xe41e202005210520,0x1c0018e3182020,0x4b1f200500050020,0x1f221f201f,0x1e0700090700f409,0x1f00e60700f71e00,0x92307201f0700fa,0x9000921001e091e,0x2009210921091f,0x201e1f1f4b004b1e,0x4b001f0020fc1e,0x1f4b1f2020001c,0x1e001e00090009,0x7201f001f001507,0x931001e091e0923,0x9210921091f0900,0x1f1f5700311e0020,0x1f0020231e201e,0x231f2020001c0031,0x3100000000001f,0x3100180005,0x50031001f,0x311818050500,0x1f1b1f141c200000,0x51f051f001f001f,0xfe1f00181f18fd21,0x1f201f141f050005,0x101011f221f1f1f,0x100010501020104,0x100010201100108,0x1010501040a0103,0x401010101050500,0x105010e0201010d,0x109011001080100,0x501040201030100,0x905050505010301,0x300030003030309,0x30900c907030303,0x351e03dc00,0x303033500350300,0x500990518050300,0x60035052f050005,0x5001c0303050005,0x1800182f18350005,0x5001803031c0006,0x7000006000500,0x351a0005030300,0x1b03030035030335,0x1b09180905090905,0x1f09062505050709,0x720030703091f09,0x50505051e051805,0x2003030535051f05,0x181f183518050518,0x525052518030320,0x1f03033505030325,0x201020104010101,0x101100108010001,0x301060001010709,0x505010300010201]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_21 : List (List Nat) := [[w105,w124,w129,w157,w179,w189,w197],[w32,w105,w129,w157,w179,w189,w197],[w35,w105,w129,w157,w179,w189,w197],[w105,w122,w129,w157,w179,w189,w197],[w105,w129,w151,w157,w179,w189,w197],[w19,w105,w129,w157,w179,w189],[w105,w128,w129,w157,w179,w189,w197],[w105,w129,w156,w157,w179,w189,w197],[w12,w15,w105,w129,w157,w179,w189],[w100,w105,w129,w157,w179,w189,w197],[w105,w123,w129,w157,w179,w189,w197],[w105,w129,w152,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_21 : LevelN true n103_T 7 n103_d7_21 :=
  levelStep_fast (nl := 163) (nx := n103_x6) (hintWords 256 8 [0x202020202010201,0x802000204000303,0x202000209001002,0x200000402031403,0x101013131020303,0x100010501020104,0x100010201100102,0x1100101040a0103,0x202010505013500,0x200020500000001,0x200020400100204,0x10000010020a0303,0x10c0202011f0602,0x2020202023902,0x4000802000205,0x80a030302000209,0x1e1e1a1a0f020902,0x900000102011a,0x800000000000204,0x6000005000006,0xa030300000000,0x700000000000008,0x903080300252500,0x2503200320032003,0x2003090335030803,0x809080908090809,0x809080908080808,0x35080835254b1e25,0x350808251b09091b,0x81f25070909e825,0x202020102010809,0x802000205000303,0x302000209000402,0xfd1a030302080403,0x1400000102014141,0x800030300020400,0x300000000000500,0x80503,0x7030341410303fe,0x32e031e09030303,0x4b03030309033503,0x1bca410303030803,0x10135354b1bdd1b,0x1050102010401,0x102010110010801,0x402010301060001,0x401030001010101,0x202010201050504,0x200020500030302,0x200020400100208,0x40203070302,0x201200602030302,0x400d32000250001,0x20e125005a000002,0x100008000303,0x300000007000000,0x350005000307,0x2500030300000006,0x25004b2000]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7 : List (List Nat) := ((((n103_d7_0 ++ n103_d7_1) ++ (n103_d7_2 ++ (n103_d7_3 ++ n103_d7_4))) ++ ((n103_d7_5 ++ (n103_d7_6 ++ n103_d7_7)) ++ (n103_d7_8 ++ (n103_d7_9 ++ n103_d7_10)))) ++ (((n103_d7_11 ++ n103_d7_12) ++ (n103_d7_13 ++ (n103_d7_14 ++ n103_d7_15))) ++ ((n103_d7_16 ++ (n103_d7_17 ++ n103_d7_18)) ++ (n103_d7_19 ++ (n103_d7_20 ++ n103_d7_21)))))
theorem n103_l7 : LevelN true n103_T 7 n103_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n103_l7_0 n103_l7_1) (LevelN_append n103_l7_2 (LevelN_append n103_l7_3 n103_l7_4))) (LevelN_append (LevelN_append n103_l7_5 (LevelN_append n103_l7_6 n103_l7_7)) (LevelN_append n103_l7_8 (LevelN_append n103_l7_9 n103_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n103_l7_11 n103_l7_12) (LevelN_append n103_l7_13 (LevelN_append n103_l7_14 n103_l7_15))) (LevelN_append (LevelN_append n103_l7_16 (LevelN_append n103_l7_17 n103_l7_18)) (LevelN_append n103_l7_19 (LevelN_append n103_l7_20 n103_l7_21)))))
def n103_x7 := toC16 n103_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len7 : 264 = n103_d7.length := by decide +kernel
def n103_d8_0 : List (List Nat) := [[w82,w105,w129,w157,w179,w189,w197],[w105,w129,w143,w157,w179,w189,w197],[w58,w105,w129,w157,w179,w189,w197],[w71,w105,w129,w157,w179,w189,w197],[w88,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w172,w179,w189,w197],[w40,w105,w129,w157,w179,w189,w197],[w75,w105,w129,w157,w179,w189,w197],[w94,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w183,w189,w197],[w95,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w193,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_0 : LevelN true n103_T 8 n103_d8_0 :=
  levelStep_fast (nl := 264) (nx := n103_x7) (hintWords 256 8 [0x60010c0c020d0d01,0x1101610b1401140b,0x601110b0f010f0b,0x1501060b0701070b,0xc02150b6301620b,0x102010c020d010d,0x102010201020102,0x204020201020102,0x204020402040204,0x6505640402040204,0x2405680905676605,0x242609096a056905,0x2096d0924246c6b,0xc020c020c020d0c,0x40c0204026e040c,0xc02040227040c02,0x202040204026f04,0x42a020d04020c0d,0x4020d0402047002,0x471020d04020402,0xc180c0217170c18,0x32110c080c027214,0xc02730f0c080c02,0xc1e070274060c1e,0x16150c0a06027507,0xc0277760c0a0c02,0x1e18797818080810,0x8100a7b180a187a,0x1e0a0810080a0810,0xc0c025c0d010a7c,0x1702140114020d01,0x11020f010f021101,0x602070107020601,0x15020d017d021501,0x10d0c020c020d01,0x8002017f0201027e,0x8201810201023901,0x204020201020102,0x204020402040204,0x8305100402040204,0x3d05860905858405,0x103c090910058705,0x20989093d3d1088,0x40c025c0c020c0c,0x40c028a040c0214,0x4060211040c020f,0x40c020604070207,0x20c0215040c028b,0x20402040d0c020c,0x204020402040204,0x28c040202040204,0x8e0402048d02040e,0x28f040204020402,0x9493920808910490,0xa98970a96951e1e,0x89a080a081e0899,0x11414010a9b1e0a,0x40d01170d9c0460,0x11010c0c009f9e9d,0xa2140f01320fa1a0,0x70107000601a311,0xa501a41c15010600,0x47e016e0401151c,0x10c001401140c05,0x1000109010c010c,0x420504a6001c010c,0x9040004a7041400,0x50004a8041c00,0xac0000abaaa90005,0x90005000500ad00,0x9001c14ae1c0009,0xc05020202020900,0xc0c020c020c0514,0x205020502050205,0xb020b0202050205,0xd020c020c021702,0xb020b020b020b02,0x140c14050b020b02,0x1421051414050805,0x211080531050a05,0x60c210c020f080c,0x2b0070c210702af,0xa0c0216150c0a06,0x2108140c02b2b10c,0xb3210a0814080a08,0xd0414015d14010a,0x10c0c0517041401,0x111140f010f1411,0x90701b407140906,0x1b6311501b50614,0x104010401153114,0xc01140c050c0514,0xc01090109010c01,0x4140504b7183101,0x409041e04140414,0x514051404b80431,0x5140905bab91414,0x909140531053114,0xbb09313114143114,0xd020c000c0c0209,0x5d0c00bc020c00,0x11050c000f050c,0x6000700070006,0x215050c00bd050c,0x20c00027f020c02,0x2050205140c050c,0x205020500050200,0xb020b0200020b00,0xb020b0200020b00,0xbe0005000500,0x8000500050000bf,0x25000814080a0025,0x411010f11010a00,0x51101c00411010d,0xc0c081405110114,0x608070107080601,0x15081101c1081101,0x501050104010401,0x10c081101110c08,0x1408010801080108,0xc208041110040504,0x3504410409041e04,0x5141a0508051004,0x1005350541051409,0x4108100810080908,0x80020c0202093509,0x110c08020c020c02,0x210c0c020c020c08,0x2e0a0c020a021f02,0x20b020b020b0202,0x20c020c02c3020b,0x20b020b020b020d,0xcc411080f08110b,0xc6140c0c020c02c5,0x2e2e0a14c81f1fc7,0x81f081f0c0f080a,0x702061f0811080a,0xc02150a0602071f,0xa2e1f0a0c022e0a,0x10d040601070701,0x114000601c90406,0x10f1a0601ca0006,0x601060600111a06,0x401151b0601151b,0x2101000105010401,0x701070c091a01,0x504001c011b0106,0x4060004cb041a00,0x41b041c00cc09,0xcd00000600050005,0x909000500050000,0x9001c1b1b1c00,0x90281020c020209,0x902080208020902,0x60207020709070c,0x20b020209020907,0x20b020b020b020b,0x207020702ce020b,0x808250b020b020d,0x2525070909d025cf,0x2507020702d207d1,0x1f0a25d40ad30714,0x207021108080908,0x908d5080a0f0807,0x9d62007090a0707,0x70a07021615070a,0x702d8d7]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_1 : List (List Nat) := [[w20,w105,w129,w157,w179,w189,w197],[w78,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w211],[w2,w105,w129,w157,w179,w189,w197],[w105,w111,w129,w157,w179,w189,w197],[w105,w129,w157,w176,w179,w189,w197],[w105,w114,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w184,w189,w197],[w34,w105,w129,w157,w179,w189,w197],[w67,w105,w129,w157,w179,w189,w197],[w105,w118,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w194,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_1 : LevelN true n103_T 8 n103_d8_1 :=
  levelStep_fast (nl := 264) (nx := n103_x7) (hintWords 512 7 [0x340807008180e01,0x140e016c8100e01,0x1c02da0281c0214,0x24221f038041e1f,0x5b620038040e07,0x4de04008544007,0x40a01028040882,0x1c120700884021f,0x8002210081c1809,0x7c08dc020140825,0x100e09023743c04,0x940a25023780820,0x140e0902b7c4a05,0x24121f028940a25,0x24401f7007c401f,0x180007038081220,0x1c202030001a02,0x3880006000500006,0x200c00078200c00,0x240c00030180011,0x80415048180015,0x200009010000402,0x1c0406000081002,0x812020481c1809,0x81602000081600,0x2c04000102c000b,0x3400040001602,0x6c0000718000006,0x280009040001400,0x2a09000203608,0x300402010081206,0x201802040081802,0x2804210106c042e,0x818020600c2a0c,0x8160205808180c,0x2c040b0102c040b,0xdc8020580c0602,0x206a0d01030060c,0x39842217286c6a08,0x39c180a0180c141b,0xd4280c0600c1803,0x200603050206a08,0x2018030600c2208,0x18360a0180c140f,0xc0e1b0300c0e03,0x18c02150a8041816,0x5d004068041a04,0x3a40a14008500aa5,0x281e01078282201,0x1c0207048180211,0x10020c0600c0c09,0x40a01028040801,0x24020a170045c0a,0x2818030a8041201,0xd40805023a82a0c,0x1012040d8105c04,0xd408eb0180c2c0a,0x240aec0d8145c05,0x3b806030b0280aed,0xc141b048246a05,0x3bc06030b0281403,0x3c0040c011800009,0x402010081800,0x828005b86004a6,0x70002501000044c,0x281401009d402,0x1e18088001a0d,0x1c000600044300f,0x602a00030000e00,0x3430150c3c800f1,0x60040d000500414,0x800020c0003002,0x600018000600418,0xf400001e600,0x4a25000600018,0x4a000e051ea1c,0x2300804068100825,0x11ec04058101604,0x2c080c02050080c,0x101604058101604,0x14280d0c02c080b,0x40280d020500814,0x103c040f0102004,0x502805020f4083d,0x142814028500a10,0x1462051e814281e,0x101e10078102210,0x1c08f7030503c11,0xf40c047c01c281e,0x5408f91e8500815,0x4028100a0403c10,0x44041e7d0787a3d,0x45f602190441802,0x8e0020103004fc,0x400414010511a02,0x83402268440411,0x804350110404dc,0x82811088081e11,0x82211080502211,0x1834070101c3406,0x10422027e9042202,0x342010010400415,0x400411080440411,0x402002080082002,0x503411080442811,0xd46a410d0502814,0x44201a080682041,0xd46a41271042041,0x2c0804020100841,0x101604058101604,0x30080f020300832,0x101604058101604,0x3420040c010300b,0x4408110203c1011,0x107a040f8103c11,0x201010020b87a2e,0x3c080f0205c3018,0x4003e187fbf82818,0x3c1018170607a18,0x20200808020200f,0x7c0e040307c1010,0x3c08151e8180807,0xb83e3d078105c3d,0x30040c0103c041f,0x3c0411088086402,0x220210078082810,0x80e10030081e0f,0xb8200f010182007,0x804020a8401e02,0x30810020a0094e02,0x7c04cb0103c1002,0x400402170089e02,0x401e08088082002,0x8200208008220d,0x202010170085c10,0x7e090381040100f,0x13c5c2e278520a1f,0x209e10040401010,0x7c5c1f2783c1010,0x101804060102204,0x602204078440906,0x4420140c0440814,0x1c08070f0180811,0x120e41088100c1e,0x101a04020548211,0x101604058111c04,0x2c080b0202c080b,0x600818058101604,0x342011020442004,0x1082040f0103c11,0x6830110c0400835,0x6082180a0783014,0x4034100f0403035,0x1046a35209042041,0xa1006060080c00,0x80406004280d09,0x78001e010000402,0x780406000083c02,0x8041b0107800dd,0x2800030000e07,0x3c3c060042c0006,0x180c00088780c00,0x6c0c000a86c0c00,0x780400010780015,0x1c0407068783c02,0x3c020d8080c00,0x600068010c,0x38000d800010d,0x70361b0e0003c1e,0x103606000543600,0x2c080b020100804,0x101604058101604,0x1c080702438080b,0x601604058101804,0x102004080103004,0x1c08070481c1a1e,0x107a041001c0c04,0x261e250c0943010,0x1c08170c0600e09,0x9430250a0600e04,0x44201f048242018,0x401e10038100e04,0x800e070487c201f,0x1c0815100244009,0x38122020]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_2 : List (List Nat) := [[w21,w105,w129,w157,w179,w189,w197],[w68,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w214],[w5,w105,w129,w157,w179,w189,w197],[w105,w129,w144,w157,w179,w189,w197],[w105,w129,w157,w179,w187,w189,w197],[w37,w105,w129,w157,w179,w189,w197],[w49,w105,w129,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w189,w197],[w105,w129,w147,w157,w179,w197],[w105,w129,w157,w179,w189,w195,w197],[w23,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_2 : LevelN true n103_T 8 n103_d8_2 :=
  levelStep_fast (nl := 264) (nx := n103_x7) (hintWords 512 7 [0x80e02060080e02,0x940e020301c0511,0x1c05121281c0414,0x24221f038081e1f,0x44c0e20038080e07,0x582a071001c0514,0x240409010080402,0x3301202048081202,0x2404090101c1202,0x7c0425010780402,0x780e09038083c02,0x9440020f0080e0d,0x24131612c544a1f,0x7c40258b8944a07,0x7e301f1007c1209,0x13191001c1220,0x4680806000300806,0x5000060001c0e04,0x400c000b8000c00,0x18001108018000f,0x1800150d8180006,0x804020102a1b,0x2c080b02000080b,0x101604000101600,0x1020000c010000b,0x780e04030000810,0x81b020700e0d,0x6000600018,0x30000c000011b,0x70201b08000201e,0x3408040d8003600,0x2c080b0223c0804,0x101604058101604,0x470080b0180c080b,0x6018040680c1803,0x405c04080103004,0xf4081e0206c082e,0x102a040680c2a16,0x6c302e0c0402a15,0x587a188f078311d,0xc2e180c47c0603,0x7820140c0340614,0x406a03018403610,0x44060f01c801a11,0xc2c1b908341e10,0x1c06060d86e4403,0x342c030386c0c03,0x8180306008c603,0xf5e4030a8540523,0x4407241e8500614,0xc22350780c1e35,0x1836070181c3606,0x8e202010581a03,0xd404b8012a12002,0x9bc020d8085c02,0x804eb0180c2c3d,0x85c3d010f4043d,0x836021e8086a2e,0xd42a161e8340615,0x49e4d250d8d45c2e,0xd47a03018f43728,0xd406031a86c6a2e,0x4020640d80c061b,0x4a4220c088440091,0x4000140a0001800,0x4a25000402211,0x402200208d46a41,0x400011004a8200d,0x2010080400014,0x406a10208004a10,0x22110803c2200,0x1800070001c0006,0x1042200959042200,0x402200088502215,0x2800000500011,0x404a00208006a00,0x940041081042000,0x141005040144a00,0x141e08028140a05,0x141805190142808,0x200a08028300a0f,0x140a18040141005,0x601e08040502218,0x601e05078142e18,0x6062180f862180d,0x3c10110a044302e,0x502811088142205,0xb80a31028503e05,0x7c1e0f040145c31,0x2062080a07c1e08,0x14a4060787c1011,0x180b2c0383c3e07,0xc41e050b0541e31,0x7c620f02cb45c0f,0x1808078003e2e,0x501e0f00050100c,0x4422000a03c1e00,0x1c00060003c1e08,0x701e00030000e00,0x20ca150e03c002e,0x200014040001083,0x4a08000201008,0x502800040b8101c,0x940011040202200,0x382e170700025,0x22140883c1011,0x7000000a0000014,0x9410000e0b8002e,0x940008088203800,0x141805088144a00,0x34301102cb80a0c,0x3c22050b8602205,0x443406028442210,0x18221a03814a407,0x440b30208440b2f,0x1524050c0142a41,0x158811028140a05,0x143405678142210,0x600a050c1040a35,0x683102080602210,0x606a18208622a18,0x442811088142210,0x1040a140a014281a,0x42621a080146a05,0x1048210208403411,0x24d0878331046a35,0x26406060180c00,0x172140a2a80006,0x940c000d10d8c1a,0x6c38060037c4ad0,0x181a0603000381b,0x2814000180133,0x940c000d40dfc1a,0x6c3806004584b0f,0x18000703800381b,0x680c002903c0c1a,0xc06004d02206,0x543606000543606,0x1c28000d0002800,0xc009b01e6a00,0x4dc4a0600070001b,0x6c361c030002825,0x18001512818001c,0x1928853c99c2a25,0x5028ab5481a7338,0x542843638517cba,0x1a773a03055d8e5,0x411fe141a05028f3,0x4da6a1592c742a14,0x4f828069ecf00c5f,0x5028140a8182a06,0x5002a159f8502a14,0x3c050c0142a14,0x840a1f028000a05,0x168200000141200,0x840a0c0001c0a07,0x500005028004005,0x1209000603e18,0xe05038142e00,0x14001893060400d,0x1c00070a0000a00,0x140007030000e00,0x9048000a00,0x3c00070281c0a11,0x1c0e000f8503e20,0x54000900024005f,0xe05a10000e05,0x50c1207000301207,0x780e00068780e00,0x7c0e000301c0144,0x1c00110f81c000f,0x51a8a071001c0007,0x242c15038800e00,0x122100078121e,0x259a00108243e09,0x8412e30001c1207,0x5000140f0004009,0x1c130d000783e1f,0x49c3c208d8000e09,0x4d400140007c0020,0x1cac00038026c07,0x242800100003800,0x7c40550001c1207,0xe09118003e14,0x1c1347]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_3 : List (List Nat) := [[w23,w105,w129,w157,w179,w197],[w55,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w216],[w8,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w177,w179,w189,w197],[w105,w129,w157,w179,w189,w196,w197],[w105,w129,w157,w179,w189,w197,w217],[w12,w105,w129,w157,w179,w189,w197],[w105,w129,w157,w179,w189,w197,w218],[w15,w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_3 : LevelN true n103_T 8 n103_d8_3 :=
  levelStep_fast (nl := 264) (nx := n103_x7) (hintWords 512 7 [0x1e9407a481e9007,0x1e98072f4da6b4b,0x53c4607a75340e14,0x5028ac4aa18f468,0x398461422b2028bf,0x5066140a3d046ed,0x8e511e118520b00,0x54028230a0502814,0x1800230a5444623,0x2a405030001805,0x5c3006000343006,0x3c4a060001c0e00,0x180c00088940c00,0x18001512818005e,0x12c050c0142a25,0x500a000a0140aad,0x140005128003405,0xa05000700a1b,0x9430000c050301a,0x1400180d8603800,0xe00030000a00,0xa00028000e56,0x70361b0e0004a25,0x143005128004a00,0xb80a05028140a97,0x1436056a0146a05,0x300753028700603,0x140a18060142803,0x603618170606a18,0x603003018703117,0x343014018500617,0x6c0a2e0e0b80a35,0x5838050a0700a14,0x540a15028500615,0xc6a1b1a8b86a15,0xc1e03088d46a03,0xc06160d83c6a11,0xeaa140306c3754,0x55828070d8180607,0x3062a5018502c03,0xc5e403ab8c41803,0x54015818834060d,0x3c060f1a8440615,0xc0e000300c2235,0x1a42c14018180007,0x6231002610e7b,0x944a001a8b85c35,0x71dc03018583800,0xb85c35000c46200,0xc3800128940035,0xb862000b070071f,0x13f000d45c00,0x7028030a8000150,0xd4002512800b058,0xc00350a00c0616,0x13210081a84a03,0x303e06000002814,0x7c3e1003002b21f,0xd482000f87c0010,0x14080008235,0x18015a080342006,0x7c2000080402010,0x1800101a8408200,0xc000a0002800,0x600040001f,0x4082001a8000014,0x180006030000e07,0x7c2a1f030002a1f,0x400c00038400e11,0x7c001f0007c201f,0x241009040241009,0x201208040201008,0x200e08190201009,0x201208048301007,0x20101a128503c25,0x56c3c1e048243c1e,0x801a1e038200e08,0x201e08128805c1e,0x1c12099b896621a,0x1c1007045704a25,0x7c4025170942825,0x200e08038240e11,0x24101a040800e06,0xb84007048800e07,0x1c10160a81c4009,0x1ac0e08ae8b80e20,0x202808570211008,0x7c101b040201008,0xc810080180c8208,0x3d418080780c1803,0x1041008209182814,0xc06410d87c3e1b,0x3c060f01d788241,0x6c8208041041a41,0xc821ba887c3f40,0xc1e03af9048203,0x203e080f850820f,0x3c1011018542241,0x7c06032083c1e08,0x7c0c030380c0c1f,0x442203088440607,0x44062e08830060c,0xc5c100880c5c10,0xb82211018b82211,0x1c3606018442210,0x3c22030306c0e03,0x5028144d040206c,0x3543610088442014,0x5082030190436e0,0x402010080402810,0xc064108460201b,0x503610088442010,0xc2c410d8502814,0x6c201a081042803,0x5422410880c2210,0x2483600180c2c41,0x94122104878121e,0x1c12091a8243e09,0x800603048541209,0x240e030380c2a09,0x7c6a252c8784a0c,0x1c12090a86c6a1f,0x543c200180c401b,0x942a1e0380c0e03,0x241215128d44a1f,0x944003018944a07,0x544a070181c0615,0xd42a1f0481c121f,0x1c06110f87c0603,0x540e200787c0e03,0x1c0e09038240e03,0x3040060181c0c03,0x800c03b08800c03,0x18076210018060d,0xec6000300c2800,0x446a060183c6a06,0x1b40e07018180c00,0x176b30026d127c,0x35840001a8b85c35,0xc0615100180020,0xd4005b7d00040ef,0x804006000d45c2e,0x800722018800119,0x180035000b80015,0x55006000051c0000,0xd45c20000544003,0x58006030a8d40c00,0x1c4007018180035,21]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8 : List (List Nat) := ((n103_d8_0 ++ n103_d8_1) ++ (n103_d8_2 ++ n103_d8_3))
theorem n103_l8 : LevelN true n103_T 8 n103_d8 := (LevelN_append (LevelN_append n103_l8_0 n103_l8_1) (LevelN_append n103_l8_2 n103_l8_3))
def n103_x8 := toC16 n103_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len8 : 46 = n103_d8.length := by decide +kernel
def n103_d9_0 : List (List Nat) := [[w105,w129,w157,w179,w189,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_0 : LevelN true n103_T 9 n103_d9_0 :=
  levelStep_fast (nl := 46) (nx := n103_x8) (hintWords 256 8 [0x636261605f5e5d5c,0x6968676632326564,0x17176d6c166b6a16,0x7574737271706f6e,0x7b7a797816777616,0x821681807f7e7d7c,0x8616525285841683,0x168988161687]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9 : List (List Nat) := n103_d9_0
theorem n103_l9 : LevelN true n103_T 9 n103_d9 := n103_l9_0
def n103_x9 := toC16 n103_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len9 : 1 = n103_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 10 :=
  lowSearch n103_B n103_l9 (by decide +kernel)


def raw : Nat := 18442803085220904369
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n103_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 21)
    (by decide +kernel) (by decide +kernel) n103_B n103_L h hlt

end PEqualNP.Outside.V_meta_127422__k12

theorem PEqualNP.Outside.V_meta_127422__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803085220904369 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803085220904369 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127422__k12.upper, PEqualNP.Outside.V_meta_127422__k12.lower⟩
