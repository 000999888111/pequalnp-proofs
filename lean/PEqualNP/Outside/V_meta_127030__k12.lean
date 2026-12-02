import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127030__k12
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 10127624197330734220
def w4 : Nat := 9838263505978427528
def w5 : Nat := 4919131752989213764
def w6 : Nat := 17216961135462248174
def w7 : Nat := 18085043209519168250
def w8 : Nat := 5787213827046133840
def w9 : Nat := 18374966859414961920
def w10 : Nat := 18442521884633399280
def w11 : Nat := 17506321826814554866
def w12 : Nat := 12731870419501494448
def w13 : Nat := 17072280789786094828
def w14 : Nat := 3038287259199220266
def w15 : Nat := 12153149036796881064
def w16 : Nat := 3617008641903833650
def w17 : Nat := 723401728380766730
def w18 : Nat := 2459565876494606882
def w19 : Nat := 11574427654092267680
def w20 : Nat := 3472328296227680304
def w21 : Nat := 17940362863843014904
def w22 : Nat := 14178673876263027908
def w23 : Nat := 1012762419733073422
def w24 : Nat := 12288259087233755784
def w25 : Nat := 18432388630850633676
def w26 : Nat := 6144129543616877892
def w27 : Nat := 16204198715729174752
def w28 : Nat := 18374403900871474942
def w29 : Nat := 18229723555195321596
def w30 : Nat := 14902075604643794638
def w31 : Nat := 6076574518398440532
def w32 : Nat := 1084258154755919628
def w33 : Nat := 18084480250975681272
def w34 : Nat := 1084821113299406606
def w35 : Nat := 9570295239278626
def w36 : Nat := 18441958926089912302
def w37 : Nat := 18445899635894321148
def w38 : Nat := 18446462603027742720
def w39 : Nat := 14699973487531969536
def w40 : Nat := 225176545447116
def w41 : Nat := 3674993371882992384
def w42 : Nat := 1085086035472220160
def w43 : Nat := 18446687779573189836
def w44 : Nat := 11595820078744772844
def w45 : Nat := 721149894206818818
def w46 : Nat := 12259548201515919906
def w47 : Nat := 47851476196393130
def w48 : Nat := 12297818344407081120
def w49 : Nat := 14757432788391882478
def w50 : Nat := 12297827174859843752
def w51 : Nat := 18082791375345220338
def w52 : Nat := 11576679488266215592
def w53 : Nat := 17365019232399323388
def w54 : Nat := 5788339744133107796
def w55 : Nat := 57685860384829692
def w56 : Nat := 57421771435671756
def w57 : Nat := 12297652773417781770
def w58 : Nat := 12297791853048793224
def w59 : Nat := 18446727516610621680
def w60 : Nat := 3689345503322124336
def w61 : Nat := 14757448241684217084
def w62 : Nat := 18446740762289765628
def w63 : Nat := 1085099281151364108
def w64 : Nat := 17361588498421825728
def w65 : Nat := 12297794060661983882
def w66 : Nat := 144680345676153346
def w67 : Nat := 18446500132451983906
def w68 : Nat := 37529424241186
def w69 : Nat := 18446639212082995360
def w70 : Nat := 3689292520605548544
def w71 : Nat := 11038065953290
def w72 : Nat := 18082228416801733360
def w73 : Nat := 17361652519204354810
def w74 : Nat := 187647121205930
def w75 : Nat := 278159262022908
def w76 : Nat := 18446515585744318512
def w77 : Nat := 2497847057451721386
def w78 : Nat := 18226345803934399728
def w79 : Nat := 264913582878960
def w80 : Nat := 6148895926524396612
def w81 : Nat := 52982716575792
def w82 : Nat := 12295014589755599520
def w83 : Nat := 11577242446809702570
def w84 : Nat := 12249977906276641280
def w85 : Nat := 1080880403494997760
def w86 : Nat := 13328606475597691128
def w87 : Nat := 18446650250148948650
def w88 : Nat := 13834964230647818922
def w89 : Nat := 14468034567615334600
def w90 : Nat := 14738254668489084040
def w91 : Nat := 18446612720724707464
def w92 : Nat := 3526372316402430192
def w93 : Nat := 14703351238792891404
def w94 : Nat := 17197820544983690922
def w95 : Nat := 3528624150576378104
def w96 : Nat := 14701099404618943492
def w97 : Nat := 12321754755499010730
def w98 : Nat := 14699974363705298124
def w99 : Nat := 8102099357864587376
def w100 : Nat := 8608386744170521122
def w101 : Nat := 14757320200119158920
def w102 : Nat := 3746751529407685290
def w103 : Nat := 9869789184413698296
def w104 : Nat := 14699973779589745732
def w105 : Nat := 4901117079597630468
def w106 : Nat := 3635023315295416946
def w107 : Nat := 6124988953138320640
def w108 : Nat := 4034943792086712320
def w109 : Nat := 14413990547440584712
def w110 : Nat := 5479838462302243852
def w111 : Nat := 13473286821273844474
def w112 : Nat := 3526442685146624240
def w113 : Nat := 14450019894223751304
def w114 : Nat := 9856278179370010824
def w115 : Nat := 9802234159195260936
def w116 : Nat := 16330864388013744802
def w117 : Nat := 3490342969619263600
def w118 : Nat := 18446683089468901512
def w119 : Nat := 14738179901698377864
def w120 : Nat := 18228593240061835512
def w121 : Nat := 3490413338363457648
def w122 : Nat := 14450020169101658312
def w123 : Nat := 18413248040372076424
def w124 : Nat := 8608349214746279936
def w125 : Nat := 13889313184910721216
def w126 : Nat := 67555025218437360
def w127 : Nat := 18422818335611355050
def w128 : Nat := 6148820867675914240
def w129 : Nat := 69806859392385272
def w130 : Nat := 71776119077928960
def w131 : Nat := 578721382704613384
def w132 : Nat := 71776849222369450
def w133 : Nat := 9871759028214794376
def w134 : Nat := 19140590478557252
def w135 : Nat := 868082074056920076
def w136 : Nat := 4899991454568432708
def w137 : Nat := 5497853135693827148
def w138 : Nat := 6510615555426900570
def w139 : Nat := 6872222596056680970
def w140 : Nat := 17723248521768181920
def w141 : Nat := 17339123139398922400
def w142 : Nat := 11596945995831746800
def w143 : Nat := 18014673391583296000
def w144 : Nat := 70369817935872250
def w145 : Nat := 14411738713266636800
def w146 : Nat := 56295854348697800
def w147 : Nat := 17294086455919964160
def w148 : Nat := 18374686483949813760
def w149 : Nat := 3673304496252531450
def w150 : Nat := 790956753599204090
def w151 : Nat := 18017488184300730890
def w152 : Nat := 18014674465325120250
def w153 : Nat := 14702225321705917448
def w154 : Nat := 17654379923751630080
def w155 : Nat := 18446473641093696010
def w156 : Nat := 14846905667382070794
def w157 : Nat := 792363097690933770
def w158 : Nat := 17555862178641408930
def w159 : Nat := 18228597638108347640
def w160 : Nat := 866956156969946120
def w161 : Nat := 886096747448503372
def w162 : Nat := 17294087486712115440
def w163 : Nat := 14699898720741263360
def w164 : Nat := 18062524867779689130
def w165 : Nat := 1152651755159227050
def w166 : Nat := 12320347724212513530
def w167 : Nat := 17294086799517347920
def w168 : Nat := 12587190073825341102
def w169 : Nat := 11719107999768421026
def w170 : Nat := 936480493413534732
def w171 : Nat := 17198946462070664878
def w172 : Nat := 2495595223277773474
def w173 : Nat := 12320435685142756090
def w174 : Nat := 14703140132560309260
def w175 : Nat := 9857403804399208584
def w176 : Nat := 17197820837041467118
def w177 : Nat := 18062525211377072890
def w178 : Nat := 922125269597948940
def w179 : Nat := 17651002172490708212
def w180 : Nat := 289360691352306692
def w181 : Nat := 18377781652132396810
def w182 : Nat := 17723071912712929280
def w183 : Nat := 1085097073538173450
def w184 : Nat := 3689330050029789730
def w185 : Nat := 17361553176610775200
def w186 : Nat := 18374873400926579200
def w187 : Nat := 14757245141270676548
def w188 : Nat := 16927600444109941482
def w189 : Nat := 18378344610675883788
def w190 : Nat := 12297904441321516782
def w191 : Nat := 12297679264776069666
def w192 : Nat := 17361654726817545468
def w193 : Nat := 6148909172203540560
def w194 : Nat := 14757382013288497344
def w195 : Nat := 12297917687000660730
def w196 : Nat := 14757183328101338124
def w197 : Nat := 18422724877122972330
def w198 : Nat := 67818908009165040
def w199 : Nat := 12258985242972432928
def w200 : Nat := 18446742978492890880
def w201 : Nat := 1085102528146640640
def w202 : Nat := 12297828652328593920
def w203 : Nat := 3688504376926679856
def w204 : Nat := 18388477864458649392
def w205 : Nat := 17361640450346250240
def w206 : Nat := 14974415764596969420
def w207 : Nat := 9982943851654580874
def w208 : Nat := 71777149870080240
def w209 : Nat := 18374967890207113200
def w210 : Nat := 224886778285192
def w211 : Nat := 281105609588650
def w212 : Nat := 220764687616200
def w213 : Nat := 281109898919850
def w214 : Nat := 70644695842880250
def w215 : Nat := 18446744069414584320
def w216 : Nat := 224887919135880
def w217 : Nat := 280375465148160
def w218 : Nat := 187649984473770
def w219 : Nat := 18374967589570543530
def w220 : Nat := 225179981368524
def w221 : Nat := 281108472856490
def w222 : Nat := 18374966859426103210
def w223 : Nat := 14468034564246732800
def w224 : Nat := 71777214277877760
def w225 : Nat := 70369817919488000
def w226 : Nat := 18446462598732840960
def w227 : Nat := 14738254665057566720
def w228 : Nat := 18422537230001766400
def w229 : Nat := 22793949790927610
def w230 : Nat := 18374967589559402410
def w231 : Nat := 18446462963805061120
def w232 : Nat := 3431517320
def w233 : Nat := 18446687487515413640
def w234 : Nat := 3635023318659824378
def w235 : Nat := 18374967933156786170
def w236 : Nat := 18374691981507953920
def w237 : Nat := 18014673391599680250
def w238 : Nat := 275955859520250
def w239 : Nat := 18446742978476179200
def w240 : Nat := 14757395255531667456
def w241 : Nat := 224887923592396
def w242 : Nat := 3684563670553788330
def w243 : Nat := 14757395255536123972
def w244 : Nat := 281234458607560
def w245 : Nat := 3963228146148325120
def w246 : Nat := 18431262713750552320
def w247 : Nat := 18446462603011358720
def w248 : Nat := 18374966859428069320
def w249 : Nat := 18446462599659192320
def w250 : Nat := 18446462603011031040
def w251 : Nat := 18374966859431673600
def w252 : Nat := 18446463676769566970
def w253 : Nat := 9838338272769133704
def w254 : Nat := 12297922840961417130
def w255 : Nat := 12297829379609722880
def w256 : Nat := 2863311530
def w257 : Nat := 18422818331321958400
def w258 : Nat := 3708432819026329600
def w259 : Nat := 18084767257870336000
def w260 : Nat := 275951648832250
def w261 : Nat := 18085043205308416000
def w262 : Nat := 432070682025656320
def w263 : Nat := 4289396650
def w264 : Nat := 18037191733322775120
def w265 : Nat := 18446682505353349120
def w266 : Nat := 18431262713763659720
def w267 : Nat := 18430981479305052160
def w268 : Nat := 18028747355170470450
def w269 : Nat := 3617229403222899450
def w270 : Nat := 18446683364346808520
def w271 : Nat := 3368601800
def w272 : Nat := 18084822448200102450
def w273 : Nat := 16384250
def w274 : Nat := 18446744073692839680
def w275 : Nat := 4294901760
def w276 : Nat := 18431202240624117960
def w277 : Nat := 56515756674304200
def w278 : Nat := 18084768331612160250
def w279 : Nat := 18014673391594437290
def w280 : Nat := 18085043206655856720
def w281 : Nat := 18446737480834152960
def w282 : Nat := 18014673391683893760
def w283 : Nat := 18085043209502784000
def w284 : Nat := 3435973836
def w285 : Nat := 1073758208250
def w286 : Nat := 70369817919488250
def w287 : Nat := 18085043205308480250
def w288 : Nat := 57641673761278156
def w289 : Nat := 6172840429334713770
def w290 : Nat := 18374779942438196480
def w291 : Nat := 18446744069414649770
def w292 : Nat := 17361657973812822000
def w293 : Nat := 18085042135777344000
def w294 : Nat := 18446556061516125440
def w295 : Nat := 14467813806296268800
def w296 : Nat := 220761319065800
def w297 : Nat := 3978648796731473920
def w298 : Nat := 345656545701004492
def w299 : Nat := 18446737480934750720
def w300 : Nat := 274877907008000
def w301 : Nat := 18446744073608952320
def w302 : Nat := 1073741824250
def w303 : Nat := 14757174497648575492
def w304 : Nat := 12297642465496268970
def w305 : Nat := 17364456273855836410
def w306 : Nat := 6147507294877799760
def w307 : Nat := 18398876083363901520
def w308 : Nat := 6148914326164296960
def w309 : Nat := 18398892576038322000
def w310 : Nat := 18422812838053214890
def w311 : Nat := 18085043166569495280
def w312 : Nat := 18085032214402887930
def w313 : Nat := 18446743708637331370
def w314 : Nat := 93458488382720
def w315 : Nat := 281406257299440
def w316 : Nat := 12658122850304700330
def w317 : Nat := 18446479095702163200
def w318 : Nat := 18374950366740541440

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8970181431921507452
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,64]
def s1_QM : List Nat := [1,2,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w2],[w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1446803456761533460
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16]
def s2_QM : List Nat := [1,8,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w7],[w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w1,w7],[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6301757935793231732
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,4,5,8,9,12],[0,1,3,7,11,13])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,256,512,4096]
def s3_QM : List Nat := [1,2,8,128,2048,8192]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 63 6 6 64 1090785345 68719476735 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,2,0,4,3]]
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w9,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [2]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 1 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 1) (nx := s3_x_4) (decHints s3_P 10 [1164562671735264]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 8607636129915893620
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,256,512]
def s4_QM : List Nat := [1,2,8,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 5 4 16 69905 1048575 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1736164148113840152
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16]
def s5_QM : List Nat := [1,2,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s5_d_2 : List (List Nat) := [[w4,w6,w2],[w0,w1,w11],[w0,w12,w1],[w0,w13,w2],[w14,w1,w2],[w15,w1,w2],[w16,w0,w2],[w17,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 8 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w0,w1,w2],[w0,w1,w6,w2],[w18,w0,w1,w2],[w19,w0,w1,w2],[w0,w1,w2,w7],[w17,w0,w1,w2],[w20,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 8) (nx := s5_x_2) (decHints s5_P 10 [581519483136]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 7 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 7) (nx := s5_x_3) (decHints s5_P 12 [451118976617130256]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1261027137410830720
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[7,8],[0,3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,256]
def s6_QM : List Nat := [1,8,32,64,512,1024,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 127 2 7 128 129 16383 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [53216]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 15625477333024561368
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,16,128]
def s7_QM : List Nat := [2,4,32]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 17852541331059046336
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [64,512,1024,8192,32768]
def s8_QM : List Nat := [4,16,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3761688987579986996
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32]
def s9_QM : List Nat := [1,2,8,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w1,w21],[w22,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w4,w1,w2],[w5,w1,w2],[w1,w2,w7],[w17,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 5855331810808058178
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(3689348814741910323,4,[2,0,3],false),(71777214294589695,5,[1,2,0],false),(6148914691236517205,3,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(3,0,1)]),(1,[]),(0,[(1,0,1)]),(0,[]),(2,[]),(2,[(1,0,2),(2,3,1)]),(2,[(1,1,2),(2,3,0)]),(0,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(1,[(1,0,2)]),(2,[(3,0,1)]),(3,[]),(0,[(3,0,1)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,6,8,12,14],[0,2,3,4,5,7,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,64,256,4096,16384]
def s10_QM : List Nat := [1,4,8,16,32,128,512,1024,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 18 18 1023 5 10 1024 1100586419201 1125899906842623 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,4,5,13,1,21,8,18,19,0,3,20,22,23,25,26],[28,10,15,24,27,9,30,31,17,29,16,32,6,7,11,12],[14,33,34,35,36,37,38]]
def s10_d_2 : List (List Nat) := [[w23,w24,w25],[w23,w26,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [9]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w24,w6,w2,w25],[w26,w6,w2,w25],[w0,w27,w6,w25],[w0,w2,w28,w25],[w23,w0,w6,w25],[w23,w0,w2,w25],[w23,w0,w25],[w0,w7,w29,w25],[w0,w30,w2,w25],[w31,w0,w2,w25],[w32,w0,w29,w25],[w0,w1,w33,w25],[w34,w0,w1,w25],[w35,w26,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 12 [79685753260153]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 14 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w0,w6,w2,w29,w9],[w0,w6,w2,w25],[w0,w1,w27,w6,w9],[w0,w1,w2,w28,w9],[w23,w0,w1,w6,w9],[w23,w0,w1,w2,w9],[w23,w0,w1,w9],[w0,w1,w2,w11,w9],[w0,w1,w7,w29,w9],[w16,w0,w1,w2,w9],[w0,w1,w2,w7,w25],[w0,w1,w30,w2,w9],[w17,w0,w1,w2,w25],[w31,w0,w1,w2,w9],[w0,w2,w29,w25],[w24,w0,w1,w2,w25],[w0,w1,w2,w25,w36],[w35,w0,w1,w2,w25],[w26,w0,w1,w2,w25],[w0,w1,w2,w25,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 14) (nx := s10_x_3) (decHints s10_P 70 [12876271870753177626,4808157413054132776,4263787002812111946,13070494726383487749,12355321022136410121,5493489404904651702]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w32,w0,w1,w2,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 14) (nx := s10_x_3) (decHints s10_P 3 [23328]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 21 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w1,w6,w2,w9],[w18,w0,w1,w2,w9],[w0,w1,w2,w7,w9],[w17,w0,w1,w2,w9],[w0,w1,w2,w29,w9],[w0,w1,w2,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 21) (nx := s10_x_4) (decHints s10_P 138 [9705265102575371008,12833203614508976896,12331194090069698230,1373879757267206827,3565544251355908881,282320580533494139,13525454354508657171,72071558370472063,205999146514832129,14395411766930571392,14315925265224567240,11]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 6 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 6) (nx := s10_x_5) (decHints s10_P 24 [121630318375536752,36426188239361]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 2256337842295807824
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[4,6,8,9,10,12],[0,1,5,7,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,64,256,512,1024,4096]
def s11_QM : List Nat := [1,2,32,128,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 1284989344076346112
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,6,[1,4,2,3],false) := mkSlice (w := 1) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,6,[1,4,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[8,9,12,16,18,20,23,24],[0,4,7,10,14,17,19,21,25,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [256,512,4096,65536,262144,1048576,8388608,16777216]
def s12_QM : List Nat := [1,16,128,1024,16384,131072,524288,2097152,33554432,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [135136]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 3535646782884226052
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,7,[1,0,2,4],false) := mkSlice (w := 8) s13_B s10_B s10_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,7,[1,0,2,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,10,13,16,20,29],[0,3,4,5,6,8,11,14,17,18,21,22,25,26,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,1024,8192,65536,1048576,536870912]
def s13_QM : List Nat := [1,8,16,32,64,256,2048,16384,131072,262144,2097152,4194304,33554432,67108864,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 32767 6 15 32768 (ofL [35185445863425,32769]) (ofL [1152921504606846975,1073741823]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [126944]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 18068717411758045888
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,128,2048,4096]
def s14_QM : List Nat := [4,8,16,32,256]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 4 5 32 33825 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18167798115411754016
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[5,10,12],[1,3,4,7,8])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [32,1024,4096]
def s15_QM : List Nat := [2,8,16,128,256]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 18442324041259830272
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,4,3],false),(14757395258967641292,4,[0,2,4,3],false),(12297829382473034410,4,[1,2,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[11,14,21,22,24,25,31],[3,6,9,12,15,17,18])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2048,16384,2097152,4194304,16777216,33554432,2147483648]
def s16_QM : List Nat := [8,64,512,4096,32768,131072,262144]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 127 7 7 128 4432676798593 562949953421311 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4]]
def s16_d_4 : List (List Nat) := [[w0,w39,w2,w9,w38],[w40,w0,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 12 [71549895843856]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 1391633519499809616
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,64,256,512,4096]
def s17_QM : List Nat := [1,2,4,32,128,1024,2048,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 511 5 9 512 68853957121 35184372088831 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2]]
def s17_d_3 : List (List Nat) := [[w41,w0,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 4 [12816]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 364797136179561744
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,8,10],[0,2,5,6,9,11,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,256,1024]
def s18_QM : List Nat := [1,4,32,64,512,2048,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 3 8 256 65793 16777215 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 2095607659097298960
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(281470681808895,6,[0,1,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,11,12,16,18,24,27],[0,2,3,5,6,8,13,14,17,19,22,25,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,2048,4096,65536,262144,16777216,134217728]
def s19_QM : List Nat := [1,4,8,32,64,256,8192,16384,131072,524288,4194304,33554432,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [135136]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 3834591934277956876
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,7,[1,3,2,4],false) := mkSlice (w := 1) s20_B s10_B s10_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,7,[1,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,8,13,16,17,18,21,24,29],[0,5,6,9,11,15,19,23,25])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,256,8192,65536,131072,262144,2097152,16777216,536870912]
def s20_QM : List Nat := [1,32,64,512,2048,32768,524288,8388608,33554432]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_7 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [110560]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 2103213118467349808
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,5,[1,3,2],false) := mkSlice (w := 1) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,5,[1,3,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,5,8,11,12],[0,3,6,9,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,256,2048,4096]
def s21_QM : List Nat := [1,8,64,512,8192,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 5 6 64 17043521 1073741823 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [45024]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 1517736233240892688
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [16,256,1024]
def s22_QM : List Nat := [1,4,32,64,512,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 63 3 6 64 4161 262143 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 2095598863004274704
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18446462603027742720,4,[3,1,2,0],true) := mkSlice (w := 16) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(6124988953138320640,3,[1,2,4],false),(18446462603027742720,4,[3,1,2,0],true)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,12,16,18,27],[0,2,5,6,8,11,13,14,17,19,22,25,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,4096,65536,262144,134217728]
def s23_QM : List Nat := [1,4,32,64,256,2048,8192,16384,131072,524288,4194304,33554432,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 8191 5 13 8192 4504149450301441 (ofL [1152921504606846975,31]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3]]
def s23_d_4 : List (List Nat) := [[w42,w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 10 [69558407184]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 16127636353814945744
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,128,256,512]
def s24_QM : List Nat := [1,2,4,32]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 15384531076412134784
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[7,8,10,14,15],[3,5,6,9])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [128,256,1024,16384,32768]
def s25_QM : List Nat := [8,32,64,512]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 5 4 16 69905 1048575 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 2240325534197693492
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
def s26_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(3689348814741910323,4,[0,2,4],false),(47851476196393130,4,[1,2,4],false),(14355442858917939,4,[0,2,4],false),(723401728380766730,3,[1,3,4],false),(1095216660735,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,0,1)]),(0,[]),(2,[(1,0,1)]),(2,[]),(3,[(0,0,2)]),(4,[]),(5,[]),(3,[]),(3,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(2,[(1,0,2)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(5,[(2,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,11,13,16,17,18,20,24,25,26,27,28],[0,1,3,6,7,8,9,15,19,21,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,16,32,2048,8192,65536,131072,262144,1048576,16777216,33554432,67108864,134217728,268435456]
def s26_QM : List Nat := [1,2,8,64,128,256,512,32768,524288,2097152,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 19 19 4095 14 12 4096 (ofL [281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[2,4,7,6,8,5,12,0,1,11,22,20,21,23,24,30],[32,33,34,35,3,19,9,26,27,28,29,31,36,38,39,25],[13,15,37,17,40,41,18,46,14,53,54,59,60,71,10,16],[42,43,44,45,47,48,49,50,51,52,55,56,57,58,61,62],[63,64,65,66,67,68,69,70,72,73,74,75,76]]
def s26_d_4_0 : List (List Nat) := [[w0,w13,w2,w9,w43],[w44,w0,w1,w2,w38],[w45,w0,w1,w2,w38],[w17,w46,w1,w2,w38],[w47,w48,w1,w2,w38],[w0,w49,w2,w9,w43],[w50,w1,w2,w9,w38],[w0,w1,w2,w51,w38],[w52,w0,w1,w2,w38],[w52,w1,w2,w53,w38],[w52,w1,w2,w38],[w54,w1,w2,w53,w38],[w55,w0,w1,w2,w38],[w56,w57,w1,w2,w38],[w58,w1,w2,w9,w59],[w60,w0,w2,w9,w43],[w57,w1,w2,w9,w43],[w0,w61,w2,w9,w43],[w58,w1,w2,w9,w62],[w63,w58,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 10 [150125089065095]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w0,w1,w64,w9,w62],[w50,w1,w2,w9,w43],[w65,w1,w2,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := (s26_d_4_0 ++ s26_d_4_1)
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append s26_l_4_0 s26_l_4_1)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 23 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w0,w1,w2,w11,w9,w38],[w66,w0,w1,w2,w9,w38],[w0,w1,w2,w9,w38,w67],[w68,w0,w1,w2,w9,w38],[w17,w18,w1,w2,w9,w38],[w0,w1,w13,w2,w9,w38],[w0,w1,w2,w9,w38,w69],[w47,w19,w1,w2,w38],[w56,w19,w0,w1,w2,w38],[w19,w0,w1,w2,w9,w43],[w70,w19,w0,w1,w2,w9],[w71,w0,w1,w2,w9,w38],[w56,w17,w0,w1,w2,w38],[w17,w0,w1,w2,w9,w43],[w17,w70,w0,w1,w2,w9],[w0,w1,w2,w72,w38],[w47,w0,w1,w2,w38,w59],[w0,w1,w49,w2,w9,w38],[w0,w1,w2,w73,w9,w38],[w74,w56,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 23) (nx := s26_x_4) (decHints s26_P 67 [120320657212901136,2383373083370139921,8216571275569575794,1315578929821688240,330378017]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w74,w0,w1,w2,w9,w43],[w74,w0,w1,w2,w10,w38],[w74,w0,w1,w2,w9,w59],[w15,w0,w1,w2,w9,w38],[w15,w1,w2,w29,w9,w38],[w15,w1,w2,w9,w38],[w31,w1,w2,w29,w9,w38],[w0,w1,w2,w9,w38,w62],[w75,w0,w1,w2,w9,w38],[w0,w1,w2,w9,w38,w76],[w77,w1,w2,w38],[w0,w1,w2,w78,w38],[w46,w0,w1,w2,w38],[w0,w1,w2,w53,w38],[w56,w0,w1,w2,w38,w59],[w79,w56,w0,w1,w2,w38],[w58,w0,w1,w2,w9,w38],[w58,w1,w2,w9,w38,w43],[w58,w1,w2,w9,w38],[w80,w1,w2,w9,w38,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 23) (nx := s26_x_4) (decHints s26_P 81 [8914799697999237179,77902398063343496,11385400997443920174,15824412142699813835,12754411711836716011,7319920992109002773,486912495696843237]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w0,w1,w2,w9,w43,w59],[w79,w0,w1,w2,w9,w43],[w63,w0,w1,w2,w9,w38],[w58,w0,w1,w2,w9,w43],[w58,w1,w2,w9,w43],[w68,w0,w1,w2,w9,w43],[w80,w1,w2,w9,w43],[w0,w1,w64,w2,w9,w43],[w0,w1,w2,w9,w43,w62],[w81,w0,w1,w2,w9,w43],[w63,w0,w1,w2,w9,w43],[w82,w0,w1,w2,w38],[w0,w1,w2,w10,w38,w59],[w83,w1,w2,w38],[w48,w0,w1,w2,w9,w38],[w60,w0,w1,w2,w9,w38],[w57,w1,w2,w9,w38],[w0,w1,w61,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 23) (nx := s26_x_4) (decHints s26_P 102 [72622505550117739,10792125981144993824,6225698974160046021,13981080238059734230,14611368499841976259,3530840928451305985,3120471320769978624,4307892861618597904,72734]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ (s26_d_5_1 ++ s26_d_5_2))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 (LevelN_append s26_l_5_1 s26_l_5_2))
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 58 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w18,w0,w1,w2,w9,w38],[w19,w0,w1,w2,w9,w38],[w17,w0,w1,w2,w9,w38],[w84,w0,w1,w2,w38],[w47,w0,w1,w2,w38],[w74,w0,w1,w2,w9,w38],[w0,w1,w2,w29,w9,w38],[w20,w0,w1,w2,w9,w38],[w0,w39,w1,w2,w38],[w56,w0,w1,w2,w38],[w0,w1,w2,w9,w38,w43],[w0,w1,w2,w9,w43],[w70,w0,w1,w2,w9],[w0,w1,w2,w10,w38],[w85,w0,w1,w2,w38],[w0,w1,w2,w9,w38,w59],[w79,w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 58) (nx := s26_x_5) (decHints s26_P 450 [1158234554082984192,7926664166885204402,1152975453745250609,12889637559511335441,806165309851163420,12764524198193278480,3942251392273670450,351697558857395713,16286177612808458257,16270127628548050947,81690082515476770,3319154251304995356,15180536765982973458,2162881007158023893,14709565693415523075,15136675176823992989,85010176070926906,18306238446447026365,1068163302204498433,9079586779857804206,18433862616422010562,2585086042181799680,17567471346821235202,7329304438729007152,7354207832707817536,1117161186037466895,135703941488812281,10158746379174928898,3593907823917960299,115987610665419057,17717475403843633646,76594260082753744,10037996087362717153,2368543848182905538,2459847354640960704,140509963321737473,1233986508923539952,2464070574520021539]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 17 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 17) (nx := s26_x_6) (decHints s26_P 48 [12684970108384226064,15784184634511397394,75470804464233216,72383838452125787]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 5854768852264571200
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,8,12],[0,2,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [64,256,4096]
def s27_QM : List Nat := [1,4,16,128,1024,8192]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 63 3 6 64 4161 262143 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 15420277848706897152
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[3,1,2,4],false) := mkSlice (w := 1) s28_B s25_B s25_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[3,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[8,10,12,15,16,17,24],[0,2,4,6,9,11,13])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [256,1024,4096,32768,65536,131072,16777216]
def s28_QM : List Nat := [1,4,16,64,512,2048,8192]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 7 7 128 4432676798593 562949953421311 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 5118150014862316114
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,22,30),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1080880403494997760,3,[1,0,4],false) := mkSlice (w := 8) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18374686483949813760,3,[1,0,2],true) := mkSlice (w := 24) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (18446462603027742720,4,[3,1,0,2],true) := mkSlice (w := 16) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (4222189076152335,3,[1,0,4],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(1095216660735,4,[1,0,2],false),(57421771435671756,4,[0,2,4],false),(280375465148160,4,[1,0,2],false),(1080880403494997760,3,[1,0,4],false),(18374686483949813760,3,[1,0,2],true),(18446462603027742720,4,[3,1,0,2],true),(4222189076152335,3,[1,0,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[(3,0,1),(3,0,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(1,0,1),(1,0,2)]),(2,[]),(3,[]),(4,[]),(0,[(3,0,1)]),(1,[]),(1,[(1,0,1)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,3,1)]),(0,[(0,0,1)]),(5,[]),(6,[]),(0,[]),(1,[(3,0,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,6,9,12,14,16,17,18,24,26,30],[0,2,3,5,7,8,10,11,13,15,19,21,22,28,29,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,64,512,4096,16384,65536,131072,262144,16777216,67108864,1073741824]
def s29_QM : List Nat := [1,4,8,32,128,256,1024,2048,8192,32768,524288,2097152,4194304,268435456,536870912,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 18 18 65535 11 16 65536 (ofL [281479271743489,4503668347895824,1099528405248]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[5,9,6,2,14,16,7,0,15,10,13,3,18,19,31,11],[40,44,26,36,22,30,32,37,47,51,20,21,23,24,29,33],[34,35,38,41,42,45,48,50,58,25,28,46,53,55,56,62],[128,150,27,39,43,49,52,54,60,61,68,70,83,110,132,57],[59,63,64,65,66,67,69,72,73,74,76,82,84,85,86,87],[88,89,90,94,95,96,97,102,106,107,108,109,111,112,116,131],[133,71,75,77,78,79,80,81,91,92,93,98,100,101,103,114],[115,117,118,119,121,122,123,124,125,127,129,130,134,136,138,139],[141,142,143,144,147,148,149,151,153,1,4,8,12,99,104,105],[113,120,126,135,137,140,145,146,152,154,155,156,157,158,159,160],[161,162,163,164,165,166,167,168,169,17]]
def s29_d_2 : List (List Nat) := [[w86,w2,w87],[w88,w89,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [7]) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 2 = s29_d_2.length := rfl
def s29_d_3_0 : List (List Nat) := [[w5,w21,w9,w87],[w0,w90,w21,w38],[w0,w39,w21,w91],[w4,w39,w21,w87],[w92,w0,w21,w38],[w0,w93,w21,w38],[w0,w39,w21,w87],[w0,w94,w21,w38],[w95,w0,w21,w38],[w0,w96,w21,w38],[w97,w1,w21,w38],[w0,w98,w21,w38],[w99,w4,w39,w87],[w4,w90,w2,w87],[w4,w98,w2,w87],[w100,w101,w2,w9],[w92,w4,w2,w87],[w102,w4,w2,w87],[w103,w1,w2,w87],[w4,w93,w2,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3_0 : LevelN true s29_T 3 s29_d_3_0 := levelStep_fast (nl := 2) (nx := s29_x_2) (decHints s29_P 5 [467990391]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3_1 : List (List Nat) := [[w4,w104,w2,w87],[w0,w86,w2,w38],[w5,w90,w2,w87],[w105,w1,w2,w87],[w5,w93,w2,w87],[w106,w0,w2,w38],[w107,w89,w2,w87],[w92,w0,w89,w38],[w108,w0,w89,w2],[w0,w109,w2,w38],[w97,w89,w2,w38],[w110,w0,w2,w87],[w111,w1,w2,w87],[w102,w0,w101,w2],[w112,w0,w101,w87],[w0,w113,w2,w87],[w114,w1,w2,w87],[w115,w93,w2,w87],[w105,w93,w2,w87],[w0,w116,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3_1 : LevelN true s29_T 3 s29_d_3_1 := levelStep_fast (nl := 2) (nx := s29_x_2) (decHints s29_P 5 [188164891]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3_2 : List (List Nat) := [[w0,w113,w21,w38],[w117,w0,w113,w38],[w0,w113,w2,w118],[w0,w119,w120,w38],[w121,w0,w119,w38],[w0,w122,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3_2 : LevelN true s29_T 3 s29_d_3_2 := levelStep_fast (nl := 2) (nx := s29_x_2) (decHints s29_P 2 [119]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3 : List (List Nat) := (s29_d_3_0 ++ (s29_d_3_1 ++ s29_d_3_2))
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := (LevelN_append s29_l_3_0 (LevelN_append s29_l_3_1 s29_l_3_2))
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 46 = s29_d_3.length := rfl
def s29_d_4_0 : List (List Nat) := [[w5,w0,w21,w9,w38],[w5,w4,w2,w9,w87],[w0,w1,w21,w123,w38],[w0,w1,w21,w9,w91],[w124,w0,w1,w21,w9],[w4,w1,w21,w9,w87],[w4,w0,w39,w21,w38],[w0,w125,w21,w9,w38],[w0,w89,w2,w9,w38],[w0,w39,w2,w21,w38],[w126,w0,w1,w21,w38],[w0,w1,w21,w127,w38],[w0,w1,w21,w9,w87],[w128,w0,w1,w21,w9],[w0,w89,w21,w9,w38],[w0,w39,w21,w38],[w129,w0,w1,w21,w38],[w130,w0,w1,w21,w38],[w131,w0,w39,w2,w38],[w99,w0,w1,w9,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_0 : LevelN true s29_T 4 s29_d_4_0 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 38 [17650090704029561271,2061372150018157324,3206219280652639019,31592252526001015]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_1 : List (List Nat) := [[w99,w124,w0,w1,w9],[w99,w4,w1,w9,w87],[w99,w4,w0,w39,w38],[w99,w0,w1,w9,w87],[w128,w99,w0,w1,w9],[w4,w1,w2,w123,w87],[w4,w0,w90,w2,w38],[w4,w0,w39,w2,w91],[w4,w1,w2,w127,w87],[w4,w0,w39,w2,w87],[w130,w4,w1,w2,w87],[w100,w1,w2,w9,w87],[w4,w125,w2,w9,w87],[w4,w39,w2,w87],[w4,w101,w2,w9,w87],[w126,w4,w1,w2,w87],[w132,w4,w1,w2,w87],[w4,w0,w94,w2,w38],[w92,w4,w0,w2,w38],[w103,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_1 : LevelN true s29_T 4 s29_d_4_1 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 44 [442113327875407439,13488477422672131643,17346371267329310815,14751737720266408709,153229863021591]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_2 : List (List Nat) := [[w4,w0,w93,w2,w38],[w133,w0,w1,w2,w38],[w4,w97,w1,w2,w38],[w4,w0,w98,w2,w38],[w5,w0,w90,w2,w38],[w134,w5,w1,w2,w87],[w5,w1,w2,w127,w87],[w130,w5,w1,w2,w87],[w135,w5,w2,w9,w87],[w5,w101,w2,w9,w87],[w126,w5,w1,w2,w87],[w132,w5,w1,w2,w87],[w105,w0,w1,w2,w38],[w5,w0,w93,w2,w38],[w136,w0,w1,w2,w38],[w5,w97,w1,w2,w38],[w137,w0,w2,w9,w87],[w137,w128,w0,w2,w9],[w138,w0,w1,w9,w38],[w139,w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_2 : LevelN true s29_T 4 s29_d_4_2 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 17 [13525365280014885312,172127735787749]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_3 : List (List Nat) := [[w0,w1,w2,w140,w9],[w0,w89,w2,w127,w38],[w0,w90,w2,w7,w38],[w0,w1,w141,w7,w38],[w142,w0,w1,w7,w38],[w107,w1,w2,w7,w87],[w107,w0,w89,w2,w38],[w0,w89,w2,w9,w87],[w128,w0,w89,w2,w9],[w0,w89,w39,w2,w38],[w56,w0,w89,w2,w38],[w0,w89,w2,w143,w38],[w144,w0,w89,w2,w38],[w0,w145,w89,w2,w38],[w146,w0,w89,w2,w38],[w0,w89,w147,w2,w38],[w126,w0,w89,w2,w38],[w0,w89,w2,w148,w38],[w130,w0,w89,w2,w38],[w144,w16,w0,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_3 : LevelN true s29_T 4 s29_d_4_3 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 15 [15765321571493780753,198031728]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_4 : List (List Nat) := [[w92,w0,w1,w7,w38],[w149,w0,w1,w2,w38],[w150,w0,w1,w2,w38],[w0,w93,w2,w7,w38],[w0,w1,w2,w151,w38],[w97,w1,w2,w7,w38],[w0,w1,w2,w152,w38],[w17,w0,w153,w2,w38],[w0,w1,w2,w154,w155],[w107,w0,w1,w2,w155],[w0,w39,w1,w2,w155],[w0,w1,w147,w2,w155],[w17,w8,w128,w1,w9],[w17,w0,w90,w2,w38],[w17,w107,w1,w2,w87],[w0,w1,w156,w2,w38],[w17,w0,w93,w2,w38],[w157,w0,w1,w2,w38],[w17,w97,w1,w2,w38],[w0,w90,w1,w2,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_4 : LevelN true s29_T 4 s29_d_4_4 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 16 [6919225282254724012,5978880]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_5 : List (List Nat) := [[w0,w90,w2,w87],[w0,w1,w141,w2,w87],[w0,w1,w2,w158,w38],[w135,w0,w90,w2,w38],[w0,w90,w94,w2,w38],[w0,w90,w2,w159,w38],[w160,w0,w90,w2,w38],[w161,w0,w1,w2,w38],[w110,w0,w2,w38],[w142,w0,w1,w2,w87],[w0,w97,w1,w2,w87],[w107,w0,w101,w2,w87],[w0,w98,w1,w2,w87],[w0,w1,w162,w2,w87],[w135,w0,w39,w2,w87],[w0,w1,w94,w2,w87],[w92,w0,w1,w2,w87],[w102,w0,w1,w2,w87],[w0,w39,w101,w2,w87],[w0,w163,w101,w2,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_5 : LevelN true s29_T 4 s29_d_4_5 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 25 [779205942043476795,16951187007928533179,965587]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_6 : List (List Nat) := [[w0,w101,w147,w2,w87],[w0,w1,w2,w164,w87],[w165,w0,w1,w2,w87],[w0,w166,w1,w2,w87],[w166,w1,w2,w87],[w0,w93,w1,w2,w87],[w0,w93,w2,w87],[w0,w104,w1,w2,w87],[w0,w1,w167,w2,w87],[w128,w168,w1,w2,w9],[w128,w169,w1,w2,w9],[w169,w0,w39,w2,w38],[w135,w0,w93,w2,w38],[w135,w0,w94,w2,w38],[w170,w0,w1,w2,w38],[w135,w0,w98,w2,w38],[w0,w111,w1,w2,w38],[w0,w113,w2,w164,w38],[w0,w113,w2,w38],[w114,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_6 : LevelN true s29_T 4 s29_d_4_6 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 30 [14751758695218860829,6851654839500526297,15352732242480742641,52653]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_7 : List (List Nat) := [[w0,w1,w171,w2,w38],[w115,w0,w93,w2,w38],[w0,w93,w171,w2,w38],[w172,w0,w93,w2,w38],[w105,w0,w93,w2,w38],[w0,w119,w2,w38],[w0,w173,w1,w2,w38],[w0,w174,w2,w38],[w175,w0,w1,w2,w38],[w0,w1,w176,w2,w38],[w0,w1,w2,w177,w38],[w178,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_7 : LevelN true s29_T 4 s29_d_4_7 := levelStep_fast (nl := 46) (nx := s29_x_3) (decHints s29_P 22 [17124441729857360320,27285554834351693]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4 : List (List Nat) := (((s29_d_4_0 ++ s29_d_4_1) ++ (s29_d_4_2 ++ s29_d_4_3)) ++ ((s29_d_4_4 ++ s29_d_4_5) ++ (s29_d_4_6 ++ s29_d_4_7)))
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := (LevelN_append (LevelN_append (LevelN_append s29_l_4_0 s29_l_4_1) (LevelN_append s29_l_4_2 s29_l_4_3)) (LevelN_append (LevelN_append s29_l_4_4 s29_l_4_5) (LevelN_append s29_l_4_6 s29_l_4_7)))
def s29_x_4 := toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4 : 152 = s29_d_4.length := by decide +kernel
def s29_d_5_0 : List (List Nat) := [[w5,w4,w0,w2,w9,w38],[w4,w0,w1,w21,w9,w38],[w0,w1,w2,w21,w9,w38],[w0,w1,w21,w9,w38],[w131,w0,w1,w2,w9,w38],[w99,w4,w0,w1,w9,w38],[w99,w0,w1,w9,w38],[w4,w0,w1,w2,w123,w38],[w4,w0,w1,w2,w9,w91],[w0,w1,w2,w9,w91],[w124,w4,w0,w1,w2,w9],[w4,w0,w1,w2,w127,w38],[w4,w0,w1,w2,w9,w87],[w4,w1,w2,w9,w38,w87],[w4,w1,w2,w9,w87],[w74,w4,w1,w2,w9,w38],[w128,w4,w0,w1,w2,w9],[w4,w0,w125,w2,w9,w38],[w4,w0,w39,w2,w38],[w126,w4,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 187 [11172480362908162833,143156240962038812,14382732749940441529,292899767365105556,2460576008419944843,15015335076370696392,246223549120956089,561176665413337904,14607056850452204043,1918774443999540488,15038536810109254595,2104233481599139018,11578926420052876499,13911644198711127163,1237833238780889042,4682076553841716657,124657847744]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w130,w4,w0,w1,w2,w38],[w0,w1,w2,w179,w9,w38],[w180,w0,w1,w2,w9,w38],[w134,w5,w0,w1,w2,w38],[w5,w0,w1,w2,w127,w38],[w5,w0,w1,w2,w9,w87],[w5,w1,w2,w9,w38,w87],[w5,w1,w2,w9,w87],[w74,w5,w1,w2,w9,w38],[w5,w128,w0,w1,w2,w9],[w135,w5,w0,w2,w9,w38],[w126,w5,w0,w1,w2,w38],[w130,w5,w0,w1,w2,w38],[w17,w0,w1,w2,w9,w38],[w137,w0,w1,w2,w9,w38],[w137,w0,w2,w9,w38],[w0,w1,w2,w9,w69],[w19,w0,w1,w7,w9,w38],[w19,w0,w1,w2,w9,w87],[w128,w19,w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 102 [1999671270167086351,1085755589768841136,1094659968070603991,3715736875532759736,3461925675245713935,17365144521394425618,2882589705423884224,9378784101283103272,16209564437217159168,794655586011066192]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w17,w0,w1,w7,w9,w38],[w0,w1,w2,w7,w127,w38],[w107,w0,w1,w2,w7,w38],[w0,w1,w2,w7,w9,w87],[w128,w0,w1,w2,w7,w9],[w0,w89,w1,w2,w9,w38],[w0,w89,w2,w7,w9,w38],[w0,w89,w2,w9,w38],[w16,w0,w2,w7,w9,w38],[w0,w39,w1,w2,w7,w38],[w56,w0,w1,w2,w7,w38],[w0,w1,w147,w2,w7,w38],[w126,w0,w1,w2,w7,w38],[w0,w1,w2,w143,w7,w38],[w144,w0,w1,w2,w7,w38],[w0,w1,w2,w7,w148,w38],[w130,w0,w1,w2,w7,w38],[w0,w22,w1,w2,w9,w38],[w0,w1,w2,w7,w9,w38],[w17,w0,w1,w2,w181,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 89 [139642579639706353,3611624053748600577,2274345302577323781,2279656075562144244,16356281767451107825,17400679676623585071,654182559396151217,17455692610595279345,17806969138843230145,17536739044750860209,5039634640347861409]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_3 : List (List Nat) := [[w17,w0,w1,w2,w154,w38],[w17,w0,w1,w2,w9,w155],[w0,w1,w2,w9,w155],[w17,w0,w1,w2,w182,w9],[w17,w8,w0,w1,w9,w38],[w17,w0,w1,w2,w127,w38],[w17,w107,w0,w1,w2,w38],[w17,w0,w1,w2,w9,w87],[w17,w128,w0,w1,w2,w9],[w17,w0,w39,w1,w2,w38],[w56,w17,w0,w1,w2,w38],[w17,w0,w1,w147,w2,w38],[w126,w17,w0,w1,w2,w38],[w17,w0,w1,w2,w148,w38],[w130,w17,w0,w1,w2,w38],[w3,w0,w1,w2,w9,w38],[w8,w0,w1,w2,w9,w87],[w8,w128,w0,w1,w2,w9],[w0,w1,w2,w127,w87],[w135,w0,w1,w2,w127,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_3 : LevelN true s29_T 5 s29_d_5_3 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 94 [63602405981671920,17655311619099750175,1017568526665388016,12718994583790617135,1221022553655419120,4895763539962228832,2324753532231882246,8138235488536385552,17753197698363621381,162686365098115]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_4 : List (List Nat) := [[w0,w90,w1,w2,w38],[w0,w90,w2,w38],[w0,w1,w141,w2,w38],[w142,w0,w1,w2,w38],[w107,w0,w1,w2,w87],[w0,w101,w1,w2,w9,w38],[w0,w101,w2,w9,w38],[w183,w0,w1,w2,w9,w38],[w0,w1,w2,w148,w87],[w130,w0,w1,w2,w87],[w0,w125,w1,w2,w9,w87],[w135,w0,w1,w2,w9,w87],[w0,w39,w1,w2,w87],[w56,w0,w1,w2,w87],[w0,w101,w1,w2,w9,w87],[w0,w101,w2,w9,w87],[w184,w0,w2,w9,w87],[w0,w1,w147,w2,w87],[w126,w0,w1,w2,w87],[w0,w1,w185,w2,w9,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_4 : LevelN true s29_T 5 s29_d_5_4 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 234 [2454468665862613777,4569763908226585088,8354179589319106842,1251440787212673024,1432377717977721903,4548669708797604129,17525143202472198238,7651637705327128336,4684947179451337315,419967276333008435,580889861141038320,17514376857814615104,5715595915704513874,14395850163248977,18145059386139280133,17579427119863104928,16376323336842075978,4968372221325817410,747404037870276613,598825861959185743,18109369091741189]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_5 : List (List Nat) := [[w183,w0,w1,w2,w9,w87],[w0,w1,w2,w186,w87],[w132,w0,w1,w2,w87],[w0,w187,w1,w2,w9,w38],[w0,w1,w2,w73,w9,w38],[w0,w1,w2,w9,w87],[w128,w0,w125,w1,w2,w9],[w135,w128,w0,w1,w2,w9],[w0,w1,w188,w2,w9,w38],[w14,w0,w1,w2,w9,w38],[w0,w168,w1,w2,w9,w38],[w169,w0,w1,w2,w9,w38],[w135,w0,w1,w2,w189,w38],[w135,w0,w39,w2,w38],[w126,w135,w0,w1,w2,w38],[w130,w135,w0,w1,w2,w38],[w0,w1,w94,w2,w38],[w92,w0,w1,w2,w38],[w0,w190,w1,w2,w9,w38],[w191,w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_5 : LevelN true s29_T 5 s29_d_5_5 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 143 [28486374886093648,18218481469949411421,22574077546070192,5734472155669017605,5693693427452676874,15110977867012382985,14191371297072937142,7860102005250535665,6138175475686509919,17294434237156467697,17383050209753371365,1172433511321498115,4352]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_6 : List (List Nat) := [[w0,w1,w2,w192,w9,w38],[w0,w1,w2,w164,w38],[w0,w166,w1,w2,w38],[w0,w93,w1,w2,w38],[w0,w93,w2,w38],[w48,w0,w1,w2,w9,w38],[w193,w0,w1,w2,w9,w38],[w0,w194,w1,w2,w9,w38],[w0,w195,w1,w2,w9,w38],[w57,w0,w1,w2,w9,w38],[w0,w196,w1,w2,w9,w38],[w0,w196,w2,w9,w38],[w0,w1,w2,w197,w38],[w198,w0,w1,w2,w38],[w0,w97,w1,w2,w38],[w0,w98,w1,w2,w38],[w0,w1,w162,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_6 : LevelN true s29_T 5 s29_d_5_6 := levelStep_fast (nl := 152) (nx := s29_x_4) (decHints s29_P 181 [8067619651910181377,454587924822753552,1091823847038981872,1229490735815925184,8013857573573562880,163240364557162228,1648360142976091376,292735092491550980,5414651338453830401,8572056534544946242,1301866224499565073,15933173701525182831,17293924837360925967,18117717817857675174,1230081932192247232,8007473747951947087,69645]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := ((s29_d_5_0 ++ (s29_d_5_1 ++ s29_d_5_2)) ++ ((s29_d_5_3 ++ s29_d_5_4) ++ (s29_d_5_5 ++ s29_d_5_6)))
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append s29_l_5_0 (LevelN_append s29_l_5_1 s29_l_5_2)) (LevelN_append (LevelN_append s29_l_5_3 s29_l_5_4) (LevelN_append s29_l_5_5 s29_l_5_6)))
def s29_x_5 := toC16 s29_d_5
set_option maxHeartbeats 0 in
theorem s29_n_5 : 137 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := [[w4,w0,w1,w2,w9,w38],[w5,w0,w1,w2,w9,w38],[w19,w0,w1,w2,w9,w38],[w0,w1,w2,w7,w9,w38],[w17,w0,w1,w2,w9,w38],[w8,w0,w1,w2,w9,w38],[w0,w1,w2,w127,w38],[w107,w0,w1,w2,w38],[w0,w1,w2,w9,w38,w87],[w0,w1,w2,w9,w87],[w74,w0,w1,w2,w9,w38],[w128,w0,w1,w2,w9],[w0,w125,w1,w2,w9,w38],[w135,w0,w1,w2,w9,w38],[w0,w39,w1,w2,w38],[w56,w0,w1,w2,w38],[w40,w0,w1,w2,w9,w38],[w0,w1,w147,w2,w38],[w126,w0,w1,w2,w38],[w0,w1,w2,w9,w38,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 137) (nx := s29_x_5) (decHints s29_P 705 [2061255527352048401,15310833424087651010,12327409571281828935,1779222484890729275,15137074538162622881,306262473179211192,985280740973416731,16946132446948868571,9326185353908514,2508507521445007648,3253888287058941982,10727255269594770882,1086970052538753273,1130682570893823769,4900198698217202416,8282429442778714352,1814669210003902428,2309272708896665345,17446683208495144924,3418784206530289457,2518340205307683581,2243360237576913170,2895374283169563168,1103648660823746594,17374888057911709985,72077793273250225,16213270782731620368,2296134188444754936,6126550603366617217,23327513657127856,5855032690544472131,15127595955548865536,12978812281308705248,2449628183978523578,3412130895255583,3386743157230092063,17673236833262251857,8355380446471585875,17371510100498351093,4689687577234764947,360358682754331632,795831730463256069,3317216899956477915,3316057513434792949,2408350750832991749,72379618543268337,6745021296312127556,16213245570422095707,17307081716121224193,17371704362923856595,10024468851864039728,2374813457969021409,2166282102979302661,16213487546446779439,2675135042812043522,17590503658481594112,82248916054438948,135390633119703297,18090714586225565953,1215432062064198241,1360269537682194478,4467871430638239760,11011613023605195,1157446059681645359,397711254220985056,5849617364132567903,69075201]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w79,w0,w1,w2,w9,w38],[w0,w1,w2,w148,w38],[w130,w0,w1,w2,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 137) (nx := s29_x_5) (decHints s29_P 100 [5710864788737017332,18319092096218362,9358794503186567237,4810161924537615,127490640463269151,77371353077911838,1259900817900440911,1017532239180788428,135125650082042368]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := (s29_d_6_0 ++ s29_d_6_1)
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append s29_l_6_0 s29_l_6_1)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 23 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 23) (nx := s29_x_6) (decHints s29_P 50 [80109373441642779,4327897496126492716,1158763328820195755,8992282777494491484,24428711184]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 1521958495331489072
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (14757395258967641292,4,[2,0,3,4],false) := mkSlice (w := 2) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (12297829382473034410,5,[3,1,2,4],false) := mkSlice (w := 1) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (71777214294589695,5,[1,0,2,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (18446462603027742720,4,[1,3,0,2],true) := mkSlice (w := 16) s30_B s14_B s14_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false),(14355442858917939,4,[0,2,4],false),(47851476196393130,4,[1,2,4],false),(23925738098196565,3,[1,2,4],false),(281470681808895,5,[0,1,3,2],false),(14757395258967641292,4,[2,0,3,4],false),(868082074056920076,3,[0,3,4],false),(12297829382473034410,5,[3,1,2,4],false),(71777214294589695,5,[1,0,2,4],false),(93823560602965,3,[1,2,3],false),(18446462603027742720,4,[1,3,0,2],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(1,1,3)]),(0,[(1,1,3),(2,1,2)]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[(3,0,2)]),(1,[(0,0,2)]),(0,[]),(2,[(3,0,1)]),(0,[(1,0,2)]),(5,[]),(6,[]),(7,[(3,1,2)]),(0,[(2,1,2)]),(0,[(3,2,3)]),(4,[(3,1,3)]),(0,[(1,1,3)]),(8,[(3,0,2)]),(0,[(3,1,3)]),(7,[]),(9,[]),(4,[]),(8,[]),(10,[]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,10,12,16,17,18,19,20,24,26],[0,1,2,6,7,11,13,14,21,22,23,25,27,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,1024,4096,65536,131072,262144,524288,1048576,16777216,67108864]
def s30_QM : List Nat := [1,2,4,64,128,2048,8192,16384,2097152,4194304,8388608,33554432,134217728,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 29 29 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[3,22,21,7,19,11,23,10,0,16,17,4,12,15,32,33],[30,31,18,29,2,8,36,37,38,39,6,34,35,40,45,46],[20,41,42,43,44,47,26,48,1,5,9,13,14,24,25,27],[28,49,50,51,52,53,54]]
def s30_d_3 : List (List Nat) := [[w20,w199,w2,w200],[w20,w82,w2,w200],[w201,w20,w202,w9],[w203,w82,w2,w200],[w201,w202,w1,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 5 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w20,w0,w73,w9,w38],[w20,w199,w2,w9,w38],[w20,w0,w2,w204,w200],[w20,w82,w2,w9,w38],[w20,w0,w2,w10,w200],[w20,w202,w2,w9,w38],[w201,w20,w0,w9,w38],[w20,w202,w2,w9,w200],[w20,w0,w205,w9,w200],[w201,w20,w0,w9,w200],[w203,w82,w2,w9,w38],[w82,w1,w2,w10,w200],[w82,w1,w2,w200],[w203,w0,w2,w10,w200],[w202,w1,w2,w10,w38],[w202,w1,w2,w10,w200],[w0,w1,w205,w10,w200],[w201,w0,w1,w10,w200],[w201,w202,w1,w2,w9],[w0,w206,w2,w9,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 5) (nx := s30_x_3) (decHints s30_P 29 [7740381387260737675,11235367266010503995,5441685015621777499,19307]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 20 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w0,w30,w2,w9,w38],[w17,w20,w0,w2,w9,w38],[w0,w1,w2,w73,w9,w38],[w74,w20,w0,w2,w9,w38],[w20,w207,w0,w2,w9,w38],[w20,w0,w2,w9,w204,w38],[w20,w0,w2,w9,w38,w76],[w20,w0,w2,w9,w10,w38],[w20,w0,w2,w9,w38,w59],[w20,w0,w2,w9,w38,w200],[w20,w0,w2,w9,w200],[w130,w20,w0,w2,w9],[w82,w1,w2,w9,w10,w38],[w82,w1,w2,w9,w38],[w203,w0,w2,w9,w10,w38],[w203,w0,w2,w9,w38],[w0,w1,w2,w10,w38,w200],[w0,w1,w2,w10,w200],[w60,w0,w2,w9,w38],[w208,w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 99 [9622912073883953971,15326228579045022555,12280077219393548481,3147379222921329579,3236851848421292587,12934345576211520256,9855506162998823614,16720106226859376674,3684591266017608881,398006]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w0,w1,w2,w9,w209,w38],[w202,w1,w2,w9,w38],[w201,w0,w1,w2,w9,w38],[w202,w1,w2,w9,w200],[w0,w1,w205,w2,w9,w200],[w201,w0,w1,w2,w9,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 20) (nx := s30_x_4) (decHints s30_P 43 [6956949796557622038,792827811914514524,14654902718409997056,346138089196633106]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 26 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w19,w0,w1,w2,w9,w38],[w17,w0,w1,w2,w9,w38],[w74,w0,w1,w2,w9,w38],[w20,w0,w2,w9,w38],[w0,w1,w2,w9,w10,w38],[w126,w0,w1,w2,w9,w38],[w0,w1,w2,w9,w38,w59],[w79,w0,w1,w2,w9,w38],[w0,w1,w2,w9,w38,w200],[w0,w1,w2,w9,w200],[w130,w0,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 26) (nx := s30_x_5) (decHints s30_P 332 [2693733124746474309,8120910420811728196,7359163353126713227,3756008354850559298,4774959102850454391,5436327436482198852,13054653047178556211,1957688884739552689,3124568754960866107,13835339719970307514,13514119167787157446,5843922749440639765,172862008767631841,168358668175618116,820251158035879248,7437472899557348452,3224965624583496364,6255818978942993493,7196772417277350481,8298325260185633917,16252741542150749299,72586862875775521,2202790092975759517,2385736181885258769,12817629373420937696,1578287847]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 11 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w0,w1,w2,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 11) (nx := s30_x_6) (decHints s30_P 33 [12980504511465959907,1208285618194539334,1058941558648975810]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def stop_T : Nat := 70429706950948722
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,8,24),(5,19,51)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (65535,6,[1,0,2,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,3,0,2],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (868082074056920076,6,[0,4,5,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829379609722880,3,[4,3,1],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (217020518514230019,3,[4,3,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829382473034410,4,[5,4,3,1],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395255531667456,7,[3,0,4,2],false) := mkSlice (w := 34) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,3,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1431655765,5,[4,1,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085102592571150095,7,[1,4,5,3,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,3,4,5,2],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681743360,6,[1,0,2,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,0,4,1,3],true) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1229782938247303441,3,[4,3,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (252645135,5,[1,4,0,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3435973836,5,[0,4,3,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (858993459,4,[4,3,0,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11068046444225730969,7,[0,4,3,5,2],false) := mkEqSlice (src := 0) (dst := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (723401728380766730,4,[5,4,3,1],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,3,4,0,2],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,1,3,2],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1085102592318504960,6,[1,4,3,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17298308644996116495,6,[1,4,2,5,0],false) := mkEqSlice (src := 2) (dst := 3) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,4,3,1],true) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71776119077928960,4,[1,5,0,2],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (57421771435671756,4,[0,4,5,2],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (12297735558912431445,8,[1,0,3,5,2],false) := mkEqSlice (src := 0) (dst := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757170082422194176,4,[3,0,5,2],false) := mkSlice (w := 18) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71777214294589695,5,[1,4,5,0,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14106333703424951235,8,[3,4,1,5,0],false) := mkEqSlice (src := 1) (dst := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4294967295,8,[1,4,3,0,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
def stop_Z : List SliceD := [(65535,6,[1,0,2,3],false),(3689348813882916864,4,[4,3,0,2],false),(93823560602965,4,[1,2,3],false),(868082074056920076,6,[0,4,5,3],false),(12297829379609722880,3,[4,3,1],true),(217020518514230019,3,[4,3,0],false),(12297829382473034410,4,[5,4,3,1],true),(14757395255531667456,7,[3,0,4,2],false),(4919131752989213764,4,[4,3,2],false),(1431655765,5,[4,1,3,2],false),(1085102592571150095,7,[1,4,5,3,0],false),(14757395258967641292,8,[0,3,4,5,2],false),(281470681743360,6,[1,0,2,3],false),(17361641481138401520,6,[5,0,4,1,3],true),(1229782938247303441,3,[4,3,2],false),(252645135,5,[1,4,0,3],false),(3435973836,5,[0,4,3,2],false),(858993459,4,[4,3,0,2],false),(11068046444225730969,7,[0,4,3,5,2],false),(723401728380766730,4,[5,4,3,1],true),(18446744069414584320,8,[1,3,4,0,2],false),(6148914689804861440,5,[4,1,3,2],false),(1085102592318504960,6,[1,4,3,0],false),(17298308644996116495,6,[1,4,2,5,0],false),(11574427654092267680,4,[5,4,3,1],true),(71776119077928960,4,[1,5,0,2],false),(57421771435671756,4,[0,4,5,2],false),(12297735558912431445,8,[1,0,3,5,2],false),(14757170082422194176,4,[3,0,5,2],false),(71777214294589695,5,[1,4,5,0,2],false),(14106333703424951235,8,[3,4,1,5,0],false),(4294967295,8,[1,4,3,0,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,3),(1,1,2)]),(1,[(1,2,3)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(3,[(0,0,1),(0,4,2)]),(4,[]),(5,[]),(6,[]),(7,[(1,1,3),(1,0,1)]),(8,[(3,0,1)]),(9,[(3,0,2)]),(10,[(3,3,4),(0,0,4)]),(10,[(2,2,3),(0,0,4)]),(10,[(0,1,2),(0,0,4)]),(9,[(0,1,2)]),(3,[(1,0,3),(0,4,2)]),(11,[(1,0,1),(1,0,4)]),(10,[(2,2,3),(3,0,4)]),(10,[(0,1,2),(3,0,4)]),(12,[(1,1,2),(1,1,3)]),(13,[(1,1,4)]),(11,[(1,0,4)]),(14,[]),(13,[(2,0,4)]),(3,[(1,0,3)]),(15,[(0,0,2)]),(16,[(1,0,3)]),(13,[(0,0,2),(3,5,1)]),(13,[(0,0,2),(3,5,3)]),(9,[]),(15,[]),(0,[(1,1,2)]),(17,[(1,2,3)]),(7,[(1,0,1),(2,4,2)]),(0,[(1,1,3),(0,4,0)]),(18,[(1,0,4)]),(10,[(0,0,4)]),(13,[(1,1,4),(0,5,3)]),(19,[]),(0,[]),(20,[]),(20,[(1,3,4)]),(11,[(1,0,4),(2,0,1)]),(13,[(2,1,4)]),(20,[(1,1,3),(1,3,4)]),(10,[]),(10,[(3,3,4)]),(0,[(1,1,2),(2,1,3)]),(3,[(0,0,3)]),(21,[]),(9,[(0,1,3)]),(7,[(3,0,1),(1,1,3)]),(20,[(3,1,3),(1,3,4)]),(22,[(0,0,3)]),(13,[]),(13,[(0,0,3)]),(13,[(0,0,2)]),(22,[(0,2,3)]),(10,[(0,1,2)]),(18,[(1,0,4),(2,5,2)]),(22,[(3,2,3)]),(7,[(2,1,3),(1,0,1)]),(0,[(3,1,2),(1,1,3)]),(23,[]),(24,[]),(25,[]),(26,[]),(12,[(1,1,3),(0,4,0)]),(7,[(1,0,1),(1,4,2)]),(11,[(1,0,1),(0,5,2)]),(27,[]),(28,[]),(12,[(1,1,3)]),(29,[]),(1,[]),(30,[(1,0,4)]),(31,[(1,2,3),(1,3,4)]),(30,[(3,0,4)]),(31,[(1,3,4),(0,5,2)]),(11,[]),(11,[(1,0,4),(2,5,1)]),(31,[(1,3,4),(2,5,2)]),(11,[(1,0,4),(2,5,2)]),(12,[(1,1,2)]),(10,[(3,1,4)]),(10,[(1,1,3)]),(30,[(1,0,1)]),(11,[(1,0,4),(1,1,2)]),(10,[(3,1,3)]),(30,[(2,0,1)]),(11,[(1,0,4),(2,1,2)]),(31,[(3,1,2),(1,3,4)]),(11,[(1,0,4),(3,0,1)]),(0,[(3,1,3),(1,1,2)]),(20,[(1,3,4),(1,2,3)]),(11,[(1,0,4),(1,0,2)]),(7,[(1,1,3)]),(20,[(1,1,2),(3,3,4)]),(20,[(2,1,2),(3,3,4)]),(0,[(2,1,2),(1,4,3)]),(11,[(2,0,4),(3,5,1)]),(0,[(2,1,2),(1,1,3)]),(0,[(3,1,2)]),(11,[(3,0,4),(3,0,1)]),(0,[(3,1,2),(3,1,3)]),(11,[(3,0,4),(1,0,2)]),(11,[(3,0,4),(1,1,2)]),(11,[(3,0,4),(2,1,2)]),(31,[(3,1,2),(3,3,4)]),(11,[(0,0,1),(1,5,4)]),(11,[(1,0,1),(0,0,1)]),(11,[(1,0,1),(1,0,2)]),(0,[(1,1,3)]),(11,[(1,0,1)]),(31,[(1,2,3),(0,5,0)]),(20,[(1,1,3),(0,5,0)]),(31,[(3,1,2),(1,2,3)]),(27,[(1,1,2)]),(0,[(2,1,3)]),(11,[(1,0,1),(2,5,2)]),(18,[]),(20,[(1,1,3),(2,5,2)]),(31,[(1,2,3),(2,5,1)]),(27,[(3,1,2)]),(11,[(2,0,1),(1,5,4)]),(0,[(2,1,3),(1,4,2)]),(11,[(2,0,1),(1,0,2)]),(0,[(3,1,3)]),(20,[(2,1,3),(1,5,2)]),(0,[(0,1,3)]),(20,[(1,2,3),(2,5,1)]),(11,[(1,1,4),(2,5,0)]),(20,[(1,1,4),(2,5,3)]),(31,[(1,2,4),(2,5,3)]),(10,[(0,1,3)]),(31,[(3,1,2),(1,2,4)]),(0,[(1,2,3)]),(20,[(1,1,4),(2,5,2)]),(31,[(1,2,4),(2,5,1)]),(20,[(2,1,4),(1,5,3)]),(31,[(2,2,4),(1,5,3)]),(0,[(3,2,3)]),(20,[(2,1,4),(1,5,2)]),(20,[(1,2,4),(2,5,3)]),(31,[(1,1,4),(0,5,2)]),(20,[(1,2,4),(0,5,1)]),(10,[(2,1,3)]),(31,[(1,1,4),(2,5,2)]),(20,[(1,2,4),(2,5,1)]),(20,[(1,1,2),(2,5,3)]),(20,[(1,1,2),(2,5,4)]),(20,[(2,1,2),(1,1,2)]),(11,[(2,1,2),(1,5,0)]),(20,[(2,1,2),(1,5,4)]),(31,[(1,3,4)]),(30,[]),(11,[(2,0,4)]),(0,[(2,1,2)]),(11,[(3,0,4)]),(31,[(3,3,4)]),(20,[(3,3,4)]),(11,[(0,0,1)]),(20,[(2,1,3)]),(31,[(1,2,3)]),(20,[(1,1,3)]),(11,[(2,0,1)]),(11,[(3,0,1)]),(31,[(2,2,3)]),(20,[(1,2,3)]),(11,[(1,0,2)]),(11,[(1,1,4)]),(27,[(1,2,4)]),(31,[(1,2,4)]),(20,[(1,1,4)]),(11,[(2,1,4)]),(31,[(2,2,4)]),(20,[(2,1,4)]),(11,[(1,2,4)]),(20,[(1,2,4)]),(11,[(1,1,2)]),(20,[(1,1,2)]),(11,[(2,1,2)]),(20,[(2,1,2)]),(31,[(3,1,2)]),(31,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,6,8,9,10,12,17,20,21,22,33,36,38,40,42,49,51,52,54,55],[0,2,3,11,14,16,18,19,23,24,25,26,28,30,32,34,35,39,43,46,50,57,58,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,64,256,512,1024,4096,131072,1048576,2097152,4194304,8589934592,68719476736,274877906944,1099511627776,4398046511104,562949953421312,2251799813685248,4503599627370496,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,4,8,2048,16384,65536,262144,524288,8388608,16777216,33554432,67108864,268435456,1073741824,4294967296,17179869184,34359738368,549755813888,8796093022208,70368744177664,1125899906842624,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 185 185 134217727 20 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,39,7,45,54,38,65,31,5,24,21,1,8,79,40,0],[73,16,49,10,3,20,14,2,41,70,64,42,102,43,50,112],[83,44,48,30,66,53,46,88,119,85,192,90,113,154,190,34],[52,191,87,189,194,74,76,121,186,193,221,22,242,244,71,201],[203,92,93,187,188,196,202,204,211,213,216,229,245,35,124,185],[195,197,205,210,223,235,237,95,97,98,114,115,122,127,184,199],[207,208,209,212,217,220,19,230,231,253,256,264,136,158,162,170],[12,13,198,200,214,215,222,226,228,232,233,234,25,243,246,247],[248,249,254,47,281,293,60,118,179,181,11,206,218,224,225,227],[236,23,238,239,241,251,252,255,257,258,260,261,262,36,267,268],[57,305,69,72,80,155,156,165,219,26,240,250,33,263,37,270],[271,287,296,297,304,62,81,96,120,163,164,167,168,174,27,28],[259,265,266,269,272,276,277,279,282,283,284,286,288,289,290,291],[292,294,295,298,300,301,302,303,306,309,310,311,313,317,318,63],[319,320,67,84,107,129,141,149,159,160,161,166,172,173,175,176],[177,180,182,6,9,51,273,274,275,278,56,280,285,299,59,307],[308,312,314,315,316,323,68,331,77,86,89]]
def stop_d_3 : List (List Nat) := [[w210,w211,w7,w9],[w212,w144,w127,w38],[w213,w144,w89,w38],[w211,w214,w90,w215],[w216,w211,w7,w9],[w216,w217,w7,w9],[w218,w217,w144,w89],[w212,w217,w144,w0],[w144,w89,w219,w38],[w210,w217,w7,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 10 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w218,w217,w144,w1,w2],[w220,w217,w144,w0,w2],[w211,w221,w1,w7,w9],[w211,w1,w7,w9,w222],[w144,w223,w89,w127,w38],[w144,w224,w89,w127,w38],[w225,w144,w89,w127,w38],[w144,w89,w127,w226,w38],[w214,w89,w127,w38,w215],[w212,w7,w9,w127,w38],[w213,w89,w7,w9,w38],[w227,w90,w7,w9,w228],[w211,w227,w90,w7,w9],[w214,w90,w127,w38,w215],[w211,w90,w7,w148,w215],[w224,w90,w7,w9,w228],[w211,w224,w90,w7,w9],[w229,w90,w9,w228,w215],[w211,w90,w7,w9,w226],[w211,w90,w7,w230,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 10) (nx := stop_x_3) (decHints stop_P 13 [14689910208194682699,637557937639264011]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w211,w90,w7,w9,w231],[w216,w7,w9,w127,w38],[w213,w90,w7,w9,w38],[w232,w7,w9,w38,w233],[w234,w90,w7,w9,w38],[w90,w7,w235,w38,w215],[w90,w7,w236,w38,w215],[w214,w90,w9,w38,w215],[w217,w90,w7,w9,w226],[w90,w237,w7,w9,w38],[w216,w7,w9,w38],[w238,w90,w7,w9,w38],[w90,w7,w9,w38,w239],[w220,w143,w7,w127,w38],[w213,w1,w143,w7,w38],[w144,w1,w237,w127,w38],[w144,w89,w240,w127,w38],[w220,w144,w7,w127,w38],[w238,w144,w1,w127,w38],[w213,w144,w1,w7,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 10) (nx := stop_x_3) (decHints stop_P 22 [836432629730089869,15686231789286656829,9292260652587462835]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w220,w217,w7,w9,w127],[w217,w213,w1,w7,w9],[w90,w240,w7,w9,w228],[w220,w211,w7,w9,w127],[w211,w213,w1,w7,w9],[w241,w211,w7,w9,w127],[w211,w90,w240,w7,w9],[w211,w242,w1,w7,w9],[w211,w243,w1,w7,w9],[w244,w144,w0,w89,w215],[w144,w245,w4,w38,w215],[w144,w0,w89,w246,w38],[w144,w0,w89,w9,w247],[w144,w89,w123,w38,w215],[w144,w0,w89,w222,w38],[w144,w0,w89,w248,w38],[w144,w0,w89,w9,w249],[w217,w144,w0,w89,w226],[w144,w0,w89,w9,w250],[w218,w144,w89,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 10) (nx := stop_x_3) (decHints stop_P 18 [5425585470498884413,16057862018757791117,6]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w212,w144,w0,w9,w38],[w144,w0,w89,w38,w239],[w144,w0,w89,w251,w38],[w218,w217,w89,w7,w9],[w212,w217,w0,w7,w9],[w89,w7,w9,w219,w38],[w218,w217,w1,w143,w7],[w220,w217,w0,w143,w7],[w1,w143,w7,w219,w38],[w218,w1,w7,w9,w252],[w220,w0,w7,w9,w252],[w218,w217,w144,w1,w7],[w220,w217,w144,w0,w7],[w238,w217,w144,w0,w1],[w144,w1,w7,w219,w38],[w217,w253,w7,w9,w226],[w217,w221,w1,w7,w9],[w220,w217,w254,w7,w9],[w216,w217,w0,w2,w9],[w210,w217,w0,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 10) (nx := stop_x_3) (decHints stop_P 19 [7911677806141897949,11357316976961387772,10304843]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 80 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w224,w90,w2,w7,w9,w38],[w90,w2,w7,w9,w226,w38],[w217,w144,w0,w1,w2,w226],[w255,w90,w7,w9,w38],[w256,w211,w1,w7,w9],[w223,w89,w7,w9,w127,w38],[w144,w89,w9,w127,w38,w215],[w144,w89,w127,w38,w215],[w89,w7,w148,w127,w38,w215],[w130,w89,w7,w127,w38,w215],[w224,w89,w7,w9,w127,w38],[w89,w7,w9,w127,w226,w38],[w227,w90,w7,w9,w127,w38],[w90,w7,w148,w127,w38,w215],[w130,w90,w7,w127,w38,w215],[w224,w90,w7,w9,w127,w38],[w90,w7,w9,w228,w38,w215],[w90,w7,w9,w228,w215],[w211,w90,w7,w9,w38,w215],[w211,w90,w7,w9,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 95 [12869892505725958335,11238815887293213105,12804264029682470696,10169839152992155856,4419153555994975784,1088553880931391039,11221733608441995770,13380398668163071771,4576267515467985449,1099717995514149304,2243480875473571717,17440039558]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w90,w7,w9,w257,w38],[w90,w7,w9,w127,w226,w38],[w90,w7,w9,w38,w233,w215],[w258,w90,w7,w9,w38,w215],[w227,w90,w7,w9,w38],[w90,w143,w7,w9,w38,w215],[w144,w90,w7,w9,w38,w215],[w90,w259,w7,w9,w38,w215],[w260,w90,w7,w9,w38,w215],[w90,w261,w7,w9,w38],[w90,w7,w148,w9,w38,w215],[w90,w7,w9,w38,w200,w215],[w217,w90,w7,w9,w38,w215],[w130,w90,w7,w9,w38,w215],[w224,w90,w7,w9,w38],[w90,w7,w9,w226,w38],[w144,w1,w143,w127,w38,w215],[w224,w1,w143,w7,w127,w38],[w240,w1,w143,w7,w127,w38],[w262,w1,w143,w7,w127,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 90 [6849582624114674466,7130622744797493680,13199784476391705531,860202856386441393,9363187856619322299,2355981498503445775,13271862596056234936,16211745556760476592,12731879829948730267,17415895920042834361,17992084679897964387,1124663587605814179,45246]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w1,w143,w7,w127,w226,w38],[w144,w224,w1,w7,w127,w38],[w225,w144,w1,w7,w127,w38],[w144,w89,w1,w127,w38,w215],[w144,w240,w1,w7,w127,w38],[w260,w144,w1,w127,w38,w215],[w144,w1,w7,w127,w226,w38],[w1,w7,w235,w127,w38,w215],[w1,w7,w236,w127,w38,w215],[w217,w1,w7,w9,w127,w226],[w90,w1,w7,w9,w228,w215],[w211,w1,w7,w9,w127,w226],[w211,w1,w7,w230,w127,w215],[w211,w1,w7,w9,w127,w231],[w211,w90,w1,w7,w9,w215],[w211,w240,w1,w7,w9,w127],[w211,w224,w1,w7,w9,w127],[w263,w211,w1,w7,w9],[w144,w1,w264,w9,w38,w215],[w47,w144,w89,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 56 [7900144814792307039,2284450656318118141,11190121060020200953,17633921290663755279,12897200247712595792,10173490957156556619,12690933713409867327,5454695400121253764,700898]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w144,w255,w0,w89,w9,w38],[w149,w0,w89,w9,w38,w215],[w0,w89,w7,w9,w265,w215],[w108,w0,w89,w7,w9,w215],[w144,w0,w89,w266,w38,w215],[w0,w89,w7,w9,w267,w215],[w244,w0,w89,w7,w9,w215],[w0,w89,w268,w9,w38,w215],[w245,w4,w7,w9,w38,w215],[w144,w245,w0,w89,w38,w215],[w269,w0,w89,w9,w38,w215],[w4,w7,w9,w38,w270,w215],[w271,w0,w7,w9,w38,w270],[w0,w89,w7,w9,w226,w270],[w0,w89,w272,w9,w38,w215],[w0,w89,w7,w9,w246,w38],[w144,w0,w223,w89,w9,w38],[w225,w144,w0,w89,w9,w38],[w273,w144,w0,w89,w9,w38],[w144,w4,w89,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 30 [11671676908041450120,6845735381066555890,17787061255458828725,45589461488836453]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w256,w144,w0,w89,w9,w38],[w271,w144,w0,w89,w9,w38],[w144,w0,w89,w38,w200,w215],[w217,w144,w0,w89,w38,w215],[w144,w0,w89,w9,w38,w274],[w144,w224,w0,w89,w9,w38],[w144,w0,w89,w9,w226,w38],[w275,w144,w0,w89,w9,w38],[w0,w7,w9,w276,w38,w215],[w277,w0,w7,w9,w38,w215],[w214,w0,w89,w9,w38,w215],[w0,w89,w278,w9,w38,w215],[w217,w0,w89,w7,w9,w226],[w218,w89,w7,w9,w38],[w212,w0,w7,w9,w38],[w0,w89,w7,w9,w38,w239],[w1,w143,w7,w123,w38,w215],[w113,w143,w7,w9,w38,w215],[w0,w1,w279,w7,w9,w38],[w0,w1,w143,w280,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 61 [10808480668414505295,2377834436319317800,15904537886191841567,14630799981922964734,1096890459886187407,816555274150673584,18211624572874133259,5749709091350748488,5695915465825909942,33]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w1,w143,w7,w222,w38],[w0,w1,w7,w9,w265,w215],[w217,w0,w1,w143,w7,w226],[w0,w1,w143,w7,w9,w250],[w218,w1,w143,w7,w9,w38],[w220,w0,w143,w7,w9,w38],[w0,w1,w7,w9,w38,w281],[w0,w1,w143,w7,w38,w239],[w0,w1,w282,w7,w9,w38],[w0,w1,w143,w7,w251,w38],[w0,w1,w7,w9,w226,w252],[w144,w0,w1,w237,w9,w38],[w144,w0,w1,w283,w9,w38],[w144,w0,w1,w7,w9,w247],[w144,w1,w7,w123,w38,w215],[w144,w0,w1,w280,w9,w38],[w144,w0,w1,w7,w222,w38],[w144,w245,w0,w1,w38,w215],[w144,w0,w89,w240,w9,w38],[w284,w144,w0,w89,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 33 [632926770553024688,819397780100742703,2272237029817710415,18238349204085235467,36463]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w260,w217,w144,w0,w1,w215],[w217,w144,w0,w1,w7,w226],[w144,w0,w1,w7,w9,w250],[w285,w0,w1,w7,w9,w38],[w218,w144,w1,w7,w9,w38],[w220,w144,w0,w7,w9,w38],[w238,w144,w0,w1,w9,w38],[w144,w0,w1,w7,w38,w239],[w286,w0,w1,w7,w9,w38],[w144,w0,w1,w287,w9,w38],[w144,w0,w1,w7,w251,w38],[w288,w0,w7,w9,w38,w215],[w217,w253,w7,w9,w38,w215],[w217,w254,w1,w7,w9,w226],[w289,w90,w2,w9,w38,w215],[w289,w1,w2,w9,w228,w215],[w90,w2,w290,w127,w38,w215],[w211,w0,w90,w2,w9,w226],[w211,w0,w90,w2,w230,w215],[w211,w0,w90,w2,w9,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 41 [9843714286932786991,8597188007109788239,14263268361108648463,16571310466012263415,6846049711024997199,17658357885869356223,9178903]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w211,w0,w90,w2,w9,w231],[w211,w0,w227,w90,w2,w9],[w232,w211,w0,w90,w2,w9],[w211,w0,w90,w2,w9,w274],[w211,w224,w0,w90,w2,w9],[w217,w0,w90,w2,w9,w226],[w217,w253,w0,w2,w9,w226],[w218,w217,w254,w1,w2,w9],[w217,w221,w0,w1,w2,w9],[w220,w217,w0,w254,w2,w9],[w220,w217,w0,w2,w292,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 80) (nx := stop_x_4) (decHints stop_P 19 [9572427353827047199,13789744924094166031,17634335839585502196,22]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 151 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w90,w2,w7,w9,w38,w215],[w144,w0,w1,w2,w38,w200,w215],[w217,w144,w0,w1,w2,w38,w215],[w0,w1,w2,w293,w9,w38,w215],[w0,w1,w2,w278,w9,w38,w215],[w0,w90,w7,w9,w38,w215],[w211,w0,w1,w7,w9,w38,w215],[w211,w0,w1,w7,w9,w215],[w89,w7,w9,w127,w38,w215],[w90,w7,w9,w127,w38,w215],[w90,w7,w9,w38,w215],[w1,w143,w7,w9,w127,w38,w215],[w1,w143,w7,w127,w38,w215],[w144,w1,w7,w9,w127,w38,w215],[w144,w1,w7,w127,w38,w215],[w260,w1,w7,w9,w127,w38,w215],[w1,w7,w9,w127,w38,w200,w215],[w217,w1,w7,w9,w127,w38,w215],[w1,w7,w9,w228,w127,w215],[w211,w1,w7,w9,w127,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 328 [13312520031397093131,4033316484812487569,1953244682716264441,266002713806754847,13505093662855836593,12837808822017534898,13482407411962749360,5454691139124861851,2934297791830894731,2921466774448933662,2481237888826128414,16915457326019883986,17418198027569179424,7740317886625997393,3419343428656412191,17450057952798175668,802328966515658576,10530100972234338843,815979149946959545,800245502589318703,3318915633479886879,1127010529738047259,12732151898784633599,12803928054315079409,13492661133956121073,2507027079467510458,17429682259442027339,13825223393735280693,13019918341878287306,12370258616429069812,12376730405733146402,14933905547214316203,342008914771840774,358369351529614188,2487308792223112994,13269943486848574642,487708321001448628,37541394052855055]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w211,w1,w7,w9,w127,w215],[w1,w264,w7,w9,w38,w215],[w47,w89,w7,w9,w38,w215],[w47,w1,w143,w7,w9,w38,w215],[w47,w144,w1,w7,w9,w38,w215],[w260,w47,w1,w7,w9,w38,w215],[w47,w1,w7,w9,w38,w200,w215],[w217,w47,w1,w7,w9,w38,w215],[w0,w1,w7,w9,w38,w294,w215],[w0,w1,w7,w186,w9,w38,w215],[w132,w0,w1,w7,w9,w38,w215],[w255,w0,w89,w7,w9,w38],[w0,w145,w89,w7,w9,w38,w215],[w0,w89,w7,w9,w266,w38,w215],[w146,w0,w89,w7,w9,w38,w215],[w245,w0,w89,w7,w9,w38,w215],[w0,w295,w89,w7,w9,w38,w215],[w0,w89,w7,w9,w38,w270,w215],[w296,w0,w89,w7,w9,w38,w215],[w297,w0,w89,w7,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 168 [6855171291439479583,10033502060918083368,795748417072095106,3172701481375640620,795865001157722703,13889326361701657660,12390179663583685619,2662478241583582012,5430497125663625387,13530819329654304861,9857009290883825677,14636185011205409474,17532244021099831835,11845859705034723140,13110553676838465663,18315924298962967356,6857560502692503412,12952833629536183805,223459022078192]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w223,w89,w7,w9,w38],[w144,w0,w89,w9,w38,w215],[w0,w89,w7,w148,w9,w38,w215],[w0,w89,w7,w9,w38,w200,w215],[w217,w0,w89,w7,w9,w38,w215],[w130,w0,w89,w7,w9,w38,w215],[w224,w0,w89,w7,w9,w38],[w0,w89,w7,w9,w226,w38],[w4,w1,w143,w7,w9,w38,w215],[w5,w1,w143,w7,w9,w38,w215],[w1,w143,w164,w7,w9,w38,w215],[w255,w0,w1,w143,w7,w9,w38],[w256,w0,w1,w143,w7,w9,w38],[w0,w145,w1,w7,w9,w38,w215],[w298,w0,w1,w7,w9,w38,w215],[w0,w240,w1,w143,w7,w9,w38],[w284,w0,w1,w143,w7,w9,w38],[w144,w0,w1,w143,w9,w38,w215],[w0,w1,w7,w9,w38,w299,w215],[w300,w0,w1,w7,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 177 [14110146226830384075,2002917921981129139,5702136600795864859,17311599410542848559,10309287245571871476,3960791657377391862,2994708984847987823,2007467215862885692,17598978499818801980,2002897819274058664,7346426588848442269,17358349869119118107,14647947201382923345,13744756039871424063,18198987824328126897,18428671779036711909,17334831859855248140,10304431712045239188,2906775088110550029,3603474535792152352,11362617103133307056,4038000325831660016,15050600414652]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w1,w143,w7,w9,w38,w301],[w262,w0,w1,w143,w7,w9,w38],[w0,w1,w143,w7,w38,w200,w215],[w217,w0,w1,w143,w7,w38,w215],[w0,w1,w143,w7,w9,w38,w274],[w224,w0,w1,w143,w7,w9,w38],[w0,w1,w143,w7,w9,w226,w38],[w275,w0,w1,w143,w7,w9,w38],[w146,w0,w1,w7,w9,w38,w215],[w0,w96,w1,w7,w9,w38,w215],[w0,w1,w7,w9,w38,w252,w215],[w302,w0,w1,w7,w9,w38,w215],[w225,w144,w0,w1,w7,w9,w38],[w273,w144,w0,w1,w7,w9,w38],[w144,w4,w1,w7,w9,w38,w215],[w144,w5,w1,w7,w9,w38,w215],[w144,w255,w0,w1,w7,w9,w38],[w256,w144,w0,w1,w7,w9,w38],[w144,w0,w89,w1,w9,w38,w215],[w144,w0,w240,w1,w7,w9,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 110 [5125763817316320728,632784293600462463,17482751586119580479,8813377300419878713,12731726381327615647,18280352621269032973,9151718263985473655,10387544319302002168,54891961849151674,2245243365853744907,7562142638718028801,11509508770769158058,909447787313141756]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w284,w144,w0,w1,w7,w9,w38],[w260,w144,w0,w1,w9,w38,w215],[w144,w0,w1,w7,w38,w200,w215],[w217,w144,w0,w1,w7,w38,w215],[w144,w0,w1,w7,w9,w38,w274],[w144,w224,w0,w1,w7,w9,w38],[w144,w0,w1,w7,w9,w226,w38],[w275,w144,w0,w1,w7,w9,w38],[w296,w0,w1,w7,w9,w38,w215],[w0,w303,w1,w7,w9,w38,w215],[w0,w1,w7,w9,w235,w38,w215],[w0,w1,w7,w236,w9,w38,w215],[w260,w4,w1,w7,w9,w38,w215],[w260,w5,w1,w7,w9,w38,w215],[w260,w217,w0,w1,w7,w9,w215],[w0,w1,w293,w7,w9,w38,w215],[w217,w0,w1,w7,w9,w200,w215],[w217,w254,w1,w7,w9,w38,w215],[w254,w1,w7,w9,w38,w215],[w217,w304,w1,w7,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 113 [18171876610130472923,15705863101003265894,346645197960884352,324193165954511067,11516539300326868543,15705968396646438910,11022701430930610935,13034540678912192731,12743913503480283661,12711113578341469088,2571321142804154173,5421806199498743563,8872342746108214824,2224]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w0,w1,w278,w7,w9,w38,w215],[w17,w90,w2,w9,w38,w215],[w8,w0,w90,w9,w38,w215],[w211,w8,w0,w1,w9,w38,w215],[w211,w8,w0,w1,w9,w215],[w8,w0,w1,w9,w38,w294,w215],[w8,w0,w1,w186,w9,w38,w215],[w132,w8,w0,w1,w9,w38,w215],[w217,w8,w0,w1,w9,w200,w215],[w1,w72,w9,w127,w38,w215],[w289,w1,w2,w9,w127,w38,w215],[w289,w1,w2,w9,w38,w215],[w84,w90,w2,w9,w127,w38,w215],[w84,w1,w2,w9,w228,w127,w215],[w74,w90,w2,w9,w127,w38,w215],[w0,w90,w2,w9,w228,w215],[w211,w0,w90,w2,w9,w38,w215],[w211,w0,w90,w2,w9,w215],[w0,w90,w2,w9,w38,w233,w215],[w0,w90,w2,w9,w38,w200,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 134 [13505006362178522928,12870051591143419919,11212761893198243510,13305877095590129792,5402068352322190888,12753063345216555043,17847900593180880903,12716766427029150810,12680829230136690615,6561553673105571766,6897174102199192914,18136483580756678575,15766847149702073680,13904060389425159668,16101527511260681509,13527956965411387457,7444827931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w217,w0,w90,w2,w9,w38,w215],[w4,w1,w2,w9,w228,w127,w215],[w0,w90,w1,w2,w9,w228,w215],[w211,w0,w1,w2,w230,w127,w215],[w0,w1,w305,w9,w38,w200,w215],[w217,w0,w1,w305,w9,w38,w215],[w47,w306,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w307,w38,w215],[w47,w308,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w309,w38,w215],[w1,w2,w9,w310,w38,w215],[w0,w1,w311,w9,w38,w200,w215],[w217,w253,w0,w2,w9,w38,w215],[w217,w0,w254,w1,w2,w9,w226],[w217,w0,w1,w312,w9,w38,w215],[w217,w0,w1,w2,w292,w9,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 151) (nx := stop_x_5) (decHints stop_P 64 [8069223606006037275,18354331554621257463,8865458510091702193,3657269450488983675,12874483713769296187,17643651642804819381,18177055015351144234,16437572674329448396,1048474857595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 136 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w2,w7,w9,w127,w38,w215],[w47,w1,w2,w7,w9,w38,w215],[w0,w1,w2,w143,w9,w38,w215],[w144,w0,w1,w2,w9,w38,w215],[w260,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w7,w9,w38,w200,w215],[w217,w0,w1,w2,w7,w9,w38,w215],[w0,w1,w7,w9,w127,w38,w215],[w1,w7,w9,w127,w38,w215],[w47,w1,w7,w9,w38,w215],[w107,w0,w1,w7,w9,w38,w215],[w0,w1,w7,w9,w38,w87,w215],[w0,w89,w7,w9,w38,w215],[w0,w1,w143,w7,w9,w38,w215],[w144,w0,w1,w7,w9,w38,w215],[w260,w0,w1,w7,w9,w38,w215],[w0,w1,w7,w9,w38,w200,w215],[w217,w0,w1,w7,w9,w38,w215],[w0,w1,w2,w9,w181,w38,w215],[w0,w1,w2,w154,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 136) (nx := stop_x_6) (decHints stop_P 965 [5829552654982524523,4231601959886828575,772837152553843385,4123813698495102379,5425430913413200563,13865665627497545068,30120847020655360,864903118631742988,14035555292254354432,3172271556547969739,12697832112521019485,6268519059306165557,289211673829190524,1564460204932990915,17705358067832149745,13361902125583850326,4916734525571527346,4302331486041740897,9175446839428051259,5461546482886554875,18122402403073244190,16080994590925737911,13143108385173353040,12641910978898564933,8696246128027850344,16055311194420311924,13926899230177506359,10179361337785047813,1733704497198055643,482002856474270742,851182537219911170,7756274342062746624,145298477984818874,14326556735312278704,15471764734900035711,12713216797941687998,17816147088196436454,12343147437847915330,16171508907289262143,339101546148312241,17460724842813549757,30607293358219200,17294037937759669181,888036817799675909,8282900569866231966,15123136485345742636,37427581178892037,18060115112141054045,2338178508023677792,2458404654240632240,9225748043081458304,16077295446908870688,3636667877860453968,16179814029025478455,8007938956951937137,5977348532800220994,9158966010844029890,3447207957588781612,6862401684114767834,14119317256486891955,14712980694842603748,17567749656652804531,5761216407968357347,5170983596145636096,2257977295046156530,6914982878786516475,513676780587192569,1100004436365652255,573733228830999617,3727907398979287647,8377839861195530992,6907115372490718303,2647261116002844094,1652943277332297535,17766423402786013823,5112552341873222672,229851761165727887,15848747045867924415,8636626179864461103,17888096165354508032,8715692833325412993,15525980258594944839,2364658153604380631,12095117728637372192,17506631891179337159,8600880751278775412,61772517466405199,11587778948860161423,10734173371876045018,17352598094851038215,6663277421880397025,8022307071526490143,6662957963847438196,3594031346454755191,3767545557595193392,12925576353808385076,553964416657674503,3121522650997018672,4918849413624127711,1225229476734263552,33018066523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w17,w1,w2,w9,w127,w38,w215],[w17,w0,w1,w2,w9,w38,w200,w215],[w217,w17,w0,w1,w2,w9,w38,w215],[w8,w0,w1,w9,w127,w38,w215],[w8,w107,w0,w1,w9,w38,w215],[w8,w0,w1,w9,w38,w87,w215],[w8,w0,w1,w9,w38,w200,w215],[w217,w8,w0,w1,w9,w38,w215],[w0,w1,w72,w9,w38,w215],[w84,w1,w2,w9,w127,w38,w215],[w84,w0,w1,w2,w9,w10,w38,w215],[w107,w1,w2,w9,w127,w38,w215],[w1,w2,w9,w127,w38,w87,w215],[w0,w90,w2,w9,w127,w38,w215],[w0,w90,w2,w9,w38,w215],[w0,w1,w2,w9,w127,w38,w200,w215],[w217,w0,w1,w2,w9,w127,w38,w215],[w0,w1,w2,w9,w228,w127,w215],[w0,w1,w2,w9,w38,w313,w215],[w211,w0,w1,w2,w9,w127,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 136) (nx := stop_x_6) (decHints stop_P 656 [17694736416014512272,17681377329014675721,8624528549169813005,12704749018681830224,2464650037824108295,17478470299887337984,9198584685526590055,3022371793791623306,2608208708915830274,531670123755348512,3316813302539198240,9827100153775402498,16149945871325210624,9264512879489458209,16184562707103622303,18357776231019556897,1007996097259433169,2076706751571163558,2241897547034152732,2269816192696624382,17303396896444808077,2280213125971024282,8989186816809508621,17422378279534316748,5700679656931269857,16107999402596090314,216229821626317920,16103846553233418736,560272462453394784,6585865607311293214,6980298477037662214,17842985746334460686,12746891156252526199,8865248354893279239,16189221973506311476,7327367355894686385,17730097059385924443,5404508307900462277,1247868003267468107,15358714356837668117,3238622200659161689,6413969328666536789,17433486166614326105,6177243926158243029,18136047493803089851,15389397422638641137,7492030431787696627,2286522071911216571,11511123385441694143,15770655150013357341,11218518465259371444,13338430342527171067,17418714816873755867,2013667306701003522,15672333468303372059,7783839868611073207,7419311982805470032,6746188892107530509,16092866284782686034,17679336998820533616,3341591137184314742,6108227375236860747,12895409856559467740,3159263787510538588,3763829839649485343,6227850903301698740,1490779522209233681,16487056596829007980,225481434907984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w211,w0,w1,w2,w9,w127,w215],[w211,w0,w1,w2,w9,w38,w215],[w211,w0,w1,w2,w9,w215],[w0,w1,w305,w9,w38,w215],[w47,w107,w1,w2,w9,w38,w215],[w47,w1,w2,w9,w38,w87,w215],[w47,w0,w1,w2,w9,w10,w38,w215],[w47,w85,w0,w1,w2,w9,w38,w215],[w47,w0,w1,w2,w9,w38,w59,w215],[w47,w0,w1,w2,w9,w38,w200,w215],[w217,w47,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w38,w294,w215],[w314,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w186,w9,w38,w215],[w132,w0,w1,w2,w9,w38,w215],[w306,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w10,w38,w200,w215],[w217,w0,w1,w2,w9,w10,w38,w215],[w315,w0,w1,w2,w9,w38,w215],[w0,w316,w1,w2,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 136) (nx := stop_x_6) (decHints stop_P 649 [1368198548822544214,6392449714040939996,17133342618151148590,10038857604241497680,7013539194137301295,1075059813159611179,7859169355866919243,7263414243953258911,14174793225554150598,7355214603733395044,7910162995052531020,10067530843924968924,12767576768296563910,3023476640785468248,15616426525666620811,13176648940356589756,18125693255481945544,85440217621248181,16482614985562988334,424472725434544625,18419698275698279454,12684305751741617933,3214544290936027125,556106626163408940,1004309318620678064,8888798534828754663,10101647857410486752,777085654204951724,7853912726278528300,17071446136272898753,12613755019446669590,14960682902492044545,1120142326916811548,17451256490850925054,1094641573681760269,13190862374308164659,7302137160464984942,2257732450773569894,7303522773203333810,10041710096193305425,6589037901267096971,97689726818936411,13382071313554428251,4871956856383387065,2215403046473249883,1034527285201581489,3903261524093868955,12761426645950485316,6150221914971552179,12818977429889457051,3651622337120586169,13047304223044355139,6127979768900047075,6072321305150021445,17690384905595551967,12433333851378632717,8650844009046007619,4916473608243205611,1252251067572368147,17978614989288897732,4552686512498603568,2442245417000766961,4916007934440658267,12760129657177846564,13262530572040485715,828908381757276383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w1,w2,w9,w38,w317,w215],[w193,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w318,w9,w38,w215],[w208,w0,w1,w2,w9,w38,w215],[w202,w0,w1,w2,w9,w38,w200,w215],[w308,w0,w1,w2,w9,w38,w200,w215],[w308,w0,w1,w2,w9,w38,w215],[w201,w0,w1,w2,w9,w38,w200,w215],[w217,w0,w1,w2,w9,w200,w215],[w217,w0,w254,w1,w2,w9,w38,w215],[w0,w254,w1,w2,w9,w38,w215],[w217,w304,w0,w1,w2,w9,w38,w215],[w217,w0,w1,w2,w292,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 136) (nx := stop_x_6) (decHints stop_P 348 [9286346522039860932,14137066476793936606,7003437950066504782,1419678672363086918,4698145920707075956,13047265763801232689,5828152827990622435,9286213272359460636,17705064660648124879,652447724763197580,14538386793028489439,5401016708753342777,6561246969442014276,13461352772094244369,1590669262342808242,12867029606657123249,10439142785537859439,17049770459631521267,6695580548505951253,2257933929723000401,1157710170790474418,17663699727615856982,17802670993543882010,12676580779136692080,5698657380567944699,11275058473178211577,6174824184625077270,3095900339710151659,10439156172987654413,13081643767206728280,12877246916162049384,5875807736192770546,1419677572850113637,1030346800323129164,10024104226159181493,16083705068967753153,28707125648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 73 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w0,w1,w2,w7,w9,w38,w215],[w0,w1,w7,w9,w38,w215],[w17,w0,w1,w2,w9,w38,w215],[w8,w0,w1,w9,w38,w215],[w84,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w127,w38,w215],[w47,w0,w1,w2,w9,w38,w215],[w107,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w38,w87,w215],[w0,w1,w2,w9,w10,w38,w215],[w85,w0,w1,w2,w9,w38,w215],[w0,w1,w2,w9,w38,w59,w215],[w0,w1,w2,w9,w38,w200,w215],[w217,w0,w1,w2,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 73) (nx := stop_x_7) (decHints stop_P 1254 [297044397174698986,3520407727111472605,3146449656028478003,3675847597804927658,3707363281971917635,1100083439324050131,1355609383341487177,8143550178546397905,202712402608221501,18159414466567698221,15019681711308525805,17298302400281292802,3244707142489535603,3244756618821294862,3520538568924605915,263161695767101491,1207228584283865251,4252436056217685680,230531526573613072,8042143735227642352,554471187340291995,16092188713002334691,11759034202131008912,445577357890162659,61625548108924719,10538302454804450991,13845182054011015743,13740336235714433265,16931203349436280583,13786708302804192,1167540624931479796,4268005140866993840,13693546089851913136,18084151181342088828,11815123782447122044,12817432520660114300,34707217060354917,15285213081338145565,41640730935369486,10589386656802271477,17865795660491984368,15470382254294395792,2112952099918967249,7718443109404453739,18131414042366357968,13905883892515685689,14977335515515061958,14879619182121190596,3887274508860634100,7787260249035373631,9151599988340386875,3099238371910141646,3594105547570333424,76192767092576259,16145469788716204304,2269262110523442930,15920448737789538304,14721999755480428300,3439632675953755888,14194166523247197133,887105705117807072,5899450875219150768,17997147237194464639,7012104848611292427,3744656234832155999,17298617471589890875,32357549694013536,10305648820385542389,6989505323588644864,6985293445279911771,234041474058051830,8897722760564531125,8863699130512504240,13236236537404306239,11598181964980433911,1568080134245195600,13555642571071548190,13977379801413370367,3153075683470668257,1265263086128846837,4986968256823058357,7718986277481047521,12546662291756619871,4591864293673865615,5745801457428542275,16139515677416375360,13811603393376926624,10682419840324352194,10682304413323011828,10682446593867420735,1438868483746251747,3169066020120885599,4778112776730021036,2015573329779048769,4760094012403068076,4210657518202142788,1446856224192863796,2950161511923530564,4610378919021116313,14105147569335891390,11283120032316127946,18071020028796938489,7329146109911316776,10104943738703817868,10790497490161025983,8016402265223151545,1391417346038120929,6627435954551447326,3117690185709788697,3681379623152382433,5705572885123374641,16227367832152568085,5727872654616277322,15059685719317667533,16961948046869897974,2169150658475102710,9036436160094410431,9067139196058590543,15344292982338942507,7200162988065947329,16276842351251373764,7780779671089671156,13573696439236760497,1001195216783258101,6862586773523598635,16276837952959830861,15050554132755741681,14723106175512798448,17429312784240588847,17355959802079065869,17429226996790660604,14704530693064679908,16247847132658721115,12372872691]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 14 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w9,w38,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 14) (nx := stop_x_8) (decHints stop_P 51 [1096643952233356843,1291386438907320537,15204431802970202927,3688220745272729401,17560431124054155025,88683528156541234]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 70429706950948722
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 1) (p1 := 3) (p2 := 51) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127030__k12

theorem PEqualNP.Outside.V_meta_127030__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70429706950948722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70429706950948722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127030__k12.upper, PEqualNP.Outside.V_meta_127030__k12.lower⟩
