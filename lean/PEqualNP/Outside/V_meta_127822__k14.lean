import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127822__k14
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18374966859414961920
def w6 : Nat := 15914838024376868060
def w7 : Nat := 18085043209519168250
def w8 : Nat := 3472328296227680304
def w9 : Nat := 10127624197330734220
def w10 : Nat := 4919131752989213764
def w11 : Nat := 17216961135462248174
def w12 : Nat := 18229723555195321596
def w13 : Nat := 868082074056920076
def w14 : Nat := 11596945995831746800
def w15 : Nat := 12249977906276641280
def w16 : Nat := 18422818335611355050
def w17 : Nat := 47851476196393130
def w18 : Nat := 6124988953138320640
def w19 : Nat := 3684563667122271010
def w20 : Nat := 3617008641903833650
def w21 : Nat := 18389040823002136370
def w22 : Nat := 3688504376926679856
def w23 : Nat := 8444378152304670000
def w24 : Nat := 18374403900871474942
def w25 : Nat := 66992066674950382
def w26 : Nat := 18432388630850633676
def w27 : Nat := 18445336677350834170
def w28 : Nat := 70369817935872250
def w29 : Nat := 18442521884633399280
def w30 : Nat := 70932776479359228
def w31 : Nat := 18441958926089912302
def w32 : Nat := 17506321826814554866
def w33 : Nat := 12153149036796881064
def w34 : Nat := 17940362863843014904
def w35 : Nat := 14178673876263027908
def w36 : Nat := 723401728380766730
def w37 : Nat := 14754017507706719424
def w38 : Nat := 17294086455919964160
def w39 : Nat := 67555025218437360
def w40 : Nat := 1080880403494997760
def w41 : Nat := 12252792698994076170
def w42 : Nat := 1012762419733073422
def w43 : Nat := 18384537154654240546
def w44 : Nat := 18028747355170470450
def w45 : Nat := 18377781652132396810
def w46 : Nat := 17364456273855836410
def w47 : Nat := 1084258154755919628
def w48 : Nat := 3472891254771167282
def w49 : Nat := 12250540864820128258
def w50 : Nat := 144680345676153346
def w51 : Nat := 9570295239278626
def w52 : Nat := 57421771435671756
def w53 : Nat := 14902075604643794638
def w54 : Nat := 2814792717434890
def w55 : Nat := 14766965554206919918
def w56 : Nat := 18445899635894321148
def w57 : Nat := 12288259087233755784
def w58 : Nat := 12295014589755599520
def w59 : Nat := 13889313184910721216
def w60 : Nat := 18446462603027742720
def w61 : Nat := 18446463479201071308
def w62 : Nat := 18389041707765399552
def w63 : Nat := 54044020174749888
def w64 : Nat := 14703351238792891404
def w65 : Nat := 71776119077928960
def w66 : Nat := 868294004923223244
def w67 : Nat := 14757170082422194176
def w68 : Nat := 225176545447116
def w69 : Nat := 17361376567555522560
def w70 : Nat := 264913582878960
def w71 : Nat := 18446742978492890880
def w72 : Nat := 17721934948970067440
def w73 : Nat := 5787213827046133840
def w74 : Nat := 18378344610675883788
def w75 : Nat := 18446727516610621680
def w76 : Nat := 14757245141270676548
def w77 : Nat := 12587190073825341102
def w78 : Nat := 11719107999768421026
def w79 : Nat := 14757382013288497344
def w80 : Nat := 13245679143948
def w81 : Nat := 18446650250148948650
def w82 : Nat := 187647121205930
def w83 : Nat := 1085086035472220160
def w84 : Nat := 12731870419501494448
def w85 : Nat := 17072280789786094828
def w86 : Nat := 3038287259199220266
def w87 : Nat := 11574427654092267680
def w88 : Nat := 18413248040372076424
def w89 : Nat := 17330115802703130752
def w90 : Nat := 1083132237668945672
def w91 : Nat := 8606510212828919664
def w92 : Nat := 9869789184413698296
def w93 : Nat := 17213020425657839328
def w94 : Nat := 17153909778591706638
def w95 : Nat := 15983518966682279376
def w96 : Nat := 2518113565017252594
def w97 : Nat := 18394107449893519172
def w98 : Nat := 13524516048731159472
def w99 : Nat := 4968672104816067828
def w100 : Nat := 12442509728149187756
def w101 : Nat := 6866968313454157644
def w102 : Nat := 11595820078744772844
def w103 : Nat := 14612714913291487946
def w104 : Nat := 18070969245931993800
def w105 : Nat := 17709549861013353924
def w106 : Nat := 778571665642490574
def w107 : Nat := 12649678472152395660
def w108 : Nat := 5826620925090222300
def w109 : Nat := 4551519824092217130
def w110 : Nat := 18206079296368868520
def w111 : Nat := 17555862178641408930
def w112 : Nat := 14954993707731570570
def w113 : Nat := 13901135314323947754
def w114 : Nat := 18182435037542415444
def w115 : Nat := 913681716079365294
def w116 : Nat := 3511172435728281786
def w117 : Nat := 8102099357864587376
def w118 : Nat := 16204198715729174752
def w119 : Nat := 18420003542893920160
def w120 : Nat := 14468034567615334600
def w121 : Nat := 18397485201154441040
def w122 : Nat := 18429010879589711808
def w123 : Nat := 13455272147882261178
def w124 : Nat := 9982943851654580874
def w125 : Nat := 18388477864458649392
def w126 : Nat := 16927600444109941482
def w127 : Nat := 3526372316402430192
def w128 : Nat := 17307597460963651632
def w129 : Nat := 922126094231669964
def w130 : Nat := 14699973487531969536
def w131 : Nat := 14747824963728362666
def w132 : Nat := 8608472841084956784
def w133 : Nat := 3674993371882992384
def w134 : Nat := 8574984534393648896
def w135 : Nat := 18446736347063384312
def w136 : Nat := 17316618008978848852
def w137 : Nat := 17361654726817545468
def w138 : Nat := 18398876083363901520
def w139 : Nat := 14766952342887514346
def w140 : Nat := 47864687515798702
def w141 : Nat := 3526374558375359226
def w142 : Nat := 17361652519204354810
def w143 : Nat := 3746767223218188528
def w144 : Nat := 17197818303010761888
def w145 : Nat := 14699975729504898570
def w146 : Nat := 11038065953290
def w147 : Nat := 17361650311591164152
def w148 : Nat := 9838254675525664896
def w149 : Nat := 18446473641093696010
def w150 : Nat := 4957412933946328268
def w151 : Nat := 18082228416801733360
def w152 : Nat := 6196760605450260720
def w153 : Nat := 14719114078010526788
def w154 : Nat := 18085032171453214960
def w155 : Nat := 12297641735351828480
def w156 : Nat := 18446475848706886668
def w157 : Nat := 12297818344407081120
def w158 : Nat := 4919281870686178508
def w159 : Nat := 2497847057451721386
def w160 : Nat := 18229710309516177648
def w161 : Nat := 12259548201515919906
def w162 : Nat := 17365019232399323388
def w163 : Nat := 18389305796714557488
def w164 : Nat := 2459715994191571626
def w165 : Nat := 12297679264776069666
def w166 : Nat := 18374950366740541440
def w167 : Nat := 71777149870080240
def w168 : Nat := 48038393173158570
def w169 : Nat := 57646071807790284
def w170 : Nat := 12297828652328593920
def w171 : Nat := 14757394382794312704
def w172 : Nat := 1085102528146640640
def w173 : Nat := 12297642465496268970
def w174 : Nat := 14757170958595522764
def w175 : Nat := 17361657973812822000
def w176 : Nat := 12249978636421081770
def w177 : Nat := 14699974363705298124
def w178 : Nat := 4919140583441976396
def w179 : Nat := 14757386428514878660
def w180 : Nat := 2459574706947369514
def w181 : Nat := 12297820552020271778
def w182 : Nat := 47862471312673450
def w183 : Nat := 57434965575208140
def w184 : Nat := 12297829339523361440
def w185 : Nat := 14757395207428033728
def w186 : Nat := 12297818387356754090
def w187 : Nat := 14757382064828104908
def w188 : Nat := 12249977949226314250
def w189 : Nat := 14699973539071577100
def w190 : Nat := 17294102948594384640
def w191 : Nat := 18379188984066604800
def w192 : Nat := 14703351187253283840
def w193 : Nat := 3675837796813320960
def w194 : Nat := 768427416743444650
def w195 : Nat := 18062530365337829290
def w196 : Nat := 18229723503655714032
def w197 : Nat := 18085032214402887930
def w198 : Nat := 578721382704613384
def w199 : Nat := 18446612720724707464
def w200 : Nat := 150117696964744
def w201 : Nat := 280375465148160
def w202 : Nat := 18446649520004508160
def w203 : Nat := 18446463333172183210
def w204 : Nat := 18226345803934399728
def w205 : Nat := 18446686903399861248
def w206 : Nat := 281406257299440
def w207 : Nat := 11577242446809702570
def w208 : Nat := 13892690936171643084
def w209 : Nat := 18446479095702163200
def w210 : Nat := 18374686483949813760
def w211 : Nat := 18446744009285042160
def w212 : Nat := 16492674420480
def w213 : Nat := 11574438692158220970
def w214 : Nat := 13889326430589865164
def w215 : Nat := 18442505391958978800
def w216 : Nat := 17365863605790044400
def w217 : Nat := 17216773488341042244
def w218 : Nat := 18432387754106862336
def w219 : Nat := 18442521884381737200
def w220 : Nat := 1225184707604429568
def w221 : Nat := 18432387753821601792
def w222 : Nat := 855703296
def w223 : Nat := 18374966855136706560
def w224 : Nat := 18446744069414584320
def w225 : Nat := 4278255360
def w226 : Nat := 67555029245030640
def w227 : Nat := 3472540227093983472
def w228 : Nat := 17650807902529930308
def w229 : Nat := 16927554084232937664
def w230 : Nat := 17216886076613765802
def w231 : Nat := 13889101254852931824
def w232 : Nat := 3675217672255110912
def w233 : Nat := 4539908800911572736
def w234 : Nat := 3689573990428311552
def w235 : Nat := 8608349214746279936
def w236 : Nat := 6148820867675914240
def w237 : Nat := 13527405908887011328
def w238 : Nat := 18446462598732840960
def w239 : Nat := 5497853135693827148
def w240 : Nat := 6872211557990727680
def w241 : Nat := 12659337080509235200
def w242 : Nat := 5787390436101386480
def w243 : Nat := 14757395255531667456
def w244 : Nat := 9838338564826909900
def w245 : Nat := 11574515958619894000
def w246 : Nat := 4919131755279862988
def w247 : Nat := 6148820870539182080
def w248 : Nat := 9838263507123752140
def w249 : Nat := 12297641736783462400
def w250 : Nat := 13889101254044418048
def w251 : Nat := 4557361348983324672
def w252 : Nat := 3689292524041469952
def w253 : Nat := 225179981368524
def w254 : Nat := 12297829379609722880
def w255 : Nat := 6148914689804861440

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7692265538206067392
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[6,7,11,13,14],[2,3,4,5,10,12,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [64,128,2048,8192,16384]
def s1_QM : List Nat := [4,8,16,32,1024,4096,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 127 5 7 128 270549121 34359738367 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [2016]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 8536140394893047414
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64]
def s2_QM : List Nat := [1,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w4,w7],[w8,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 16128199312358432722
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,4,7,8,9,11,12,15],[0,3,5,13])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,16,128,256,512,2048,4096,32768]
def s3_QM : List Nat := [1,8,32,8192]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 8 4 16 286331153 4294967295 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1248]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64]
def s4_QM : List Nat := [1,2,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w4,w1],[w10,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8629028554568398784
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,128,512,1024,4096,16384]
def s5_QM : List Nat := [2,4,8,16,2048,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 6 6 64 1090785345 68719476735 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 9205498103099064256
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,128,1024,2048,4096,8192,16384]
def s6_QM : List Nat := [4,8,16,32,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 7 5 32 1108378657 34359738367 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2272]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 13021231110853801140
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,7],[0,3,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,128]
def s7_QM : List Nat := [1,8,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w4,w1],[w2,w11,w1],[w10,w2,w1],[w10,w4,w1],[w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 6221254864074593878
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16]
def s8_QM : List Nat := [1,8,32]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2,5]]
def s8_d_1 : List (List Nat) := [[w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w2,w4,w12],[w2,w12],[w13,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (decHints s8_P 5 [274960]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 2009762000248511460
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[2,0,3],true) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,2,1],true) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,0,1],false),(71777214294589695,3,[0,2,1],false),(18374966859414961920,3,[0,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,5,6,7,8,11],[0,1,3,4,10,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,32,64,128,256,2048]
def s10_QM : List Nat := [1,2,8,16,1024,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 63 6 6 64 1090785345 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,4,5,1,3]]
def s10_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 18 [158507047439041536,123230]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 6908627245672194016
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,3,1],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,3,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,6,9,10,12,14],[1,2,3,4,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,512,1024,4096,16384]
def s11_QM : List Nat := [2,4,8,16,8192,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s11_d_3 : List (List Nat) := [[w14,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [4]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w15,w2,w4,w1,w5],[w2,w4,w1,w5,w16],[w17,w2,w4,w1,w5],[w18,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [108928994247968]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 17 [6773987265814274784,123138]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1393322395130270550
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(6148914691236517205,4,[1,3,2],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(1,0,2)]),(3,[(1,1,2)]),(0,[]),(2,[]),(1,[(1,0,2)]),(3,[]),(3,[(3,1,2)]),(1,[(3,0,2)]),(0,[(3,1,2)]),(1,[(1,1,2)]),(2,[(1,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[0,2]],[1,2,4,6,8,9,12],[0,3,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,64,256,512,4096]
def s12_QM : List Nat := [1,8,32,128,1024,2048,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 13 13 255 7 8 256 282578800148737 72057594037927935 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,4,5,0,7,2,3,6,8,15,13,22,20,23,25,16],[18,27,28,9,14,19,17,29,10,21,35,38,45,40,34,37],[36,42,44,26,30,52,32,11,24,54,12,33]]
def s12_d_3 : List (List Nat) := [[w11,w1,w12,w16],[w19,w11,w1,w16],[w11,w12,w16],[w20,w2,w12,w5],[w2,w4,w1,w21],[w19,w2,w12,w5],[w22,w2,w12,w5],[w19,w2,w12,w16],[w23,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 8 [1717908227]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 9 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w2,w11,w1,w12,w5],[w2,w11,w12,w5],[w2,w4,w1,w24,w5],[w25,w2,w4,w1,w5],[w2,w4,w1,w16,w26],[w20,w2,w4,w1,w5],[w2,w4,w1,w5,w27],[w28,w2,w4,w1,w5],[w19,w2,w4,w1,w5],[w2,w4,w1,w12,w16],[w8,w2,w4,w5,w16],[w2,w4,w1,w16,w29],[w30,w2,w4,w1,w5],[w2,w4,w12,w16],[w8,w2,w4,w16],[w2,w4,w1,w16,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 9) (nx := s12_x_3) (decHints s12_P 63 [1258633737255657498,11939125400640306022,6278307808969928755,3688928802182493529,5753254794037]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w19,w2,w4,w1,w16],[w2,w4,w1,w16,w27],[w30,w2,w4,w12,w5],[w8,w18,w2,w4],[w22,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 9) (nx := s12_x_3) (decHints s12_P 21 [13320348176807074624,188094745524366]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 21 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w4,w11,w1,w5],[w2,w4,w1,w7,w5],[w2,w4,w1,w12,w5],[w2,w4,w1,w16],[w8,w2,w4,w5],[w2,w4,w1,w5,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 21) (nx := s12_x_4) (decHints s12_P 138 [11681791748142538752,309442434932220571,410551116682559744,10382780740128189248,7066729586511361728,12683327511922327842,12923291006845279759,2169261246333156182,13164787734901821970,12323217249424030856,1212079833380671168,18093073]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 6 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 6) (nx := s12_x_5) (decHints s12_P 28 [4633055031370719392,1450637071521387051,16731]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 6365935209750747224
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64]
def s13_QM : List Nat := [1,2,4,32,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w2,w32],[w33,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w2,w1],[w3,w2,w1],[w2,w1,w12],[w13,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3761688987579986996
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,16,32]
def s14_QM : List Nat := [1,2,8,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w4,w34],[w35,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w0,w4,w1],[w10,w4,w1],[w4,w1,w7],[w36,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 4017272166323075008
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,128,512,1024,4096,8192]
def s15_QM : List Nat := [2,4,8,16,2048,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w2,w37,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w4,w38,w1,w5],[w2,w4,w1,w5,w29],[w39,w2,w4,w1,w5],[w40,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [35597245875458]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 15 [8322109356397044448,152]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 17795682518166861558
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,128]
def s16_QM : List Nat := [1,8]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 3 4 2 4 85 255 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,1,3]]
def s16_d_1 : List (List Nat) := [[w36,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w2,w1,w12],[w36,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 2 [0]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [12321]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 17711238736643814858
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,3,[2,1,0],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(3689348814741910323,4,[2,0,3],false),(12297829382473034410,4,[1,2,3],true),(71777214294589695,3,[2,1,0],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,1,2)]),(1,[(3,0,1)]),(0,[(2,0,2)]),(2,[]),(0,[(1,1,2)]),(1,[]),(0,[]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,6,7,8,10,12,13,14,15],[2,4,5,9,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,64,128,256,1024,4096,8192,16384,32768]
def s17_QM : List Nat := [4,16,32,512,2048]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 31 10 5 32 36319351833633 1125899906842623 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[6,3,1,2,5,8,9,10,7,0,4]]
def s17_d_3 : List (List Nat) := [[w36,w4,w5,w29],[w39,w36,w4,w5],[w41,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 3 [553]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 3 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w36,w4,w1,w5],[w2,w4,w1,w5,w29],[w39,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 3) (nx := s17_x_3) (decHints s17_P 22 [5356559186641752355,6309648]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 17 [5035094950067180000,554624]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 2184279148729474640
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (18374966859414961920,4,[2,0,1],false) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(3689348814741910323,4,[0,3,2],false),(18374966859414961920,4,[2,0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,6,9,10,12],[0,1,2,5,7,8,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,64,512,1024,4096]
def s18_QM : List Nat := [1,2,4,32,128,256,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 255 5 8 256 4311810305 1099511627775 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2]]
def s18_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 6 [12388801504]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 14033993530586874562
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,64,128]
def s19_QM : List Nat := [1,4,8,16,32]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,2,1]]
def s19_d_1 : List (List Nat) := [[w42,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 1 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w4,w11,w1],[w36,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 1) (nx := s19_x_1) (decHints s19_P 1 [0]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 2 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 2) (nx := s19_x_2) (decHints s19_P 4 [12816]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 17708986902469866946
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (12297829382473034410,4,[2,1,3],true) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[2,1,3],true),(1085102592571150095,4,[1,0,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[(1,1,2)]),(3,[]),(1,[(2,0,2)]),(3,[(1,0,2)]),(2,[]),(0,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(2,[(2,1,2)]),(1,[(2,0,1)]),(3,[(3,0,1)]),(3,[(2,0,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,6,7,8,10,12,13,15],[0,2,3,4,5,9,11])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,64,128,256,1024,4096,8192,32768]
def s20_QM : List Nat := [1,4,8,16,32,512,2048]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 14 14 127 8 7 128 567382630219905 72057594037927935 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[7,6,3,1,0,2,4,5,9,15,8,10,17,18,19,22],[14,20,21,25,27,23,24,29,16,26,28,42,34,35,36,37],[41,45,49,11,12,30,31,32,33,38,39,40,43,44,46,47],[48,50,51,13,52,53]]
def s20_d_3 : List (List Nat) := [[w36,w4,w32,w5],[w2,w1,w43,w26],[w1,w44,w5],[w2,w1,w45,w26],[w36,w4,w46,w5],[w36,w2,w26,w29],[w36,w1,w45,w26],[w36,w4,w45,w29],[w36,w4,w26,w29],[w36,w47,w4,w5],[w36,w26,w29],[w36,w47,w5,w26],[w48,w2,w1,w5],[w30,w2,w1,w26],[w49,w4,w1,w5],[w47,w2,w26,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 12 [92665616291124]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 16 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w2,w4,w1,w32,w5],[w50,w2,w4,w1,w5],[w2,w4,w1,w5,w43],[w51,w2,w4,w1,w5],[w36,w3,w4,w1,w5],[w3,w2,w1,w5,w26],[w4,w1,w7,w5,w26],[w1,w7,w5,w26],[w52,w1,w7,w5],[w2,w4,w53,w1,w5],[w2,w4,w1,w5,w45],[w54,w2,w4,w1,w5],[w17,w36,w4,w1,w5],[w36,w2,w1,w5,w26],[w52,w36,w2,w1,w5],[w36,w2,w4,w5,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 16) (nx := s20_x_3) (decHints s20_P 49 [5852782149363568987,12732215479986845034,12910449805478291629,1039110222796081]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w36,w4,w53,w1,w5],[w50,w36,w4,w1,w5],[w36,w4,w1,w5,w45],[w54,w36,w4,w1,w5],[w36,w4,w1,w5,w26],[w36,w1,w5,w26],[w52,w36,w1,w5],[w36,w4,w5,w29],[w2,w4,w55,w1,w5],[w2,w4,w1,w46,w5],[w33,w2,w4,w1,w5],[w2,w1,w12,w5,w26],[w2,w4,w1,w5,w56],[w30,w2,w4,w1,w5],[w57,w2,w4,w1,w5],[w2,w4,w1,w26,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 16) (nx := s20_x_3) (decHints s20_P 65 [8514936334438478116,13503874949675371332,13143768036142528358,12836462266346574183,4157098513394479122,1200]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w47,w2,w4,w1,w5],[w57,w2,w1,w5,w26],[w51,w2,w1,w5,w26],[w2,w1,w26,w29],[w2,w1,w5,w26,w56],[w47,w2,w1,w5,w26],[w58,w2,w4,w1,w5],[w22,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 16) (nx := s20_x_3) (decHints s20_P 26 [6608816361975253683,13308200357025008501,12]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2))
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 40 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w3,w2,w4,w1,w5],[w4,w1,w7,w5],[w36,w2,w4,w1,w5],[w36,w4,w1,w5],[w17,w2,w4,w1,w5],[w2,w4,w1,w12,w5],[w2,w4,w1,w5,w26],[w2,w1,w5,w26],[w52,w2,w1,w5],[w2,w4,w1,w5,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 40) (nx := s20_x_4) (decHints s20_P 229 [224013616791290112,2322621563300155393,2415260339424977182,1227700394786889249,7125012554383408051,12412707804488539825,4747477683465688252,2471388107407891554,1336438929283088690,10452047912921983761,15042867205077336065,1356517826570702897,7795786894517469467,14535285815066627107,3699097196503053138,15262144809040819068,2476470393942356152,8950554112623428299,2464087070637867059]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 10 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 10) (nx := s20_x_5) (decHints s20_P 28 [12768017048418671376,3796670185398841362,207538]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 18399606330883606648
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,6,[2,4,3,0],false) := mkSlice (w := 2) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,6,[4,0,1,2],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3472328296227680304,4,[4,0,3],true) := mkSlice (w := 4) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (17361641481138401520,6,[4,1,3,0],true) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297829382473034410,7,[2,4,3,1],false) := mkSlice (w := 1) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (13889313184910721216,4,[4,3,0],true) := mkSlice (w := 6) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (264913582878960,4,[0,1,3],true) := mkSlice (w := 4) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (225176545447116,4,[3,2,0],false) := mkSlice (w := 2) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,6,[2,4,3,0],false),(71777214294589695,6,[4,0,1,2],false),(3472328296227680304,4,[4,0,3],true),(17361641481138401520,6,[4,1,3,0],true),(12297829382473034410,7,[2,4,3,1],false),(2459565876494606882,4,[2,3,4],false),(13889313184910721216,4,[4,3,0],true),(264913582878960,4,[0,1,3],true),(71776119077928960,4,[0,1,2],false),(14757170082422194176,4,[0,2,3],false),(225176545447116,4,[3,2,0],false),(1095216660735,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[(2,0,2)]),(5,[(2,0,1)]),(1,[(0,2,3)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(3,0,1)]),(4,[(3,2,3),(3,4,1)]),(11,[]),(4,[(2,1,2),(2,0,2)]),(4,[(0,0,1),(3,4,3)]),(4,[]),(4,[(0,0,3)]),(4,[(3,2,3)]),(4,[(3,1,3)]),(4,[(1,0,2)]),(0,[(1,0,2)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(4,[(1,1,2)]),(4,[(2,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5,6,11,15,19,20,24,25,26,29,30],[0,1,2,7,8,9,10,13,14,16,17,18,21,23])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,64,2048,32768,524288,1048576,16777216,33554432,67108864,536870912,1073741824]
def s21_QM : List Nat := [1,2,4,128,256,512,1024,8192,16384,65536,131072,262144,2097152,8388608]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 27 27 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[9,4,10,1,2,3,14,17,5,0,12,15,11,21,6,8],[7,27,32,23,25,26,18,28,29,30,31,33,13,16,19,20],[22,24,34,35,36,37]]
def s21_d_6 : List (List Nat) := [[w39,w2,w59,w4,w5,w60],[w2,w4,w1,w5,w61],[w2,w4,w1,w5,w62],[w63,w39,w2,w4,w5,w60],[w39,w2,w64,w4,w5,w60],[w39,w65,w2,w4,w60],[w66,w2,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 166 [13281420160365315129,241306910648800643,6783235893408825378,368356551670243813,9079932111592776222,6582384382359203334,2186947733038977099,9491430057996556969,6438179479588410773,137955771450196138,6188014105831989280,7340900798335591845,29534576670]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 7 = s21_d_6.length := rfl
def s21_d_7_0 : List (List Nat) := [[w2,w59,w4,w1,w5,w60],[w52,w2,w4,w1,w5,w60],[w2,w67,w4,w1,w5,w60],[w68,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 7) (nx := s21_x_6) (decHints s21_P 225 [16221479080501278037,1205622212471797169,5765545770270135326,7718631980909199954,6293592807887799009,4919427577737917500,6114486838300398086,3334390377932018148,2176965282290101827,16149421485070512128,72062009767781921,4669743531009703937,14011386882903383556,16299180230350880836,2172142746999055410,4630864679523320352,37649719099950]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := [[w2,w4,w5,w29,w60],[w39,w2,w4,w1,w5,w60],[w39,w2,w4,w5,w60],[w2,w4,w69,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 7) (nx := s21_x_6) (decHints s21_P 179 [16365565504060079659,1288894878431845905,5280846082693695550,16717394939618603349,12754792408830318611,16226753269361880598,12819499513578328421,3740347406166768030,3330731203241322526,12713662129155650939,4631072772303230728,16151704994934997072,7269144051724587025,420371038945]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := [[w70,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w60,w71],[w65,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 7) (nx := s21_x_6) (decHints s21_P 180 [18084904699981856,14200151999386943745,16149382565419332790,1234515291873091089,16265226899265957392,7062242479859304881,135982101025661554,16158409834291929122,229751961205933601,288232605357179699,2175291400889827844,16365518897896205227,12899122000762723841,56282110353463]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := (s21_d_7_0 ++ (s21_d_7_1 ++ s21_d_7_2))
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append s21_l_7_0 (LevelN_append s21_l_7_1 s21_l_7_2))
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 11 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 11) (nx := s21_x_7) (decHints s21_P 28 [13027580293931864039,8939864886456150861,739703462081]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 1112406081930268528
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,5,6,8,9,10],[0,1,2,7,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,256,512,1024]
def s22_QM : List Nat := [1,2,4,128,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 6 5 32 34636833 1073741823 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2784]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6294439474727901018
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(0,[(3,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,8,9,10,12],[0,5,7,11,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,256,512,1024,4096]
def s23_QM : List Nat := [1,32,128,2048,8192]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 31 7 5 32 1108378657 34359738367 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s23_d_3 : List (List Nat) := [[w2,w4,w72,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [4]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w15,w2,w4,w1,w5],[w2,w4,w1,w5,w16],[w17,w2,w4,w1,w5],[w18,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 12 [106859325424928]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 4 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 4) (nx := s23_x_4) (decHints s23_P 18 [144282808268890592,4067934]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 2256337842295807824
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,6,8,9,10,12],[0,1,5,7,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,64,256,512,1024,4096]
def s24_QM : List Nat := [1,2,32,128,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 6 6 64 1090785345 68719476735 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 538175757549566976
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,4,3],false) := mkSlice (w := 4) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18374966859414961920,6,[4,0,2,1],false) := mkSlice (w := 8) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[1,2,4,3],false),(6148914691236517205,6,[2,1,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,1,4,3],false),(18374966859414961920,6,[4,0,2,1],false),(2459565876494606882,4,[2,3,4],false),(14757395258967641292,5,[0,2,4,3],false)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[10,12,17,18,20,21,22,24,25,26],[1,2,8,19,23,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [1024,4096,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s25_QM : List Nat := [2,4,256,524288,8388608,134217728,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 7 7 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,4,2,3,1,5,6]]
def s25_d_7 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 29 [2166850591308570688,16227087465143493989,1]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 8603132461567997796
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,32,256,512,1024,4096]
def s26_QM : List Nat := [1,2,8,16,128,2048]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 6 6 64 1090785345 68719476735 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 1446803456761533460
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [4,16]
def s27_QM : List Nat := [1,8,32,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 2 4 16 17 255 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[w11,w7],[w10,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w2,w4,w7],[w10,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 2 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 4 [12306]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 8391460049216894068
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [4,16,32,64]
def s28_QM : List Nat := [1,128]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 3 4 2 4 85 255 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 3 := lowSearch s28_B s28_l_2 (by decide +kernel)

def s29_T : Nat := 519047777094993716
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(1,[]),(0,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,4,8,9,10],[0,1,3,6,7,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,16,256,512,1024]
def s29_QM : List Nat := [1,2,8,64,128,2048,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 8 8 511 5 9 512 68853957121 35184372088831 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,5,1,4,7,8,10,6,9,0,2]]
def s29_d_3 : List (List Nat) := [[w2,w1,w12,w26],[w2,w4,w1,w74],[w13,w2,w1,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 3 [553]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 3 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w2,w4,w1,w12,w5],[w13,w2,w4,w1,w5],[w2,w4,w1,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 3) (nx := s29_x_3) (decHints s29_P 20 [2483486868481528586,71255]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 3 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 3) (nx := s29_x_4) (decHints s29_P 22 [1245337991002469088,336859414]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 1395867738779360848
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18374966859414961920,7,[1,2,4,0],false) := mkSlice (w := 8) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(361700864190383365,4,[1,3,4],false),(281470681808895,6,[0,1,2,3],false),(723401728380766730,4,[1,3,4],false),(18374966859414961920,7,[1,2,4,0],false),(4919131752989213764,4,[3,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(225176545447116,4,[0,2,3],false),(3674993371882992384,4,[0,2,4],false),(93823560602965,4,[1,3,2],false),(9838263505978427528,4,[2,3,4],false),(56294136361779,4,[0,3,2],false),(14757395258967641292,6,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(3,1,3),(1,1,2)]),(5,[(1,1,2)]),(6,[(1,1,3)]),(4,[(3,2,3),(3,4,0)]),(5,[]),(3,[(0,0,2)]),(7,[]),(8,[(1,1,2)]),(9,[]),(6,[]),(10,[]),(11,[]),(0,[(2,0,3)]),(12,[(1,1,3)]),(4,[(1,1,2)]),(12,[]),(2,[(0,1,2)]),(4,[]),(4,[(0,0,3)]),(4,[(2,0,3)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(4,[(2,0,1)]),(4,[(2,0,2)]),(4,[(3,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,9,10,11,12,16,17,18,19,20,22,24,25,28],[1,2,7,8,13,14,21,23,26,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,512,1024,2048,4096,65536,131072,262144,524288,1048576,4194304,16777216,33554432,268435456]
def s30_QM : List Nat := [2,4,128,256,8192,16384,2097152,8388608,67108864,134217728,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 31 31 4095 14 12 4096 (ofL [281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,19,2,3,6,17,21,18,11,5,12,10,4,8,13],[14,16,24,15,30,22,23,31,35,9,20,32,27,33,34,28],[36,37,7,25,26,29,38,39,40,41]]
def s30_d_6 : List (List Nat) := [[w36,w2,w4,w5,w75],[w2,w76,w1,w5,w60],[w77,w4,w1,w5,w60],[w78,w4,w1,w5,w60],[w68,w2,w4,w1,w5,w75],[w2,w79,w4,w1,w5,w75],[w80,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 186 [13019346871367106833,5778083267116704738,13249782219015871100,6791503004937292689,6031827973935793216,13369854703827959867,6033233930332659864,306403899097352794,1839809878049902899,3702562962228192866,5851044919618453568,13814323904525003144,1975767763217827087,7738984497007728773,27]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 7 = s30_d_6.length := rfl
def s30_d_7_0 : List (List Nat) := [[w0,w2,w4,w1,w5,w60],[w10,w2,w4,w1,w5,w60],[w2,w4,w1,w7,w5,w60],[w36,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 7) (nx := s30_x_6) (decHints s30_P 221 [504404455362527714,4477422457492384519,1981027357182274272,1161437230785534649,4916597410634167364,289360871721927220,16288163242522713636,13515782144827589633,16239420471767014921,12950021228726452225,76760977033900983,289079229310568417,4803455850951424,506373487418417184,76875666876007172,12878258303223595281,12733050126915550114,47326966783516]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w2,w4,w1,w5,w60,w81],[w82,w2,w4,w1,w5,w60],[w13,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 7) (nx := s30_x_6) (decHints s30_P 183 [16375158888745418816,12806484376250671873,4918564885387129269,306529768343602178,3982386313727718465,4251433379142251267,13866706398292742156,16155309284914114609,16149402188754568113,4811053040270508849,10715504016080521988,13021467052744677207,289360682179289649,1981044947758752036,38089]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w68,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w60,w75],[w2,w4,w1,w5,w75],[w83,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 7) (nx := s30_x_6) (decHints s30_P 192 [12777330075705285381,8464879787684090289,822763844195459513,3666575708142132121,5637859373609300706,3693022134891790432,16232099249011229507,3736639909451556993,4098599241782807435,9766200069435830547,2067681370545657736,7523405981967990848,16365662398598374856,4620152275172791063,12806462426647224640,7705]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ (s30_d_7_1 ++ s30_d_7_2))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 (LevelN_append s30_l_7_1 s30_l_7_2))
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 11 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 11) (nx := s30_x_7) (decHints s30_P 40 [3595864554662011595,8246784876017310939,3592971002278231075,124908]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 1736164148113840152
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [8,16]
def s31_QM : List Nat := [1,2,4,32,64,128]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 63 2 6 64 65 4095 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s31_d_2 : List (List Nat) := [[w0,w11,w1],[w2,w4,w32],[w2,w84,w4],[w2,w85,w1],[w86,w4,w1],[w33,w4,w1],[w20,w2,w1],[w36,w73,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 8 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w0,w2,w4,w1],[w2,w4,w11,w1],[w3,w2,w4,w1],[w87,w2,w4,w1],[w2,w4,w1,w7],[w36,w2,w4,w1],[w8,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 8) (nx := s31_x_2) (decHints s31_P 10 [581519483136]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 7 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 7) (nx := s31_x_3) (decHints s31_P 12 [451118976617130256]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 3837688390950729026
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(12297829382473034410,4,[2,3,1],true),(1085102592571150095,4,[1,0,3],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,5,[1,2,0],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,1)]),(2,[(1,1,2),(2,0,2)]),(1,[(1,0,1)]),(3,[(0,0,1),(1,3,2)]),(2,[(1,1,2)]),(0,[]),(4,[(1,0,2)]),(0,[(3,0,1)]),(1,[]),(4,[(1,0,1)]),(2,[(2,0,2)]),(5,[]),(4,[]),(6,[]),(3,[]),(3,[(2,0,2)]),(6,[(2,0,2)]),(5,[(0,0,2)]),(7,[]),(2,[]),(3,[(0,0,1)]),(5,[(0,1,2)]),(3,[(1,0,2)]),(5,[(1,1,2)]),(5,[(3,1,2)]),(6,[(1,0,2)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(5,[(2,0,2)]),(5,[(2,1,2)]),(5,[(1,0,1)]),(5,[(3,0,1)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,6,8,10,12,13],[0,2,3,4,5,7,9,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,64,256,1024,4096,8192]
def s32_QM : List Nat := [1,4,8,16,32,128,512,2048,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 35 35 1023 6 10 1024 1127000493261825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[6,13,9,14,12,15,20,0,3,19,1,8,37,35,36,17],[10,11,41,24,5,7,46,49,55,57,60,61,68,16,18,38],[39,40,42,47,50,51,52,25,62,27,43,44,45,48,22,53],[23,54,56,58,59,26,64,65,69,70,71,73,74,75,28,4],[21,63,66,67,72,29,30,31,32,76,77,78,79,80,81,82],[83,84,86,33,34,92,2,85,87,88,89,90,91]]
def s32_d_3 : List (List Nat) := [[w8,w7,w5,w88],[w8,w7,w88],[w36,w59,w16,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 6 [2065659815]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 3 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w4,w1,w7,w5,w88],[w8,w2,w1,w5,w88],[w4,w1,w7,w88],[w8,w2,w1,w88],[w2,w4,w89,w1,w88],[w90,w2,w4,w1,w88],[w8,w0,w7,w5],[w91,w2,w4,w1,w5],[w92,w2,w4,w1,w5],[w2,w4,w93,w1,w5],[w2,w4,w94,w1,w5],[w2,w59,w1,w5,w43],[w2,w4,w95,w1,w5],[w96,w2,w4,w1,w5],[w36,w4,w1,w5,w97],[w2,w98,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 44 [700374892289731371,809311960567954096,13292277934719015691,5985636025659763590]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w99,w2,w4,w1,w5],[w2,w100,w4,w5],[w101,w2,w4,w1,w5],[w102,w2,w4,w1,w5],[w17,w8,w4,w7,w5],[w2,w103,w4,w5],[w52,w8,w2,w7,w5],[w2,w4,w1,w104,w5],[w2,w4,w1,w44,w5],[w36,w59,w4,w5,w16],[w36,w4,w1,w16,w26],[w36,w2,w59,w5,w26],[w2,w4,w1,w105,w5],[w106,w2,w4,w1,w5],[w2,w107,w4,w1,w5],[w108,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 30 [12913908799623231532,11652696053150099621,1907732507]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w109,w2,w4,w1,w5],[w2,w59,w1,w16,w26],[w2,w4,w1,w110,w5],[w2,w4,w1,w111,w5],[w2,w4,w112,w1,w5],[w2,w113,w4,w1,w5],[w2,w4,w1,w114,w5],[w115,w2,w4,w1,w5],[w116,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 3) (nx := s32_x_3) (decHints s32_P 9 [304232589361691]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2))
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2))
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 41 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w2,w4,w34,w5],[w117,w2,w4,w5],[w2,w4,w1,w5,w88],[w2,w4,w1,w88],[w0,w4,w1,w7,w5],[w8,w0,w2,w1,w5],[w0,w2,w4,w1,w5,w29],[w39,w0,w2,w4,w1,w5],[w2,w4,w118,w5],[w42,w2,w4,w5],[w25,w2,w4,w1,w5],[w2,w4,w11,w1,w5,w29],[w39,w2,w4,w11,w1,w5],[w2,w4,w1,w5,w43],[w3,w2,w59,w1,w5],[w3,w2,w4,w1,w5,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 41) (nx := s32_x_4) (decHints s32_P 234 [5765138716589697504,12817910851681787904,4774627298601352706,123251083953609020,7825387112068473422,7647129230114944,1153309737359571080,2459864870625043986,12733845547629300795,6899534952967476528,8206998980430999648,3594187177268745846,4909558978920571166,6197259168461837312,239202143906762963,3824704047256175616,8195162849637630005,5172704042882930]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w39,w3,w2,w4,w1,w5],[w2,w4,w1,w5,w97],[w36,w10,w4,w1,w5],[w10,w2,w4,w1,w5,w29],[w39,w10,w2,w4,w1,w5],[w2,w4,w1,w5,w119],[w13,w87,w2,w4,w5],[w87,w2,w4,w1,w5,w26],[w52,w87,w2,w4,w1,w5],[w17,w4,w1,w7,w5],[w8,w2,w4,w7,w5],[w2,w120,w1,w5],[w20,w2,w1,w5],[w2,w4,w1,w7,w5,w26],[w52,w2,w4,w1,w7,w5],[w28,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 41) (nx := s32_x_4) (decHints s32_P 202 [2455610128555070160,9223759211869323328,11250883189966001664,4630228534980401858,3459983139137463257,73343005627739077,198264103422483789,13023764402750031112,9022173505026015236,3664640599332993035,8206529519469048610,7053690425432745590,1788251990819726110,4696895773832609841,10043928769679402069,51]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w2,w4,w1,w5,w45],[w36,w4,w1,w5,w16],[w36,w2,w59,w4,w5],[w36,w2,w4,w1,w5,w26],[w52,w36,w2,w4,w1,w5],[w2,w4,w1,w5,w121],[w73,w2,w4,w12,w5],[w73,w2,w4,w1,w5,w26],[w52,w73,w2,w4,w1,w5],[w2,w59,w4,w1,w5,w16],[w2,w4,w1,w12,w5,w16],[w13,w2,w4,w1,w5,w16],[w8,w2,w4,w1,w5,w16],[w2,w4,w1,w16,w26],[w17,w2,w59,w4,w1,w5],[w17,w2,w4,w1,w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 41) (nx := s32_x_4) (decHints s32_P 203 [4841687550638702592,12536719835221984067,9030652938706144268,4033995906183664403,891976678956445123,11679522871808744544,4635631260842354261,3819259420403258688,3487236432481538325,14415782870976062149,7082216206497960225,7781399990808272594,2058303651651981995,1081426999111750315,17298417571814515209,19200]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w17,w13,w2,w4,w1,w5],[w17,w8,w2,w4,w1,w5],[w2,w4,w1,w5,w122],[w2,w59,w1,w5,w26],[w30,w2,w4,w1,w5],[w2,w4,w1,w5,w74],[w123,w4,w1,w5],[w124,w4,w1,w5],[w2,w4,w1,w5,w125],[w52,w8,w2,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 41) (nx := s32_x_4) (decHints s32_P 145 [1162192909330551024,2739893683427365650,14254495439256822818,2526840727816552909,3536489283135235585,2532718450658455825,1590370182599287842,16149439739162912030,4702063701008940571,2525148442026845521,192925672161]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := ((s32_d_5_0 ++ s32_d_5_1) ++ (s32_d_5_2 ++ s32_d_5_3))
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append s32_l_5_0 s32_l_5_1) (LevelN_append s32_l_5_2 s32_l_5_3))
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 58 = s32_d_5.length := rfl
def s32_d_6_0 : List (List Nat) := [[w0,w2,w4,w1,w5],[w2,w4,w11,w1,w5],[w3,w2,w4,w1,w5],[w10,w2,w4,w1,w5],[w87,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 58) (nx := s32_x_5) (decHints s32_P 206 [4274443997476299488,1154119836119007296,2792549675168023520,4507756211192097,1695472800571665,4688543194965366753,1120476707272380689,289637763920244234,14633848940181585965,1232596157053597153,13557001606840590336,15016691107310354978,1085950328976728164,2305864865245148892,3738058061559104768,11352797712613725664,3487037]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w2,w4,w1,w7,w5],[w36,w2,w4,w1,w5],[w73,w2,w4,w1,w5],[w2,w4,w1,w5,w16],[w17,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 58) (nx := s32_x_5) (decHints s32_P 228 [5995135735225673152,2525444312317060611,15615685461923675587,17524424117754313947,216207966819337072,16162625232417853188,13971253667263414323,1519161467265343196,312253671546028069,3846179841102579206,17442178560899231759,2019407449969472976,2301618750740241990,1596038168732504560,4856397060274132518,562954248668164,4419900382969859,5905379310801519684,6178335]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w2,w59,w4,w1,w5],[w2,w4,w1,w12,w5],[w13,w2,w4,w1,w5],[w8,w2,w4,w1,w5],[w2,w4,w1,w5,w26],[w52,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 58) (nx := s32_x_5) (decHints s32_P 259 [6137475082563510786,3369571997410778419,1450770542228476194,3824162047991554609,1229500355657720117,1738180544920942096,17370736835674366257,1306609188587323857,2383039870419485201,17662838407012695731,1288893787713643056,16213785620649042192,1639663280927621410,17374766370264986910,1882256237259202401,1224657872971969845,6989886793793544004,5867698962720453105,4621298087074476769,1235134540799943236,1306576197296904658,86042225549074]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w2,w4,w1,w5,w29],[w39,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 58) (nx := s32_x_5) (decHints s32_P 74 [224689476467473275,1378979179242128179,7279282527408493347,3595039175027787093,2181206072189568964,4690991665973]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6 : List (List Nat) := ((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ s32_d_6_3))
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append s32_l_6_0 s32_l_6_1) (LevelN_append s32_l_6_2 s32_l_6_3))
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 18 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 18) (nx := s32_x_6) (decHints s32_P 24 [8969882226508118827,12983188036056571844,325524408780]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 4600497217375584216
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true),(14757395258967641292,4,[2,3,0],false),(71777214294589695,3,[0,1,2],false)]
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
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,1,2)]),(2,[(1,0,2)]),(4,[]),(3,[(3,1,2)]),(2,[(2,0,2)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,4,6,7,8,9,10,11,12,13],[0,1,2,5,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,16,64,128,256,512,1024,2048,4096,8192]
def s33_QM : List Nat := [1,2,4,32,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,0,3,2,6,13,14,4,5,15,16,7,17,18,22,8],[19,23,24,20,9,10,21,11,25,26,12,27,28]]
def s33_d_3 : List (List Nat) := [[w109,w4,w1,w5],[w113,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 2 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w59,w4,w1,w5,w16],[w52,w4,w1,w5,w16],[w39,w4,w1,w5,w16],[w17,w59,w4,w1,w5],[w17,w52,w4,w1,w5],[w17,w39,w4,w1,w5],[w59,w4,w126,w1,w5],[w86,w59,w4,w1,w5],[w2,w4,w1,w5,w122],[w63,w2,w4,w1,w5],[w52,w2,w59,w1,w5],[w39,w2,w59,w4,w5],[w127,w2,w4,w1,w5],[w2,w4,w128,w1,w5],[w129,w2,w4,w1,w5],[w2,w64,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 2) (nx := s33_x_3) (decHints s33_P 12 [38487219766865]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 16 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w4,w1,w5,w16],[w17,w4,w1,w5],[w2,w59,w4,w1,w5],[w2,w130,w4,w1,w5],[w52,w2,w4,w1,w5],[w2,w4,w38,w1,w5],[w39,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 16) (nx := s33_x_4) (decHints s33_P 144 [1772241089004337269,810846604056387614,12688242156650578971,4765435516938727688,554904973710998459,3757202947872915777,4261532316236393907,2460133841157942067,13998401172264719376,2466566390022026272,3689635235474125852]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 7 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 7) (nx := s33_x_5) (decHints s33_P 26 [2960559371589783568,944698224749091]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 4462000293167248800
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (18446462603027742720,7,[0,2,3,1],false) := mkSlice (w := 16) s34_B s33_B s33_L (by decide +kernel)
def s34_Z : List SliceD := [(18446462603027742720,7,[0,2,3,1],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[5,10,12,18,22,23,24,27],[1,2,4,6,11,14,16,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,1024,4096,262144,4194304,8388608,16777216,134217728]
def s34_QM : List Nat := [2,4,16,64,2048,16384,65536,33554432,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 511 8 9 512 9241421688590303745 (ofL [1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [102368]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 1535750906632475984
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[4,6,8,10,12],[0,2,5,7,9,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,64,256,1024,4096]
def s35_QM : List Nat := [1,4,32,128,512,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 5 6 64 17043521 1073741823 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2016]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 17618350576968463488
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s36_B s9_B s9_L (by decide +kernel)
def s36_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[7,10,12,13,14],[2,3,5,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [128,1024,4096,8192,16384]
def s36_QM : List Nat := [4,8,32,64,256,512,2048]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 127 5 7 128 270549121 34359738367 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 3987722353233050714
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (1085102592571150095,7,[3,1,0,4],false) := mkSlice (w := 0) s37_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (281470681808895,6,[3,0,1,2],false) := mkSlice (w := 0) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (14757395258967641292,7,[0,2,4,3],false) := mkSlice (w := 2) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (12297829382473034410,7,[3,4,1,2],true) := mkSlice (w := 1) s37_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s37_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SliceProp true s37_R s37_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s37_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SliceProp true s37_R s37_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SliceProp true s37_R s37_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_15 : SliceProp true s37_R s37_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s37_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_16 : SliceProp true s37_R s37_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_17 : SliceProp true s37_R s37_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_18 : SliceProp true s37_R s37_T (723401728380766730,4,[3,1,4],true) := mkSlice (w := 1) s37_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_19 : SliceProp true s37_R s37_T (2459565876494606882,4,[4,3,2],true) := mkSlice (w := 1) s37_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_20 : SliceProp true s37_R s37_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_21 : SliceProp true s37_R s37_T (16557098929935,3,[3,1,0],false) := mkSlice (w := 0) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_22 : SliceProp true s37_R s37_T (187647121205930,4,[1,3,2],true) := mkSlice (w := 1) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_23 : SliceProp true s37_R s37_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s37_B s4_B s4_L (by decide +kernel)
def s37_Z : List SliceD := [(868082074056920076,4,[0,4,3],false),(57421771435671756,4,[0,2,4],false),(93823560602965,4,[1,3,2],false),(56294136361779,4,[3,0,2],false),(6124988953138320640,4,[1,2,4],false),(1085102592571150095,7,[3,1,0,4],false),(281470681808895,6,[3,0,1,2],false),(14757395258967641292,7,[0,2,4,3],false),(4222189076152335,4,[1,0,4],false),(12297829382473034410,7,[3,4,1,2],true),(14355442858917939,4,[0,2,4],false),(18374966859414961920,6,[1,0,2,4],false),(71777214294589695,6,[0,1,2,4],false),(17361641481138401520,3,[3,1,0],true),(17361376567555522560,3,[3,1,0],true),(18446462603027742720,5,[3,2,1,0],true),(12249977906276641280,4,[1,2,4],false),(4919131752989213764,4,[2,3,4],false),(723401728380766730,4,[3,1,4],true),(2459565876494606882,4,[4,3,2],true),(225176545447116,4,[2,0,3],false),(16557098929935,3,[3,1,0],false),(187647121205930,4,[1,3,2],true),(1080880403494997760,4,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_23
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,1,2)]),(2,[(0,0,1)]),(3,[(3,0,1)]),(2,[(3,0,1)]),(3,[]),(2,[]),(4,[(1,1,2)]),(5,[]),(6,[]),(7,[(1,0,1),(1,0,3)]),(8,[(0,0,1)]),(7,[(3,1,2),(1,1,2)]),(9,[(2,0,2),(1,1,3)]),(9,[(2,1,3),(1,1,3)]),(10,[]),(10,[(1,1,2)]),(5,[(0,1,2),(1,4,0)]),(11,[(3,2,3)]),(12,[(3,2,3),(1,2,3)]),(5,[(0,1,2),(3,4,0)]),(5,[(0,1,2)]),(13,[]),(9,[(1,2,3),(1,1,3)]),(9,[]),(5,[(3,0,2),(0,1,2)]),(7,[]),(7,[(1,0,1),(1,1,2)]),(14,[]),(12,[(1,2,3)]),(11,[(1,2,3)]),(9,[(1,0,2),(1,1,3)]),(12,[(3,2,3)]),(15,[]),(7,[(1,0,3)]),(9,[(2,1,3)]),(7,[(3,1,2)]),(5,[(0,1,2),(3,4,3)]),(9,[(1,1,3),(2,4,2)]),(7,[(1,1,2),(2,4,0)]),(5,[(0,1,2),(1,4,3)]),(5,[(0,0,2)]),(9,[(1,0,3),(1,1,3)]),(2,[(2,0,1)]),(1,[(3,1,2)]),(7,[(3,1,2),(3,0,3)]),(16,[(3,1,2)]),(17,[(1,0,2)]),(7,[(2,0,3),(1,1,2)]),(9,[(1,1,3)]),(18,[]),(9,[(0,0,2),(1,1,3)]),(5,[(3,0,2),(0,0,1)]),(19,[(1,0,2)]),(7,[(3,1,2),(1,0,3)]),(20,[]),(5,[(3,0,2)]),(5,[(3,0,2),(3,4,3)]),(21,[]),(22,[]),(7,[(1,1,2)]),(0,[]),(5,[(3,0,1)]),(6,[(0,0,3)]),(6,[(3,0,3)]),(5,[(1,0,3),(0,4,1)]),(16,[(1,1,2)]),(23,[]),(5,[(1,0,3)]),(5,[(2,0,3)]),(5,[(0,0,3),(3,4,2)]),(22,[(3,0,1)]),(20,[(1,1,2)]),(3,[(1,0,1)]),(9,[(2,0,1),(2,4,3)]),(9,[(1,2,3)]),(7,[(1,0,1)]),(4,[]),(11,[]),(12,[]),(17,[]),(5,[(2,2,3)]),(19,[]),(5,[(0,0,1)]),(5,[(2,1,3)]),(12,[(2,0,2)]),(11,[(2,0,3)]),(9,[(3,1,2)]),(1,[]),(7,[(3,0,3)]),(16,[]),(5,[(0,2,3)]),(9,[(2,0,3)]),(12,[(2,0,3)]),(8,[]),(5,[(0,1,3)]),(7,[(1,1,3)]),(5,[(0,0,3)]),(7,[(1,2,3)]),(6,[(2,0,3)]),(9,[(2,0,1)]),(7,[(3,2,3),(3,4,0)]),(5,[(2,0,3),(3,4,2)]),(6,[(1,0,3)]),(9,[(1,0,1)]),(7,[(3,2,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,6,10,11,12,13,16,17,18,20,22,24,25,26,28,29],[0,2,5,7,8,9,14,15,19,21,23,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,8,64,1024,2048,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912]
def s37_QM : List Nat := [1,4,32,128,256,512,16384,32768,524288,2097152,8388608,134217728,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 106 106 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[6,5,9,33,8,26,24,18,30,12,32,14,59,19,35,36],[55,7,2,16,68,79,29,15,67,69,58,3,78,56,81,84],[46,21,44,82,28,53,22,77,11,83,60,1,49,41,47,52],[62,50,0,48,80,51,65,88,91,95,106,107,20,43,122,90],[108,66,27,116,97,17,114,123,124,87,13,23,109,110,111,115],[117,118,126,112,113,31,37,119,128,132,63,64,120,45,54,125],[61,130,131,140,142,143,146,157,159,171,172,179,192,202,121,129],[133,134,135,136,138,139,141,144,150,151,152,153,154,155,156,158],[164,165,166,170,173,175,176,180,181,183,100,4,25,40,57,127],[72,85,137,145,147,149,92,161,162,163,167,169,96,174,177,178],[182,184,185,193,194,195,196,200,201,98,211,101,212,105,34,73],[74,148,94,160,168,186,187,188,189,190,191,197,198,199,203,204],[205,206,207,208,209,210,99,103,104,10,38,39,42,70,71,75],[76,86,89,93,102,213,214,215,216,217,218,219,220,221,222,223],[224,225,226,227,228,229,230,231,232]]
def s37_d_3 : List (List Nat) := [[w131,w34,w75],[w132,w131,w1,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 4 [242945405]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 2 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w17,w130,w34,w75],[w17,w132,w130,w1,w75],[w133,w132,w1,w16,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 2) (nx := s37_x_3) (decHints s37_P 9 [17847782346304851067,24320]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 3 = s37_d_4.length := rfl
def s37_d_5_0 : List (List Nat) := [[w2,w4,w34,w88,w75],[w134,w2,w4,w34,w75],[w132,w2,w4,w34,w5,w75],[w17,w130,w1,w34,w60],[w17,w4,w34,w5,w75],[w2,w130,w34,w5,w75],[w2,w4,w1,w88,w75,w135],[w132,w2,w4,w1,w88,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 3) (nx := s37_x_4) (decHints s37_P 52 [7714783811226069761,13240177238281961952,7710164656925949383,8867869601048652556,306428693412715]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w134,w2,w4,w1,w75,w135],[w134,w132,w2,w4,w1,w75],[w17,w0,w130,w1,w75],[w17,w132,w4,w1,w5,w75],[w132,w2,w130,w1,w5,w75],[w132,w4,w1,w5,w16,w75],[w133,w132,w2,w1,w5,w75],[w2,w4,w136,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 3) (nx := s37_x_4) (decHints s37_P 28 [795994676094668800,13236095859726081147,1086791378006970119,1029]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_2 : List (List Nat) := [[w17,w2,w4,w137,w5,w75],[w68,w2,w4,w1,w5,w138],[w80,w2,w4,w1,w5,w138],[w2,w4,w139,w1,w5,w75],[w140,w2,w4,w1,w5,w75],[w141,w2,w4,w1,w5,w60],[w2,w130,w4,w142,w5,w75],[w82,w143,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_2 : LevelN true s37_T 5 s37_d_5_2 := levelStep_fast (nl := 3) (nx := s37_x_4) (decHints s37_P 5 [266304]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_3 : List (List Nat) := [[w2,w4,w144,w1,w5,w75],[w2,w145,w4,w1,w5,w75],[w146,w143,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_3 : LevelN true s37_T 5 s37_d_5_3 := levelStep_fast (nl := 3) (nx := s37_x_4) (decHints s37_P 3 [321]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := ((s37_d_5_0 ++ s37_d_5_1) ++ (s37_d_5_2 ++ s37_d_5_3))
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append (LevelN_append s37_l_5_0 s37_l_5_1) (LevelN_append s37_l_5_2 s37_l_5_3))
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 27 = s37_d_5.length := rfl
def s37_d_6_0 : List (List Nat) := [[w2,w4,w1,w34,w88,w60],[w134,w2,w4,w1,w34,w60],[w0,w2,w4,w34,w5,w75],[w17,w4,w1,w34,w5,w60],[w2,w130,w1,w34,w5,w60],[w2,w4,w34,w5,w60,w75],[w2,w4,w34,w5,w75],[w0,w2,w4,w1,w88,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 221 [10016229107421629953,10049653929862107019,12877681110616420832,1220479765497426614,7710240352889733360,5832368225889485053,140984238796898320,13889417755748600844,3110580113391349773,8925144168615579904,2144020251083349980,1504204410533778207,705871076433921807,7782373447807672354,17775826505479254256,139613720549650433,17920222254531876545,7740433701769638256,10046276363532549259,14992441442500083819,2236071350159581431,7357391175945]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1 : List (List Nat) := [[w2,w4,w1,w88,w60,w75],[w2,w4,w1,w88,w75],[w83,w2,w4,w1,w88],[w134,w0,w2,w4,w1,w75],[w134,w2,w4,w1,w60,w75],[w134,w2,w4,w1,w75],[w83,w134,w2,w4,w1],[w2,w4,w1,w147,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 207 [9007232309095044576,9009398795406443488,2236046044647452688,9333736416239820554,2197756749284474136,12891393473636239328,17294104072819226630,1081161950966058768,13474975822632984331,1255954208364081195,76347892956143120,12766503296305970107,842942456599329714,17361395186775625741,941482176167407856,2166232108156067808,6917562106952989227,12682984275504599392,74766845392754]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_2 : List (List Nat) := [[w17,w0,w130,w1,w60],[w17,w0,w4,w1,w5,w75],[w0,w2,w130,w1,w5,w75],[w132,w2,w4,w1,w5,w60],[w148,w2,w4,w1,w5,w75],[w0,w2,w4,w1,w5,w75,w135],[w132,w0,w2,w4,w1,w5,w75],[w132,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_2 : LevelN true s37_T 6 s37_d_6_2 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 194 [9154708065452653435,17849936289573889971,1098450728112782097,12682294882765694904,3111426725094886144,13164241679349993968,18284908128418633987,1228183011397275953,13373456047783246603,3117093909752603924,17938404958859832183,1288225142083620864,3098626078353269252,13546945397400924347,3508849514993807967,18569788011122432,5413058029065121968,2233833279017066532,4805922895450620]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_3 : List (List Nat) := [[w2,w130,w4,w1,w5,w60,w149],[w150,w2,w4,w1,w5,w75],[w2,w4,w151,w5,w60,w75],[w2,w4,w151,w5,w75],[w52,w15,w2,w4,w1,w60,w75],[w52,w15,w2,w4,w1,w75],[w52,w83,w15,w2,w4,w1],[w152,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_3 : LevelN true s37_T 6 s37_d_6_3 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 164 [2000724175535276336,13474784460628660404,10019768150259839419,144713468661707264,58596284766890939,13478072675180138635,15617296798040440875,15617296802816701104,52683867298706096,9371887451988800178,2198516040059199419,18048030512747625369,2376313093870009122,11029327629381842808,807001136864447409,759427002776320]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_4 : List (List Nat) := [[w2,w153,w4,w1,w5,w75],[w17,w4,w1,w154,w5,w60],[w17,w155,w4,w1,w5,w75],[w17,w2,w4,w1,w5,w60,w156],[w17,w2,w130,w4,w1,w60,w75],[w17,w2,w130,w4,w1,w75],[w17,w83,w2,w130,w4,w1],[w17,w2,w4,w1,w137,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_4 : LevelN true s37_T 6 s37_d_6_4 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 158 [12734281698181681296,635315517347934608,4259855754695019342,7111940276104902320,12682148645353578525,12736398343582646744,13891281648404672515,13238560660855117744,12878475856979919538,899454322221428912,12415664997147692365,3433760706585409421,1043604655696202611,15042558985099260600,3742591349205465012,4087249569299]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_5 : List (List Nat) := [[w68,w17,w2,w4,w1,w5,w75],[w2,w4,w1,w5,w138,w60],[w2,w4,w1,w5,w138,w75],[w17,w157,w4,w1,w5,w75],[w17,w2,w79,w4,w1,w5,w75],[w80,w17,w2,w4,w1,w5,w75],[w158,w2,w4,w1,w5,w75],[w2,w76,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_5 : LevelN true s37_T 6 s37_d_6_5 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 163 [1095152128607917488,366216562757088764,2343620238064634895,49598915290350664,4777492352863371275,224626380267794434,15613980127148379072,1886558750449153,774813728822592559,941026986672789279,3104582412403875993,2475599601676433809,12790576693523813010,597319944978]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_6 : List (List Nat) := [[w2,w130,w4,w1,w142,w5,w60],[w2,w4,w142,w5,w75],[w82,w2,w130,w4,w1,w5,w75],[w159,w2,w4,w1,w5,w75],[w2,w130,w1,w160,w5,w60],[w2,w130,w67,w1,w5,w75],[w143,w2,w4,w1,w5,w60],[w157,w2,w130,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_6 : LevelN true s37_T 6 s37_d_6_6 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 178 [3157570140541751729,49551693482493111,1948663361398943755,1954056285607239454,1946086378029976350,1195396187494672,218706813904503049,13838101688162783483,5409272981877144266,18183126342589528241,11029650940343267673,1492150602007968785,5995771201657570912,1295704020723452850,13335446770599140273,263404800]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_7 : List (List Nat) := [[w146,w2,w130,w4,w1,w5,w75],[w143,w2,w4,w1,w5,w75],[w2,w130,w79,w1,w5,w75],[w161,w2,w4,w1,w5,w75],[w2,w4,w162,w5,w60,w75],[w2,w4,w162,w5,w75],[w2,w4,w1,w5,w163,w75],[w164,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_7 : LevelN true s37_T 6 s37_d_6_7 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 209 [1017599244582810352,3716633257623685899,12817803073720135961,13912483106648691378,1261324284751616283,291542176309973401,612631453702818569,973426334743899152,15093559619041235489,9283814143925357845,6707497758510312222,2515274804748621953,1765604615252353304,3535908733328627993,1963860817260087609,1160522085613809728,9239441840]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_8 : List (List Nat) := [[w165,w2,w4,w1,w5,w75],[w2,w4,w137,w5,w75],[w83,w2,w4,w166,w5,w75],[w167,w83,w2,w4,w5,w75],[w168,w2,w4,w1,w5,w75],[w169,w2,w4,w1,w5,w75],[w170,w2,w4,w1,w5,w75],[w2,w171,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_8 : LevelN true s37_T 6 s37_d_6_8 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 204 [3100732792026206720,6565843638223384720,16797926001851796254,3790223915753793846,49593399480828446,2500029042855612683,12912269900831720004,154023072857337650,793478716337111305,2457560976626614704,1250693463553388720,6562502614000572692,2451097033915760674,1202473324122222603,10532021480383933356,3567275029069639985,4401]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_9 : List (List Nat) := [[w2,w171,w1,w5,w75],[w172,w2,w4,w5,w75],[w173,w2,w4,w1,w5,w75],[w173,w4,w1,w5,w75],[w2,w174,w4,w1,w5,w75],[w2,w4,w175,w5,w75],[w176,w2,w4,w1,w5,w75],[w2,w177,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_9 : LevelN true s37_T 6 s37_d_6_9 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 251 [16765893901068712641,3567275029069635121,6986967460713982001,11181272104064281532,17776889928537520283,2176004441513093984,4686276921131763755,937596454559695036,193860451717351600,13878977703874396931,12743131971156228877,3106976574821544152,49572787411205051,1374329216665129227,15891810061925821203,16369383683177364668,13527602378357590193,3693843531168423474,12803805247560737603,12803745838198177793,2306036570540584961,13094657444473297730,147556752149]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_10 : List (List Nat) := [[w178,w2,w4,w1,w5,w75],[w2,w179,w4,w1,w5,w75],[w180,w2,w4,w1,w5,w75],[w181,w2,w4,w1,w5,w75],[w182,w2,w4,w1,w5,w75],[w183,w2,w4,w1,w5,w75],[w184,w2,w4,w1,w5,w75],[w2,w185,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_10 : LevelN true s37_T 6 s37_d_6_10 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 212 [3105254026518727056,275154481363785995,1735042285575932160,1408238810062436651,3100732748807049952,16171137612802228400,10388405778930471058,10655569954675425456,49592419771069456,70653174135884552,1250693463268176048,942010476478959940,577599588929634321,2162581092638404619,13565142706762592267,13626697927019825473,73839772033]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_11 : List (List Nat) := [[w2,w185,w1,w5,w75],[w186,w2,w4,w1,w5,w75],[w186,w4,w1,w5,w75],[w2,w187,w4,w1,w5,w75],[w188,w2,w4,w1,w5,w75],[w2,w189,w4,w1,w5,w75],[w83,w2,w171,w1,w5],[w83,w173,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_11 : LevelN true s37_T 6 s37_d_6_11 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 214 [16765893969788189377,3567275029068586545,648520421096941617,12695694631514455105,13478641173621902592,626014641906188976,12899156715794972860,3655721898686856136,2175238807853148958,11030471916250661040,1230374478380349739,4899946197425360896,18086609691735011376,6575561880587251712,1737751436920437057,8889115545947742129,251640722406631260,12262030803508920574,732572459]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_12 : List (List Nat) := [[w2,w4,w190,w1,w191],[w83,w2,w192,w1,w5],[w83,w2,w192,w1,w191],[w83,w193,w2,w1,w191],[w194,w83,w4,w1,w5],[w83,w4,w190,w1,w195],[w194,w83,w4,w190,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_12 : LevelN true s37_T 6 s37_d_6_12 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 185 [1946322541542965680,1346957895087620528,13218829554242924891,9791285079113344930,16680055145505470433,16244792260647419409,1290135564056905649,12779832219075274558,17370804169026797797,8331428918932233221,8938587580349276190,11723627164483681292,1953331754577887930,13426912927118635195,1969749239784570786,135582980574423870,12262100021937183614,11725052119047385290,2603]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_13 : List (List Nat) := [[w2,w4,w1,w196,w5,w60],[w2,w171,w1,w196,w5,w60],[w2,w4,w1,w197,w5,w60],[w173,w4,w1,w197,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_13 : LevelN true s37_T 6 s37_d_6_13 := levelStep_fast (nl := 27) (nx := s37_x_5) (decHints s37_P 110 [15354197315758940256,17821232508001442587,1569422864502838530,10055150225797004561,13835091133903450557,1517809821884481549,13145759972756729861,6340435901533257826,14318825612616646848,527952061868809]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s37_d_6 : List (List Nat) := (((s37_d_6_0 ++ (s37_d_6_1 ++ s37_d_6_2)) ++ ((s37_d_6_3 ++ s37_d_6_4) ++ (s37_d_6_5 ++ s37_d_6_6))) ++ ((s37_d_6_7 ++ (s37_d_6_8 ++ s37_d_6_9)) ++ ((s37_d_6_10 ++ s37_d_6_11) ++ (s37_d_6_12 ++ s37_d_6_13))))
set_option maxRecDepth 16384 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append (LevelN_append (LevelN_append s37_l_6_0 (LevelN_append s37_l_6_1 s37_l_6_2)) (LevelN_append (LevelN_append s37_l_6_3 s37_l_6_4) (LevelN_append s37_l_6_5 s37_l_6_6))) (LevelN_append (LevelN_append s37_l_6_7 (LevelN_append s37_l_6_8 s37_l_6_9)) (LevelN_append (LevelN_append s37_l_6_10 s37_l_6_11) (LevelN_append s37_l_6_12 s37_l_6_13))))
def s37_x_6 := toC16 s37_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_6 : 107 = s37_d_6.length := by decide +kernel
def s37_d_7_0 : List (List Nat) := [[w0,w2,w4,w1,w34,w5,w60],[w2,w4,w1,w34,w5,w60],[w198,w2,w4,w1,w5,w60],[w0,w2,w4,w1,w88,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_0 : LevelN true s37_T 7 s37_d_7_0 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 201 [12683381226894004224,16146213908920668124,12778495623938070097,13166467046391070732,486389889587087542,2235593357613401792,1233423481391041008,6252708687885635948,1178244421717533169,3600283480575712769,8776050488715429919,2322102158216705996,2163627782566623680,157065282100003271,13970389717760396158,18230573069825475046,1720563946032787456,2165306599651719136,5623059696948308875]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_1 : List (List Nat) := [[w2,w4,w1,w88,w60],[w134,w0,w2,w4,w1,w60],[w134,w2,w4,w1,w60],[w2,w4,w1,w5,w60,w199],[w200,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_1 : LevelN true s37_T 7 s37_d_7_1 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 200 [8115751106829628144,1382344703510356464,11596787739746309916,17339126982326147959,12682630003764785280,10046276349139681292,17293823599896354923,17573078842482352144,17414024117756223569,768709328197261858,16145669581733634800,2233804116253093649,143553539515335158,5031769305056773,12853163548377220358,3954231048839114764,4611743125387862064,2297024521696997856,627890102439271952,319536]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_2 : List (List Nat) := [[w17,w0,w4,w1,w5,w60],[w0,w2,w130,w1,w5,w60],[w0,w2,w4,w1,w5,w60,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_2 : LevelN true s37_T 7 s37_d_7_2 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 185 [4468983900445954048,16145950049373652582,870866848252682407,13308348858520029964,1081017204050959884,6994478765880725004,2168094093288283921,13166194061368547254,6188345221126272956,17372836458480656725,2264189157951988176,18136007860621164547,16150474513044349025,14990517438802428721,5837106004424539649,13164025765260165201,1900417993378568]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_3 : List (List Nat) := [[w0,w2,w4,w1,w5,w75],[w83,w0,w2,w4,w1,w5],[w2,w35,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_3 : LevelN true s37_T 7 s37_d_7_3 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 204 [7805009475921820048,17778997760321390623,18137437620878309521,18239350017371533505,49551740199024963,792840307058192395,18199500257352028336,7749291638780629393,3331256486811691915,12948940108081587376,16158915926929040308,2178355710218735473,5409637562836728651,22870190825827358,917257319270584321,1519426204084505547,1234019360726652689,13599948041091342701,1168501035272]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_4 : List (List Nat) := [[w2,w4,w1,w5,w60,w149],[w146,w2,w4,w1,w5,w60],[w17,w36,w4,w1,w5,w60],[w36,w2,w130,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_4 : LevelN true s37_T 7 s37_d_7_4 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 194 [11271771271987208160,5623268381805211036,3461516427256987909,3473647916611027424,8070515403707668704,13601402764480520192,216206025664222902,7368698526756258942,4470471369520016902,4457274366167293484,5570392812792496608,13874472080139882573,14614556253923815704,6925628232468755134,12487773111599236748,7754595458411613676,14537686930676434013,8880372148589095944,15527035]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_5 : List (List Nat) := [[w68,w36,w2,w4,w1,w5,w60],[w201,w36,w2,w4,w1,w5,w60],[w150,w2,w4,w1,w5,w60],[w2,w4,w1,w151,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_5 : LevelN true s37_T 7 s37_d_7_5 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 258 [7358319946503663616,17777599732324777984,11457632532621704549,16209792065582828294,15016674478186839296,1801437895995446,22164730839645580,14339490904752119915,13740482600590553089,1518241299567667981,1590915383836093957,72092907561424149,12324863168035012624,14252205141798231562,13835357191553355941,6629399808102652933,782234034547048454,13933105638287486238,2165309757924428381,16281307396550974634,14149300870844699967,13844133163810449989,165]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_6 : List (List Nat) := [[w2,w4,w1,w5,w60,w202],[w52,w15,w2,w4,w1,w60],[w15,w2,w4,w1,w5,w60,w75],[w15,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_6 : LevelN true s37_T 7 s37_d_7_6 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 259 [14671825299249840096,5769204446492216013,217331680265225674,9112891420786180,7450580485265278400,14374495809330391644,11946462504609806199,14395125155194325596,6638576064574267637,2375588020133151247,13204382523766639484,15006285329118208253,9570906263314930,12817300743474130947,4592370231413850367,560900226190871814,3099241804713689808,11221756994732978871,17499787158967270288,13475017149880447059,792827555197682619,49741940635926704,17909604820253192203,9811951104035597171,143727507255339]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_7 : List (List Nat) := [[w83,w15,w2,w4,w1,w5],[w2,w153,w4,w1,w5,w60],[w2,w4,w1,w46,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_7 : LevelN true s37_T 7 s37_d_7_7 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 200 [12961392966326288416,12703247189770190347,14860541764938498308,11725054386824786864,1153686157812842359,15036675830640349189,1269192749887457034,135424997696033089,1224997889900138770,1160027719316507392,12385367240999184,12713770324943700012,15806985821802470925,705306865501429169,13839047095310822430,4445620370927993538,58904937435]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_8 : List (List Nat) := [[w2,w4,w1,w5,w60,w203],[w17,w155,w4,w1,w5,w60],[w17,w13,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_8 : LevelN true s37_T 7 s37_d_7_8 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 167 [15782301970115616736,3593903800552496284,61774803724423648,2162605248647273987,7629286120362214914,12096848850518204518,12736395047609615974,7740504813851427014,9068843778016477388,1358030028725355823,14135721988592063963,891713558832487114,754250446020984934,10028438900500642623,3210270539646741676,3183159883593354284]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_9 : List (List Nat) := [[w17,w2,w130,w4,w1,w60],[w68,w17,w2,w4,w1,w5,w60],[w17,w2,w4,w1,w5,w60,w75],[w17,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_9 : LevelN true s37_T 7 s37_d_7_9 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 287 [10193677831440612010,8626448813588764533,8897888728055130747,12736399338097544972,12738348918760852183,14577495286712680679,5587855108475747232,17955586160995367803,12707750826160639394,3316451291921649685,637953838329388844,151720237744608542,12817491864116658224,805863463925628936,2450151986956405022,16155289282786886400,584908033056178097,15422013981792961264,15902407065965506401,16607035437669560,9276148784095010952,9800615918797623448,468236937459720372,198352022389439503,13429461538977090348,16763233571499215616,12690731288107013105,124931]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_10 : List (List Nat) := [[w17,w83,w2,w4,w1,w5],[w158,w2,w4,w1,w5,w60],[w2,w4,w1,w154,w5,w60],[w40,w155,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_10 : LevelN true s37_T 7 s37_d_7_10 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 259 [5404323608285863968,4269412635792966832,4268858559206502430,14043261831511139248,5859464995997184482,1243294055007396352,442800984137208177,1088465590819029008,12962026108426636046,352111942279412920,12682330067674640395,11812973755776041056,12779908501032608267,6563252161972606389,15995603755312489905,8776102999439319773,2604278856381220859,13672028733759939170,14296314110115818690,18426115798291124236,8970197650249036529,7866512202006385803,18117309071652342893,952902613867]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_11 : List (List Nat) := [[w155,w2,w4,w1,w5,w75],[w2,w76,w4,w1,w5,w60],[w2,w4,w1,w142,w5,w60],[w82,w13,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_11 : LevelN true s37_T 7 s37_d_7_11 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 254 [2607372125222347554,3148617031801250333,49551693482493650,12709351711927442699,3556460182220681568,18096076652940342705,72146793279810355,16148502744746012688,1256804742179132436,916167309563875489,5697207236033184225,7183960739681406992,1954065801185309243,14754161066524758449,14051762734202292700,1991070094661406515,4279461656636012302,1945836733115642806,14106423382832644529,7350345783534390083,1236413017526833424,89118800840076306]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_12 : List (List Nat) := [[w82,w2,w130,w4,w1,w5,w60],[w82,w40,w2,w4,w1,w5,w60],[w82,w2,w4,w1,w5,w75],[w82,w83,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_12 : LevelN true s37_T 7 s37_d_7_12 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 239 [2166249129212121105,15907082551266989516,12781321410798121652,12771110968116449511,1635116530000924965,2007227757281627934,10078383181626281392,8587031622607142012,1564351086529911851,7898359521478589547,3675537759145770140,2662686432817002761,4664377949380948784,12685239673992295947,12898502894091766528,7725065221385007200,16366681257911991659,1174037281822875681,121597464820792128,4477508380291898112,6563347036726468155,7740]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_13 : List (List Nat) := [[w78,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w60,w156],[w80,w2,w4,w1,w5,w60],[w13,w2,w130,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_13 : LevelN true s37_T 7 s37_d_7_13 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 210 [5787231350512697824,2513044463646933088,15095248878716326624,9015657556393823255,16234919406152149867,12968340217018238929,5539815675192861131,1282256629987885393,1391072510901231123,5417285088818773523,5483574419556233489,10489694472633092894,1233507568388772241,6057645050216357395,16054986170281562453,3321607918927526068,16052185737584717332,335523421892]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_14 : List (List Nat) := [[w13,w2,w4,w1,w5,w60,w71],[w159,w2,w4,w1,w5,w60],[w2,w4,w1,w204,w5,w60],[w2,w4,w1,w5,w60,w205]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_14 : LevelN true s37_T 7 s37_d_7_14 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 253 [1258493978577211824,12817582218718292666,12759169278811132669,16840607523920796441,12817678922209145872,39410899165199880,2513044121659134016,1432327065343890144,7755727017199849869,10127492617625143915,14306825255452067025,11280420698241555465,1251650041607536913,16053825110705640781,14244535211850996388,1431082287346502990,14540090746013932306,6989889116673125288,1230909590021955841,1449617096659614229,2400736708464088083,273]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_15 : List (List Nat) := [[w2,w130,w67,w1,w5,w60],[w2,w130,w4,w1,w5,w60,w75],[w2,w130,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_15 : LevelN true s37_T 7 s37_d_7_15 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 206 [8911633743389181409,1280677658245180539,1674798443078702430,17372843081320453406,13545720127508767186,14748668738021431599,1234577371814957485,12817582218719342867,15199957810670241791,1584230577563506969,3103745477625058513,13478072722018890423,15131137970734308399,11743289628023508676,1765883663454330667,12797423350169127860,2218337687967972283,1825349390597462508,9417390839585488841,2091]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_16 : List (List Nat) := [[w83,w2,w130,w4,w1,w5],[w161,w2,w4,w1,w5,w60],[w2,w4,w1,w162,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_16 : LevelN true s37_T 7 s37_d_7_16 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 196 [16479035048466653921,12754540560905908497,5615122651389039795,1491055602979797547,16479038596646562836,6043878490758662930,433471501719572560,85007839592318213,8196969238260221758,35034272075204545,2187931140680975951,8609877192394391771,8940063148196020604,13942495011868605457,6708043369958743479,14254276953744297821,15796307611266537287,398922259]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_17 : List (List Nat) := [[w2,w4,w1,w5,w60,w61],[w52,w2,w4,w1,w5,w60,w75],[w52,w2,w4,w1,w5,w75],[w52,w83,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_17 : LevelN true s37_T 7 s37_d_7_17 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 251 [14373182933597794785,1580224777599069719,4747129460425737489,2400737327453389105,15078350667028435281,3535925599594968309,18094921457772663569,6659441465363939277,5859624644450016363,8797923797938298129,5728773389101158778,9364661310464964630,9188209140031898760,2199796770132826393,16825889737681906795,2198120633421894017,88686268613058849,5422634517797318987,12961783116400288014,8664773700639642084,8570575852030750]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_18 : List (List Nat) := [[w164,w2,w4,w1,w5,w60],[w2,w4,w1,w160,w5,w60],[w2,w67,w4,w1,w5,w29,w60],[w2,w67,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_18 : LevelN true s37_T 7 s37_d_7_18 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 275 [1946682060001247778,5916322542729052160,4478231776167354978,14725387289880106417,500511671853036002,12803763543409755362,12689743088086790145,1250049686460505633,16326164139930349913,2462552964454080435,14663640795332141820,2172180063296693546,14635293271046970475,3297382020939699276,14661466167536941003,1654251651114716109,13815002674300046517,2536365530447532264,12686798626122500894,2427493091703266049,2891913639974027826,3393771372976192290,17116872757930135965,4419180738808827]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_19 : List (List Nat) := [[w165,w2,w4,w1,w5,w60],[w2,w4,w1,w137,w5,w60],[w68,w2,w4,w1,w5,w29,w60],[w68,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_19 : LevelN true s37_T 7 s37_d_7_19 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 254 [630574455362429408,361987815283622912,7930292752828204549,12817344688224409009,13033563488150533820,411616495968502244,1383110336844707419,5428159487501553227,3401558100191285630,8482349190435091262,5428162785878039387,7736159874868921419,13954256406208376267,13095840657366801181,17056562329448810956,16485625210043943360,5706255389538005793,3683433549559570984,10778270264648216899,10024533493269418801,10489324566109433772,2458486239546388881,7730]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_20 : List (List Nat) := [[w68,w83,w2,w4,w1,w5],[w58,w2,w4,w1,w5,w60],[w2,w37,w4,w1,w5,w60],[w206,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_20 : LevelN true s37_T 7 s37_d_7_20 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 234 [2458969456279290386,1256804742173772609,4477459997470369201,1946030144039689803,1175531724789800523,289362898898309216,8277665859454763526,2165606338772784352,1158797488022189869,14899263866978832406,17011606627712283870,16222336673475809553,8419164436948586786,7161571466507525831,4518028601464132355,14714159607344935987,8636812181146223631,4451665028565820380,12890405955026283294,470590]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_21 : List (List Nat) := [[w207,w2,w4,w1,w5,w60],[w2,w208,w4,w1,w5,w60],[w2,w4,w1,w5,w60,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_21 : LevelN true s37_T 7 s37_d_7_21 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 172 [774468776514528,157065253308728326,14114463614408641326,14036064218754294242,1159131635940851874,16261859206760308246,1519142530020921685,1899980080494285332,13033801126965008926,15842434139471797468,11667056627863793210,13056275280069057499,12917224521688036329,3689068434998311481]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_22 : List (List Nat) := [[w157,w2,w4,w1,w5,w60,w75],[w157,w2,w4,w1,w5,w60],[w2,w79,w4,w1,w5,w60,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_22 : LevelN true s37_T 7 s37_d_7_22 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 195 [842314151879544832,15423423686463733794,229686880367549697,16154416069219463982,6043883936922927923,8070556223346315344,432416225035853824,4466319593951993150,12817312071075773917,819094175325009599,4692666422880571568,4702903846963778594,1810377917429523092,1374038864390861075,879279540876094]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_23 : List (List Nat) := [[w2,w79,w4,w1,w5,w60],[w83,w2,w4,w5,w75],[w2,w4,w1,w210,w5,w75],[w2,w4,w1,w5,w75,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_23 : LevelN true s37_T 7 s37_d_7_23 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 240 [12464584505866412289,6188381069873249261,5882001765642608929,10457297954380268561,13371488118000654609,16307006214959513304,49551693491225675,17508052621964914699,1946030097220325171,12689738721963061794,10530079027469419266,12768033790738212082,13295384918328550437,8662448198589296162,16725976906858893163,12732576694839225905,5112490418816057833,2460066831303652243,4192920770135057219,3689630294030295614]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_24 : List (List Nat) := [[w201,w2,w4,w1,w5,w75],[w65,w2,w4,w1,w5,w75],[w2,w4,w1,w166,w5,w60,w75],[w167,w2,w4,w1,w5,w60,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_24 : LevelN true s37_T 7 s37_d_7_24 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 264 [18180806343891399139,3693891723526878164,16375970208570822635,12821388258727998532,9811970208329545858,2503641365887443755,17447520147638313762,12844959869548241510,1948104953358983725,3466366194070695952,1563130694402249136,9958488065597528851,3745863715762405552,3714076832733172219,18101054027262600316,4837476448851718899,9503487413786788916,1842254481441653731,9530536218659602980,14066641262576547874,18126904111570042805,4048788381801067515,98797630]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_25 : List (List Nat) := [[w157,w2,w4,w1,w5,w75],[w146,w2,w4,w1,w5,w75],[w2,w79,w4,w1,w5,w75],[w80,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_25 : LevelN true s37_T 7 s37_d_7_25 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 265 [9168643381039924016,13524380814272484362,49555039452889222,15037532199636217867,795782745647898369,15471760687123742203,997185301981118387,10606009216251722496,3675587365872071568,792827108790055688,806156430880735408,4425749625452086046,2238820078951055843,11029510959893887687,15274741812046778289,14971112166675184523,13310415687111709215,6120847993295968667,17116943245450922265,3683860076282612731,14069178292384084235,11068637534428979956,13708865504247814545,16803371739094523448,33196089429041]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_26 : List (List Nat) := [[w2,w4,w1,w166,w5,w75],[w2,w4,w1,w5,w75,w211],[w212,w2,w4,w1,w5,w75],[w167,w2,w4,w1,w5,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_26 : LevelN true s37_T 7 s37_d_7_26 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 249 [10446398250562686347,13726895848317201372,13813454518907744434,13518605082628239576,3714110181543690111,12838434950285110029,17508583282664083330,17778103786318365491,16365660936692788064,2205368757016269810,4123449222008549864,12914550487947950387,819154022109822777,3691667082395562781,3739393636191648057,17201693187776918459,3107179307864720049,13742891161060846472,828865226634836530,5199679104077011192,7762948136208862648,13165727514526922255,15842533170523872911,15793718943265450235,988682288166907]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_27 : List (List Nat) := [[w213,w2,w4,w1,w5,w60],[w2,w214,w4,w1,w5,w60],[w2,w4,w1,w191,w60],[w2,w4,w190,w1,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_27 : LevelN true s37_T 7 s37_d_7_27 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 209 [4279458706048942626,12682166237593796667,266911009539302433,16301660809441861179,2172337400040217361,436854533572927036,1946030158154872336,5425523311962161584,4781434220152441617,12762721150020244658,2442290075608949476,12725766278829974722,11176158693268921097,2205389572927484353,72532728098233122,2427469893393754907,16310654326933926174,16946529392618302369,546]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_28 : List (List Nat) := [[w83,w2,w4,w1,w5,w71],[w201,w83,w2,w4,w1,w5],[w83,w213,w2,w4,w1,w5],[w83,w2,w214,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_28 : LevelN true s37_T 7 s37_d_7_28 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 238 [1947563483656763362,7601682398162960,1851431430713770931,13191407506484696855,11187956548277848948,4268182849194156699,3798136600731976627,12548341648150696267,72532712476844579,12779828915170553883,2503640178202711829,7936405643313947570,12949039769761132544,1945556894454362115,1563081376711028795,12961955922100728155,17491867994890788,136427725887898545,5413926742303813659,1256804757739451572,2183170819325474225]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_29 : List (List Nat) := [[w83,w2,w4,w1,w5,w191],[w83,w2,w4,w1,w191],[w83,w2,w4,w190,w1,w5],[w83,w2,w4,w190,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_29 : LevelN true s37_T 7 s37_d_7_29 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 208 [514012852548909026,1953155529277706267,1945620026175986432,13191455701045195067,8410209844896690453,11212627069767686987,72532737447803618,12797842214168932507,2205454254795427609,2467816340243773410,4297473838930833442,1946030282178624000,6562056003554843392,1250617172739952971,13743370561028953527,16969202355379783586,1949691548861868587,12689886941449138192,6563347036726434561,15445690]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_30 : List (List Nat) := [[w168,w2,w4,w1,w5,w60],[w169,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w215,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_30 : LevelN true s37_T 7 s37_d_7_30 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 204 [1946682060001247778,2459440799494979584,6773888833655285286,12779832219075338779,2481240019129998885,1446255815368441934,2716041458904797531,12689737478889088290,2717606944695130881,5632401294292073022,122072295379370416,2745788817377177627,6563347036653687070,9989514306155535121,5236048270655892136,2614637818301007930,8740]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_31 : List (List Nat) := [[w170,w2,w4,w1,w5,w60],[w2,w171,w4,w1,w5,w60],[w2,w171,w1,w5,w60],[w172,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_31 : LevelN true s37_T 7 s37_d_7_31 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 248 [18278556451754976,7124800576472244288,14112543856551557088,61774802884745073,1252283687531055951,12433502599306287297,1268028577543845771,5972143989760020801,1662140322238886161,17372837291657075729,14739363594622066998,12173532369411054781,13221391895845346257,12768580631915852573,15788970325115853581,13381491037006683573,4943715756919648809,18213700163077382963,1095444154061593408,10318794557124372916,4555869510819703227,2149797187924784]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_32 : List (List Nat) := [[w173,w2,w4,w1,w5,w60],[w173,w4,w1,w5,w60],[w2,w174,w4,w1,w5,w60],[w2,w4,w1,w175,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_32 : LevelN true s37_T 7 s37_d_7_32 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 254 [69507002213094368,7124800302672257088,5692563879066136576,11529403062813655055,7740460552872048096,886928367645498890,11092392205178928990,18208193803817978544,13455070344280455687,229919908304990378,14612142164742856961,14777539745951820488,16235794764784550161,1921818386357477714,13599987815237637873,12023495853798703598,13974314017012382327,13436390378076216349,16967222235888407356,13741395398112832426,16945443097014365102,3979569000789260084,119]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_33 : List (List Nat) := [[w176,w2,w4,w1,w5,w60],[w2,w177,w4,w1,w5,w60],[w2,w4,w1,w216,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_33 : LevelN true s37_T 7 s37_d_7_33 := levelStep_fast (nl := 107) (nx := s37_x_6) (decHints s37_P 204 [1946682060001247778,2460654253658619904,4476578147684460070,15789098787648771505,6989672548659288951,1946030096783532288,1250615401450766768,5931841390780698945,4476878689687769378,12704134957133166475,7039128073034268929,12762675434265910016,12760205249329436085,12819420808647635285,8590418045914784299,13034053135065294011,43]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s37_d_7 : List (List Nat) := (((((s37_d_7_0 ++ s37_d_7_1) ++ (s37_d_7_2 ++ s37_d_7_3)) ++ ((s37_d_7_4 ++ s37_d_7_5) ++ (s37_d_7_6 ++ s37_d_7_7))) ++ (((s37_d_7_8 ++ s37_d_7_9) ++ (s37_d_7_10 ++ s37_d_7_11)) ++ ((s37_d_7_12 ++ s37_d_7_13) ++ (s37_d_7_14 ++ (s37_d_7_15 ++ s37_d_7_16))))) ++ ((((s37_d_7_17 ++ s37_d_7_18) ++ (s37_d_7_19 ++ s37_d_7_20)) ++ ((s37_d_7_21 ++ s37_d_7_22) ++ (s37_d_7_23 ++ s37_d_7_24))) ++ (((s37_d_7_25 ++ s37_d_7_26) ++ (s37_d_7_27 ++ s37_d_7_28)) ++ ((s37_d_7_29 ++ s37_d_7_30) ++ (s37_d_7_31 ++ (s37_d_7_32 ++ s37_d_7_33))))))
set_option maxRecDepth 16384 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s37_l_7_0 s37_l_7_1) (LevelN_append s37_l_7_2 s37_l_7_3)) (LevelN_append (LevelN_append s37_l_7_4 s37_l_7_5) (LevelN_append s37_l_7_6 s37_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s37_l_7_8 s37_l_7_9) (LevelN_append s37_l_7_10 s37_l_7_11)) (LevelN_append (LevelN_append s37_l_7_12 s37_l_7_13) (LevelN_append s37_l_7_14 (LevelN_append s37_l_7_15 s37_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s37_l_7_17 s37_l_7_18) (LevelN_append s37_l_7_19 s37_l_7_20)) (LevelN_append (LevelN_append s37_l_7_21 s37_l_7_22) (LevelN_append s37_l_7_23 s37_l_7_24))) (LevelN_append (LevelN_append (LevelN_append s37_l_7_25 s37_l_7_26) (LevelN_append s37_l_7_27 s37_l_7_28)) (LevelN_append (LevelN_append s37_l_7_29 s37_l_7_30) (LevelN_append s37_l_7_31 (LevelN_append s37_l_7_32 s37_l_7_33))))))
def s37_x_7 := toC16 s37_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_7 : 127 = s37_d_7.length := by decide +kernel
def s37_d_8_0 : List (List Nat) := [[w0,w2,w4,w1,w5,w60],[w36,w2,w4,w1,w5,w60],[w15,w2,w4,w1,w5,w60],[w17,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_0 : LevelN true s37_T 8 s37_d_8_0 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 245 [5832162616218575333,2445948414944019564,146401808028053952,17790975900067498271,7808775626131957313,488112046408953036,5832271884343577631,12323649661982541165,4540203154662235245,1111936308382732035,11370688356987186796,8213651468893485520,18065351715133500256,7218613850599014469,11412696157880590438,12367690230261868203,15760923851030408974,378024046756032674,5787620028315994795,13961286378332765980,2313733375271528002,16621491828686209526,3212185642836850163,3430910249798352811,14497003572584459272,46020570882]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_1 : List (List Nat) := [[w155,w2,w4,w1,w5,w60],[w82,w2,w4,w1,w5,w60],[w13,w2,w4,w1,w5,w60],[w2,w130,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_1 : LevelN true s37_T 8 s37_d_8_1 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 238 [2606527713110009382,12835852820920019039,6563541458381426282,14761988300828513713,7090040847028924381,4640943700805660912,13452324324262960923,16586166625244021185,14757802559426646978,17578618911705999836,17375786852869492530,16520651458972388432,1926610183577643793,16437665970951245586,15274171216332115121,1721604673762120785,9199564013902282031,1120530022378984984,17924795179717078733,12809920366489850339,12330115886082248394,6150424938901792033,6120865554302393951,7506465994491471]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_2 : List (List Nat) := [[w52,w2,w4,w1,w5,w60],[w2,w67,w4,w1,w5,w60],[w68,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w29,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_2 : LevelN true s37_T 8 s37_d_8_2 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 241 [12348693278770708929,6144547896025789461,15124531328012194325,2051216984223041733,7951864789176205739,1575749167666132829,10732748760593932079,12689738230925485410,2459650547530407457,6872029802536903204,14694582573587390046,1611075842160152354,5113190954860737974,13915097739007083249,4827312670994249137,3687902200145627980,13024479718782692946,13993578285096039212,8623019189202600188,14275316213959564459,8623019189202600188,17662023129596107947,12339371974105067428,2434102667159841604,169230844359]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_3 : List (List Nat) := [[w40,w2,w4,w1,w5,w60],[w2,w4,w1,w5,w60,w75],[w2,w4,w1,w5,w75],[w83,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_3 : LevelN true s37_T 8 s37_d_8_3 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 244 [12368977889770453690,2182755603023504859,15903014764561816362,3435610697823468764,15826182035879212539,12341073389847100123,18229535541892458212,2439613018866312221,14407527601635408223,17430164016951868799,18175207787826510932,3836926041948079347,2612438703714323503,13182782624406669042,2024643679682736271,17430089430233904196,8006600731730583009,18222408269490438620,1437744477648178543,7071329768805299087,9868040246241325666,12330338524415796260,2180785328426863247,2400176374397207472,2644213637084945986,2613235615466138959,2342890991394]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_4 : List (List Nat) := [[w83,w2,w4,w1,w5],[w2,w4,w1,w210,w5,w60],[w2,w4,w1,w5,w60,w71],[w201,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_4 : LevelN true s37_T 8 s37_d_8_4 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 255 [17634392220597429170,11523008139664237587,6048866717851697663,17633649857396354875,121614898120903666,121704989094715931,2675742572278833691,2607062677961646511,2497544698187752111,3326666861859186799,14812229055701479372,17420542567182416316,18334043452213519162,2027519969275386834,5891204550352815279,3664693813860480284,4835797944356714863,3666681280741158875,13454000726698339243,13057531446509402874,16981731346097609466,9162569807448711716,12371026574315535538,16990717994050202283,13456397396966292154,2456698454541512382,44772019]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8_5 : List (List Nat) := [[w65,w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8_5 : LevelN true s37_T 8 s37_d_8_5 := levelStep_fast (nl := 127) (nx := s37_x_7) (decHints s37_P 65 [5931841845526159906,2468573869515131634,1946030097219854876,1563130678040265136,17450805881613736727,716563126]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
def s37_d_8 : List (List Nat) := ((s37_d_8_0 ++ (s37_d_8_1 ++ s37_d_8_2)) ++ (s37_d_8_3 ++ (s37_d_8_4 ++ s37_d_8_5)))
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := (LevelN_append (LevelN_append s37_l_8_0 (LevelN_append s37_l_8_1 s37_l_8_2)) (LevelN_append s37_l_8_3 (LevelN_append s37_l_8_4 s37_l_8_5)))
def s37_x_8 := toC16 s37_d_8
theorem s37_n_8 : 21 = s37_d_8.length := rfl
def s37_d_9 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_9 : LevelN true s37_T 9 s37_d_9 := levelStep_fast (nl := 21) (nx := s37_x_8) (decHints s37_P 42 [17748956615459362301,9364468180583577105,9292405929640563189,1368002772846583621,4827031696997037044,1823]) s37_cfg s37_l_8 s37_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 10 := lowSearch s37_B s37_l_9 (by decide +kernel)

def s38_T : Nat := 18399737035328388952
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s38_B s16_B s16_L (by decide +kernel)
def s38_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[3,4,6,9,10,15],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,16,64,512,1024,32768]
def s38_QM : List Nat := [1,2,4,32,128]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 31 6 5 32 34636833 1073741823 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [2016]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 10790789361558394304
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s39_B s0_B s0_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[6,10,12,15],[2,4,11,13,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [64,1024,4096,32768]
def s39_QM : List Nat := [4,16,2048,8192,16384]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 31 4 5 32 33825 1048575 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [2016]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 6034915586180404160
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s40_B s31_B s31_L (by decide +kernel)
def s40_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[],[6,7,9,12,14],[1,2,4,11,13,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [64,128,512,4096,16384]
def s40_QM : List Nat := [2,4,16,2048,8192,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 5 6 64 17043521 1073741823 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [45024]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 3987730908807906338
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (17361641481138401520,8,[0,1,3,4],false) := mkSlice (w := 4) s41_B s32_B s32_L (by decide +kernel)
def s41_Z : List SliceD := [(17361641481138401520,8,[0,1,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[],[1,14,16,17,22,25,26,28],[0,3,9,15,21,27,30])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,16384,65536,131072,4194304,33554432,67108864,268435456]
def s41_QM : List Nat := [1,8,512,32768,2097152,134217728,1073741824]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 127 8 7 128 567382630219905 72057594037927935 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_8 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [102368]) s41_cfg (LevelN_nil true s41_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 1095342606356017228
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (12297829382473034410,8,[1,2,3,4],false) := mkSlice (w := 1) s42_B s32_B s32_L (by decide +kernel)
def s42_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[],[2,3,6,13,14,16,21,25],[0,7,10,15,18,29])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [4,8,64,8192,16384,65536,2097152,33554432]
def s42_QM : List Nat := [1,128,1024,32768,262144,536870912]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 63 8 6 64 4467856773185 281474976710655 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_8 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [118752]) s42_cfg (LevelN_nil true s42_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 4569629424850998720
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (14757395258967641292,6,[0,3,4,2],false) := mkSlice (w := 2) s43_B s10_B s10_L (by decide +kernel)
def s43_Z : List SliceD := [(14757395258967641292,6,[0,3,4,2],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[],[6,7,10,12,22,27,29],[2,4,11,13,23,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [64,128,1024,4096,4194304,134217728,536870912]
def s43_QM : List Nat := [4,16,2048,8192,8388608,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 127 7 7 128 4432676798593 562949953421311 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_6 : List (List Nat) := [[w2,w4,w1,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [131040]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def stop_T : Nat := 1238132849348899908
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,1,17),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (217020518514230019,5,[0,3,5,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (280375465148160,5,[1,0,5,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3472328296227680304,5,[5,0,4,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1431655765,5,[4,2,3,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,4,5],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592318504960,6,[0,1,4,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,2,3,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374686483949813760,7,[1,5,2,0],false) := mkSlice (w := 24) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (225176545447116,6,[2,3,5,0],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292520605548544,6,[5,2,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (93823560602965,6,[5,2,3,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395258967641292,9,[3,5,0,4,2],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,5,3,4],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18446462603027742720,9,[2,5,1,3,0],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,2,5,3,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,8,[1,4,0,3],false) := mkSlice (w := 36) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4294967295,8,[0,2,4,1,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,5,0,3],false) := mkSlice (w := 20) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374966859414961920,10,[1,4,5,0,2],false) := mkSlice (w := 8) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13889313184910721216,5,[3,5,0,4],true) := mkSlice (w := 6) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16557098929935,5,[0,3,5,1],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16711935,6,[2,0,4,1],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4278255360,7,[0,4,1,2],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,4,5,0,3],false) := mkSlice (w := 4) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446744069414584320,9,[2,1,4,0,3],false) := mkSlice (w := 32) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,3,5,1,4],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18446462598732840960,6,[2,1,3,0],false) := mkSlice (w := 48) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757395255531667456,6,[0,2,4,3],true) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(217020518514230019,5,[0,3,5,4],false),(280375465148160,5,[1,0,5,2],false),(2863311530,5,[1,2,3,4],false),(3472328296227680304,5,[5,0,4,3],false),(1431655765,5,[4,2,3,1],false),(1080880403494997760,6,[0,1,4,5],false),(1085102592318504960,6,[0,1,4,3],false),(2459565876494606882,6,[5,2,3,4],false),(18374686483949813760,7,[1,5,2,0],false),(225176545447116,6,[2,3,5,0],true),(3689292520605548544,6,[5,2,3,0],false),(93823560602965,6,[5,2,3,1],false),(14757395258967641292,9,[3,5,0,4,2],true),(12297829382473034410,8,[1,2,5,3,4],false),(18446462603027742720,9,[2,5,1,3,0],false),(6148914691236517205,8,[4,2,5,3,1],false),(17361641477096079360,8,[1,4,0,3],false),(4294967295,8,[0,2,4,1,3],false),(17361376567555522560,5,[1,5,0,3],false),(18374966859414961920,10,[1,4,5,0,2],false),(13889313184910721216,5,[3,5,0,4],true),(16557098929935,5,[0,3,5,1],false),(16711935,6,[2,0,4,1],false),(4278255360,7,[0,4,1,2],false),(17361641481138401520,9,[1,4,5,0,3],false),(18446744069414584320,9,[2,1,4,0,3],false),(1085102592571150095,7,[0,3,5,1,4],false),(18446462598732840960,6,[2,1,3,0],false),(14757395255531667456,6,[0,2,4,3],true)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3),(0,1,2)]),(1,[(1,2,3),(2,0,1)]),(2,[(0,0,3)]),(2,[(3,0,3)]),(3,[(0,1,2),(0,0,3)]),(4,[(0,0,3)]),(5,[(3,0,1),(0,0,2)]),(6,[(3,0,1),(0,0,2)]),(7,[(0,0,2)]),(8,[(1,0,1),(1,0,3)]),(0,[(0,0,3)]),(8,[(2,0,3),(1,0,1)]),(7,[(0,0,2),(3,0,2)]),(8,[(2,0,3)]),(8,[(1,0,3)]),(9,[(0,1,2)]),(8,[(1,1,2),(1,0,3)]),(8,[(3,1,2),(1,0,3)]),(8,[(3,1,2),(2,0,3)]),(10,[]),(11,[]),(12,[(3,3,4),(2,2,3)]),(13,[(0,0,4),(0,2,3)]),(14,[(0,1,3),(1,2,4)]),(12,[(0,0,1),(0,2,3)]),(15,[(0,0,4),(0,2,3)]),(3,[(0,1,2)]),(13,[(0,0,4),(3,2,3)]),(15,[(0,0,4),(3,2,3)]),(7,[(3,0,2)]),(0,[(0,0,3),(2,1,2)]),(3,[(0,1,2),(3,0,3)]),(16,[(2,0,2),(0,1,2)]),(5,[(3,0,1)]),(16,[]),(16,[(2,0,2),(1,4,1)]),(17,[]),(18,[(0,1,3)]),(0,[(0,1,2)]),(19,[]),(16,[(2,0,2)]),(20,[(0,0,1)]),(21,[(0,1,2)]),(22,[]),(16,[(0,1,2),(1,4,0)]),(5,[(0,0,2)]),(3,[(0,0,3)]),(16,[(0,0,1),(1,4,2)]),(0,[]),(23,[(0,1,2),(1,4,0)]),(7,[(3,0,1)]),(17,[(0,2,3),(1,5,0)]),(19,[(0,0,1),(3,5,3)]),(16,[(0,0,1),(3,4,2)]),(23,[(0,1,2),(3,4,0)]),(17,[(0,2,3),(3,5,0)]),(16,[(0,0,1),(2,0,2)]),(12,[(2,2,3)]),(14,[]),(12,[]),(15,[]),(9,[]),(24,[]),(25,[]),(13,[]),(7,[]),(20,[]),(16,[(0,1,2),(0,0,1)]),(26,[]),(3,[]),(24,[(2,0,3),(0,0,1)]),(17,[(0,2,3),(3,5,1)]),(8,[(3,0,2)]),(16,[(0,0,1)]),(12,[(2,1,3),(3,5,4)]),(23,[(0,1,2)]),(17,[(0,2,3)]),(12,[(3,2,4)]),(24,[(0,0,3)]),(19,[(0,0,3),(3,5,4)]),(14,[(0,2,4),(3,5,0)]),(16,[(0,0,2)]),(14,[(0,2,4)]),(19,[(0,0,3),(3,5,1)]),(16,[(0,0,2),(3,4,1)]),(12,[(1,2,3)]),(19,[(2,1,3),(0,0,3)]),(16,[(2,1,2),(0,0,2)]),(24,[(2,0,3)]),(19,[(2,0,3),(3,5,4)]),(19,[(2,0,3),(3,5,1)]),(16,[(2,0,2),(3,4,1)]),(12,[(0,2,3)]),(19,[(2,0,3),(0,1,3)]),(13,[(0,0,1)]),(19,[(2,0,3),(0,0,4)]),(19,[(2,0,3),(0,0,1)]),(19,[(0,1,4),(2,0,3)]),(19,[(2,0,3)]),(27,[]),(19,[(2,0,3),(0,1,2)]),(19,[(0,3,4),(3,5,0)]),(16,[(2,1,2)]),(19,[(0,3,4),(3,5,1)]),(19,[(3,3,4),(3,5,0)]),(16,[(0,1,2)]),(19,[(3,3,4),(3,5,1)]),(24,[(0,1,3),(3,5,0)]),(19,[(0,1,3),(3,5,0)]),(14,[(2,0,4)]),(5,[]),(19,[(0,0,4),(0,1,3)]),(19,[(0,1,3),(0,0,1)]),(28,[]),(8,[(0,0,1)]),(19,[(0,1,3),(0,0,2)]),(19,[(0,1,3),(0,1,4)]),(24,[(2,1,3),(3,5,0)]),(19,[(2,1,3),(3,5,0)]),(14,[(0,0,4)]),(12,[(0,1,2)]),(14,[(2,1,4)]),(25,[(0,0,1),(0,5,2)]),(19,[(0,0,4),(3,5,1)]),(25,[(0,0,1),(3,5,2)]),(19,[(0,0,1),(1,5,3)]),(12,[(3,3,4)]),(14,[(2,0,2)]),(24,[(0,0,1)]),(25,[(0,1,2)]),(19,[(0,1,4),(3,5,0)]),(25,[(0,0,2),(3,5,1)]),(19,[(0,0,3)]),(19,[(0,3,4)]),(12,[(0,2,4)]),(19,[(3,3,4)]),(19,[(0,1,3)]),(19,[(2,1,3)]),(19,[(0,2,3)]),(14,[(0,1,4)]),(19,[(2,2,3)]),(12,[(2,1,2)]),(19,[(0,0,4)]),(19,[(0,0,1)]),(23,[]),(19,[(0,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,10,12,13,14,15,17,18,21,25,26,27,28,29,34,38,40,43,45,47,50,51,53,56,60],[1,4,5,7,8,9,11,16,22,24,30,31,32,35,37,42,46,52,54,55,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,1024,4096,8192,16384,32768,131072,262144,2097152,33554432,67108864,134217728,268435456,536870912,17179869184,274877906944,1099511627776,8796093022208,35184372088832,140737488355328,1125899906842624,2251799813685248,9007199254740992,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [2,16,32,128,256,512,2048,65536,4194304,16777216,1073741824,2147483648,4294967296,34359738368,137438953472,4398046511104,70368744177664,4503599627370496,18014398509481984,36028797018963968,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 146 146 33554431 25 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,33554431]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[20,19,64,60,59,36,58,62,34,63,10,48,8,61,68,13],[39,40,26,88,81,43,32,2,5,0,78,105,87,22,47,53],[56,7,4,65,15,25,52,33,6,38,77,92,110,1,93,50],[73,86,98,102,132,146,147,14,42,45,46,82,9,27,29,125],[49,89,28,66,83,90,96,112,23,24,79,12,51,57,69,133],[135,143,153,154,155,85,95,148,150,55,152,67,70,97,118,123],[129,130,136,142,145,149,35,44,151,156,158,128,137,30,31,72],[157,76,84,91,100,108,111,115,117,138,140,11,54,71,107,114],[119,172,159,74,75,80,94,99,113,116,120,124,131,162,163,164],[165,141,144,3,16,17,18,21,37,41,101,103,104,106,109,121],[122,126,127,134,160,161,166,167,168,169,139,170,171,173,174,175],[176,177,178,179,180,181,182,183]]
def stop_d_2 : List (List Nat) := [[w217,w218,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [235]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w220,w217,w221,w219],[w222,w217,w221,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 1 [173]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w217,w5,w221,w219],[w222,w10,w155,w221,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 11 [13243916384813690157,199145422]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w10,w155,w5,w221,w219],[w222,w10,w155,w1,w223,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 16 [8997026008316894076,15064289432954436797,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 2 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w10,w155,w1,w5,w221,w224],[w225,w10,w155,w67,w1,w223],[w10,w155,w1,w223,w5,w221],[w10,w155,w67,w223,w5,w219],[w226,w10,w155,w67,w223,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 88 [1980595006006693659,18283977580815167567,13597691906274369281,13170440370660883677,17415895912285319660,16968661443328908292,15051505286410693867,15842324819019151307,16946424442105219964,16968696346941553899,13672281881677126414,781628534460]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 5 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w227,w10,w155,w1,w5,w224],[w10,w155,w67,w1,w223,w5,w224],[w10,w155,w67,w1,w223,w5],[w225,w10,w155,w67,w1,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 5) (nx := stop_x_6) (decHints stop_P 167 [2044353880766939617,2192369476625359006,1351444152188735276,13883487209906785068,14635298864814015674,13415690349372879021,13024049185310620855,15903306208364115918,16482347601346348219,16208985860571849410,13457570106515439119,13975146547250314689,3421868318868049435,3336018658447195834,8138024382844980157,13238897418389423887,13608983136112987047,17442162020974720180,14343733301332086560,2590430897437333190,13536893261920334655,228]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w225,w10,w155,w67,w1,w5],[w2,w4,w1,w228,w223,w5,w60],[w2,w4,w229,w1,w223,w5,w60],[w227,w4,w230,w1,w223,w5,w60],[w231,w4,w230,w5,w60,w224],[w164,w227,w4,w1,w223,w5,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 5) (nx := stop_x_6) (decHints stop_P 260 [1093532423668428831,3256369777096880375,13640035424066073151,3335986229902708555,5413590768586596141,5436111734247861534,3251118929490677549,6794643420306673516,11284943884280110236,14613635075706510556,12896140566400191949,13602538653240519628,14750124731865548213,11248702464897784603,9861787090587013368,13093576781924267484,17493315505124196794,3529748833582902722,3183109050052230415,17071963031208660507,14974766801650520044,13385227755647389945,14540380190581965537,11581582228100624627,14672921899078564363,13405985436718643723,18209478035591793568,14649450698486172496,2291168175226608942,14753180830628111297,14978332314722550202,14902054713922862526,13746325137738289118,53827915599550]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w164,w231,w4,w5,w60,w224],[w227,w232,w2,w4,w1,w223,w60,w224],[w227,w232,w2,w4,w1,w223,w60],[w227,w2,w4,w1,w223,w5,w221,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 5) (nx := stop_x_6) (decHints stop_P 122 [841527513966293178,15986456906581102043,11581582176561012443,11581582429658331659,15986548023201151499,16487150315017400655,13093879181829062064,7784131926836295607,6578470753516874875,1966695466315684779,5425602438327282459,7790044748671970460,18301956658508414491,14830307177760100332,445893]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 14 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w10,w155,w67,w1,w5,w224],[w227,w10,w2,w1,w5,w60,w224],[w2,w4,w1,w228,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 182 [711856838943043600,13429183027601227840,13555761742201125796,13579057675346676,1134397426237488,1154576274031279012,13433686665082048512,2163903186167954343,1432386971017989212,3322495716407916000,2166301996744716331,839664143940064224,12734503681288700090,6944674505337578928,17429019316259084912,921882994519388082,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w2,w4,w229,w1,w5,w60,w224],[w227,w155,w2,w4,w1,w5,w224],[w233,w2,w4,w1,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 173 [10095817064672486625,13313732431868300315,18308283760221731009,1099642656267709184,12358147577483287224,6345327100854149809,2228534214617176079,9295104243853562545,3441593299528511969,13119021061576203996,13437518330496160434,1864680532913191847,3103737891766997681,17850716033354801841,2165598305750150402,14748069550123889121,1288062607102356395,32993463885854]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w227,w4,w230,w1,w5,w60,w224],[w234,w4,w230,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 115 [12734541482501866977,6774292877921620215,16157924853021126842,11542690789760990739,16175706904977717883,6778445334637048769,2178629286248849408,14664266505215753419,2238566852195381535,4472602599771623665,2162784124332421088,12817311382260956363,1091587651932668]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w164,w227,w4,w1,w5,w60,w224],[w164,w234,w4,w1,w5,w60,w224],[w227,w232,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 177 [26476995377365040,3600540743178587040,14389205647093376480,8908648928048610836,13970302004417660858,3458820451982938612,2183132956171735008,15844491138398112987,18311562261864513055,810104638322302996,13025762186118302540,16487150311811894704,5439005894404607408,2163886692275796811,13236330782436360673,770312482192231098,12767558923090780446,14322096892760273079,16175657855710405878,4896609007587771377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w227,w2,w67,w4,w1,w223,w5,w60],[w2,w231,w67,w4,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 174 [17633874425808694444,14978622379666575328,13024045904008495070,16266455720178810836,14258881438481609200,5700278335590220221,4895902957251441074,12806479091121372975,17710908899411805649,13029108037589187120,841661905948606960,17658417376279187642,6655718946548567376,838718514775350620,13405985436717855466,837863843786629296,17343567433045822475,13425424803646102148,13406665958237277088,6763725995634396064,14253283510088746559,1493]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 13 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w117,w2,w4,w1,w5,w60,w224],[w235,w2,w4,w1,w5,w60,w224],[w236,w0,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 180 [18108889423213196099,1106494561484746676,17772593976993445311,11212196824191338148,18167235010821029429,2232411691626250270,1148681920831274928,12725767275509947151,289358493171201081,12707750777968852994,16379750794241716485,2166232459616587887,2162263554386946319,2495542996397975823,7162943657099535396,2192441655726838499,16158472488699937248,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w2,w84,w4,w1,w5,w60,w224],[w2,w237,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 144 [12902900765612458610,12746892434610621256,1169635138168643829,13360938425453360662,17393167340501930326,4264499189225021792,7737449236869843729,2604806178242737679,3476849487316395046,6558841946657288192,6779334748419531280,2162266646764327392,282054548219510529,30]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w10,w155,w4,w1,w5,w60,w224],[w10,w2,w59,w1,w5,w60,w224],[w10,w2,w67,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 195 [7072496546379592482,2460904124182639330,12466247309638636003,1346609536429981969,280296373292347409,1375593994163339521,12759560946030417681,4472561853397266920,1157724369305476715,10024469511842794270,7760254876789730078,434143266884149534,135389877742099987,854523590870237187,3407900054156231710,16146232257865784833,13479186774900060401,7684]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w10,w2,w4,w69,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 125 [2360431631768150032,10020915402295599136,614700361519419,12790646327227057761,144961825417527302,16231043495779904398,72090664751208626,482976025718848768,16145438246666201856,3416857765064337586,503441074]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w10,w2,w4,w1,w5,w238,w60,w224],[w239,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 194 [1255123412797480976,17298366990969279665,6944550990479630532,16145405014457798912,7723136662367117369,16230414509498434017,4469453791258863281,4470173407928917611,1153253565284302699,2392316524417724896,12779832217834701121,1808499883931734026,8471405859765813,12686923724207751185,2192116083510542824,4112]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w240,w2,w4,w1,w5,w60,w224],[w9,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 136 [1171006273796399987,6558841946925723680,16379750794241718960,135868514815946831,4259344403926887198,15123120654380032028,2441106635236312824,5743210073881519908,12779832217836696827,13374382131226480666,18176241144976219033,17992410059256011614,6200086]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w2,w241,w4,w1,w5,w60,w224],[w158,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 163 [87834000257634,852151626695684,649928069146325083,135868518858208521,12951142730027772702,843223935678619147,54267202541390878,1230383624625546014,12779832217836394263,1808499892487983618,8462747205697077,3815873455281209361,1167822856311734544,11815826166466100993,1052747]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w242,w2,w4,w1,w5,w60,w224],[w155,w2,w59,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 225 [4270451740307059555,12949450795584263092,12828287431682470837,359783550233951059,3101620095610003003,4263707265779020464,13843567176763244574,13892403847940290300,3103845588039416588,1459400342926107377,3132019530535738900,12821997400565658295,9287180180290211371,1302404590335080491,13959957872182889745,13514224127417303480,1242167836179241915,100787149973074929,16216636576755331345,917340949417345039,917340949537755825,917533330612806075,123148]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w155,w2,w67,w4,w1,w5,w224],[w155,w2,w243,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 181 [4611721478820333158,12471839704195391552,1576490710656772576,15063714818677592333,4521879971045490928,1377344002746298849,16334859399868010771,4967719637530192768,10571403059612290603,16222301351396423979,13668914915102670259,16220764898415296017,1230556994349374387,1211767461784853567,1995318594952564190,4601304506606674219,33112869026748]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w155,w2,w4,w69,w1,w5,w224],[w244,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 133 [570678516254310,152561637135353607,14258509025215785950,13527419903249474800,13528337246763924236,2460133241707872459,12779827143872966929,3476795680137161493,6778040457014382929,17343891030112472832,12682400498112728019,67570543977288688,263886821274352]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w245,w2,w4,w1,w5,w60,w224],[w246,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 165 [4270451740557599346,12949450795566371764,12900345017415676853,503881146091248723,3101620095611051067,4263532379005694640,2017677624508955420,13961678709115895838,4869329012357122257,7716661848626664259,1589782425315422481,359780358009540614,1153222723298046689,16501488232496517121,815198186246401]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w247,w2,w4,w1,w5,w60,w224],[w248,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 130 [1171006274333270931,12707750789401047040,3627181461476715269,16153896313156207870,5899746904252292689,2604458878788821022,8770494858782845225,1923418664587074459,2545752406173816336,11186472949804369150,3339896196282049886]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := [[w249,w2,w4,w1,w5,w60,w224],[w2,w250,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 141 [1171006273514279522,12707750789401047040,2546317555184872197,16501947561849586942,5768018258314377905,5819183981776535582,16149961247006142542,411430517594919055,10377733958328320091,2166759590431033609,6265549083153083963,15403931207404097083,1969345]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := [[w251,w2,w4,w1,w5,w60,w224],[w67,w4,w230,w1,w5,w60,w224],[w4,w230,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 181 [8088535781345337392,6558841947462594624,5755688905606291472,3403346997776768528,12687168203409043924,580689421148324083,4824532903544499998,270216183801962525,4679240893307232000,16230417936815473632,792912818443518213,809534256564915661,4682850874537664572,1882242832128594959,1157717707909437983,15280433152319756831,1161431729173495004,4680383286977236737,1052877]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := [[w164,w67,w4,w1,w5,w60,w224],[w164,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 90 [342273642813464576,846677537400037120,73712985834540094,2165035958505955630,282532570733431819,1305782341587690270,1305780082196812319,136445068007162399,1103872376849]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := [[w227,w2,w67,w4,w1,w5,w60,w224],[w227,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 202 [437997148869539552,2268490008139708928,6663932872728380419,4256407177638074,16144047871253940255,25963928496377028,13411177493914588624,2163903186167954343,3316291814751027037,4270457064435426227,6573948197754897940,13059102400466430779,1181898791364148115,17333243085605548221,1264391917700841681,76608552948142395,4785204445778609,6655226359755841083,269536285]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := [[w234,w2,w67,w4,w1,w5,w60,w224],[w252,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 172 [13120133699578742496,17708223085487177904,17374873003082320658,17658415204435038051,8211716062679416980,13835076402855145472,12682225542403784709,423652850000014858,414531004974312961,420454024645184286,17667441415081504542,4652271329611145298,12682154625776783424,5000514294955137797,16501503520262741472,16509645053527128753,1378602660994561]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := [[w66,w2,w4,w1,w5,w60,w224],[w253,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 196 [1447361923239715120,8082577807727728148,1175881031043006785,12689738231462342672,4264365345231343618,3403346997494677985,4251697540364480982,1166979169781150495,7130938863248617217,6138442718529982493,1563049491162403093,6222008844554514779,121626881065112660,26478323559411739,12324999715109535761,5701082212274077968,11868]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := ((((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8)))) ++ (((stop_d_9_9 ++ stop_d_9_10) ++ (stop_d_9_11 ++ stop_d_9_12)) ++ ((stop_d_9_13 ++ stop_d_9_14) ++ (stop_d_9_15 ++ (stop_d_9_16 ++ stop_d_9_17)))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_9_9 stop_l_9_10) (LevelN_append stop_l_9_11 stop_l_9_12)) (LevelN_append (LevelN_append stop_l_9_13 stop_l_9_14) (LevelN_append stop_l_9_15 (LevelN_append stop_l_9_16 stop_l_9_17)))))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 38 = stop_d_9.length := rfl
def stop_d_10_0 : List (List Nat) := [[w0,w2,w4,w1,w5,w60,w224],[w10,w2,w4,w1,w5,w60,w224],[w87,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 221 [3723693177127051748,3906366050242606515,2532118463121667005,2576606759252861731,4498110287832099,67693211406826395,2821261230153662704,2485184017341753903,5949978735958712930,17608561274799711268,17431136059902059761,9046442523052675457,8606778118525320465,3690462275350774579,3906366025745412955,8228701632528418111,16653891624164799038,16718856632655561201,4753553938986344049,1512]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := [[w73,w2,w4,w1,w5,w60,w224],[w155,w2,w4,w1,w5,w60,w224],[w236,w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 240 [8250364874637584247,7071304466278232610,16323464630296179298,17430934443134972529,14470004922455686225,5906504248730263183,10877111480934098408,3869493296983405363,4123383241500717915,3617008689097155381,868392025306840674,7160548395400507149,4427866163037626142,7052850211491023933,15505625500121247518,2501453009442197091,6567851494026146418,2677716680094127090,10096545786496953375,16585470369992510763,7884980455799437505,17383646492540135053,8557298201750803]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := [[w254,w2,w4,w1,w5,w60,w224],[w255,w2,w4,w1,w5,w60,w224],[w2,w59,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 218 [9839643030879156633,4554743802437863303,2563285338415313726,4508721368123172899,17342205471249604226,137745175665405940,2603688517259935295,2461366212538433316,2748922208874508891,10800228399588741503,12361523335277325970,6809980735735619468,10781406040713507305,17502150579534442846,10138160348947146737,1289283067826999903,9435557652042217519,10991078808272069873,8660276829550315672,9437488668205873310,1512]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_3 : List (List Nat) := [[w2,w67,w4,w1,w5,w60,w224],[w2,w243,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10_3 : LevelN true stop_T 10 stop_d_10_3 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 152 [17689910946920603696,10090526560762470503,13843611566013985008,505518402432175112,6607051266499508215,3409299985884378544,17574288075381510293,6709906321497067361,17734927256336396351,16623056839272763233,12819529609524695889,11007101365406398666,6149814307355137054,6221253769008887131,16816023507748932223,1663946632272561]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_4 : List (List Nat) := [[w2,w4,w69,w1,w5,w60,w224],[w2,w4,w1,w5,w238,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10_4 : LevelN true stop_T 10 stop_d_10_4 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 153 [8215412357298324144,16597443112698310686,13254854751774842497,7111798625766860608,12839642624133556254,10991166252962896645,9504677583866267800,12690688451502677607,6534885718828326658,2198294409841431123,9175052154644147115,9837918230882968668,8499800293736259175,6803076366970283445,1641]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ (stop_d_10_2 ++ (stop_d_10_3 ++ stop_d_10_4)))
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) (LevelN_append stop_l_10_2 (LevelN_append stop_l_10_3 stop_l_10_4)))
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 13 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w2,w4,w1,w5,w60,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 13) (nx := stop_x_10) (decHints stop_P 52 [6603112116159071405,17987130427678990110,2253405492699733873,8482348793578079817,3422273344118355263,26991]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1238132849348899908
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 2) (p1 := 3) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127822__k14

theorem PEqualNP.Outside.V_meta_127822__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238132849348899908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238132849348899908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127822__k14.upper, PEqualNP.Outside.V_meta_127822__k14.lower⟩
