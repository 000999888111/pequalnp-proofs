import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127438__k13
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
def w0:=0xff00ff00ff00ff00
def w1:=0xffff0000ffff0000
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xf0f0f0f0f0f0f0f0
def w4:=0xcccccccccccccccc
def w5:=0xffffffff00000000
def w6:=0xeeeeeeeeeeeeeeee
def w7:=0xf0f0f0f000000000
def w8:=0xeeee0000eeee0000
def w9:=0xffaaffaaffaaffaa
def w10:=0xff000000ff000000
def w11:=0xfff0fff0fff0fff0
def w12:=0xff000000ff0000
def w13:=0xee00ee00ee00ee00
def w14:=0xf000f000f000f0
def w15:=0xffffaaaaffffaaaa
def w16:=0xf0f00000f0f0000
def w17:=0x5500550055005500
def w18:=0xff0fff00ff0fff00
def w19:=0xfff00000fff00000
def w20:=0xf000f000f000f000
def w21:=0xf0a0f0affaaffaa
def w22:=0xf000f00ff00ff00
def w23:=0xeeeeaaaaeeeeaaaa
def w24:=0xffeeff00ffeeff00
def w25:=0x4444444444444444
def w26:=0xf000f000f000f00
def w27:=0xffaaaaaaffaaaaaa
def w28:=0xf0fff0f000ff0000
def w29:=0xff0f0000ff0f0000
def w30:=0xf0f00000f0f00000
def w31:=0xffaa0000ffaa0000
def w32:=0x1111ffff00000000
def w33:=0x5555000055550000
def w34:=0xffaaffaa00000000
def w35:=0xa0a0a0a0a0a0a0a0
def w36:=0xaaffaaaaaaffaaaa
def w37:=0xff00ffff00000000
def w38:=0xfff0ff00fff0ff00
def w39:=0x11ff11ff00000000
def w40:=0xe0e0e0e0e0e0e0e0
def w41:=0x1100ffaa1100ffaa
def w42:=0xeeaaeeaaeeaaeeaa
def w43:=0xf0f0000ffff0000
def w44:=0xfafafafaaaaaaaaa
def w45:=0xffffff00ffffff00
def w46:=0x10f010f010f010f0
def w47:=0x3030303030303030
def w48:=0x5050505050505050
def w49:=0xfef0fef0fef0fef0
def w50:=0xfff0fff0ff00ff00
def w51:=0x3300330033003300
def w52:=0x1100ff001100ff00
def w53:=0xee00eeeeee00eeee
def w54:=0xfefef0f0eeee0000
def w55:=0xeeee0000eeee
def w56:=0xccfcccfcccfcccfc
def w57:=0xffccffccffccffcc
def w58:=0xff000000ff00
def w59:=0xee000000ee0000
def w60:=0xe0e00000e0e0000
def w61:=0xf00ff000f00ff00
def w62:=0xf0fff0ff00000000
def w63:=0xeee0eee0eee0eee0
def w64:=0xf0ff0000f0ff0000
def w65:=0xfffff0f0ffff0000
def w66:=0xf0f0f000f0f0f0
def w67:=0xff00aa00ff00aa
def w68:=0xafaaafaaafaaafaa
def w69:=0xfff0fff000000000
def w70:=0xaa00aa00aa00aa
def w71:=0xee00ee00ee00ee
def w72:=0x11ff000011ff0000
def w73:=0xfef0fef0ee00ee00
def w74:=0xaaaa0000aaaa0000
def w75:=0xe0e0eeeee0e0eeee
def w76:=0xee0eee00ee0eee00
def w77:=0xe0e0e0e0e0e0e0e
def w78:=0xff00ff00ff00ff0
def w79:=0xf000f00000000000
def w80:=0xfafafafafafafafa
def w81:=0xaaff0000aaff0000
def w82:=0xf0f0ffff00000000
def w83:=0xfafafafa00000000
def w84:=0xf0a0f0a0f0a0f0a
def w85:=0xee0eee0eee0eee0e
def w86:=0xeeaeeeaaeeaeeeaa
def w87:=0x55000000550000
def w88:=0xee00aa00ee00aa
def w89:=0xffff0000ffff00
def w90:=0x3333000033330000
def w91:=0xafafaaaaffffaaaa
def w92:=0xf000f0f000000000
def w93:=0xf0a0f0a0f0a0f0a0
def w94:=0xf0ff000000ff0000
def w95:=0xfaaafaaafaaafaaa
def w96:=0xfcfcfcfcfcfcfcfc
def w97:=0xfff0f0f0fff0f0f0
def w98:=0xee000000ee000000
def w99:=0xeee00000eee00000
def w100:=0xfff00000fff0000
def w101:=0x2222222222222222
def w102:=0xa0f0a0f0a0f0a0f0
def w103:=0xcc00cc00cc00cc00
def w104:=0xcc0ccc0ccc0ccc0c
def w105:=0xecececececececec
def w106:=0xff0fff00ffffff00
def w107:=0xffeeffaaffeeffaa
def w108:=0xeeeee000eeeee
def w109:=0xf0000000f0000
def w110:=0xf0f0a0affffaaaa
def w111:=0x3030303000000000
def w112:=0x30f030f030f030f0
def w113:=0x5050505000000000
def w114:=0x5500000055000000
def w115:=0xafaaafaaffaaffaa
def w116:=0xf000ff000000ff00
def w117:=0xf000ff00f000ff00
def w118:=0xfcfcfcfccccccccc
def w119:=0xfefef0f0fefef0f0
def w120:=0xf0000000f00000
def w121:=0x1f1f00001f1f0000
def w122:=0x5544554455445544
def w123:=0xaf00af00af00af00
def w124:=0xafafaaaaafafaaaa
def w125:=0xf0a0f0a000000000
def w126:=0xfc00fc00cc00cc00
def w127:=0xfcfc0000fcfc0000
def w128:=0xfcfcfcfc00000000
def w129:=0xfefef0f00e0e0000
def w130:=0xff0eff00ff0eff00
def w131:=0xffaaffff00000000
def w132:=0xffaf0000ffaf0000
def w133:=0xffcc0000ffcc0000
def w134:=0xffffccccffffcccc
def w135:=0x50005000500050
def w136:=0x500050f0f0f0f0
def w137:=0xeeeeee00eeeeee
def w138:=0xa0a0a0a0a0a0a0a
def w139:=0x11ff00aa11ff00aa
def w140:=0x22aa22aa22aa22aa
def w141:=0x3303330033033300
def w142:=0x5000500050005000
def w143:=0x8888888888888888
def w144:=0xaafaaafaaafaaafa
def w145:=0xc0c0c0c0c0c0c0c0
def w146:=0xccff0000ccff0000
def w147:=0xeeeeee00eeeeee00
def w148:=0xf5f0f5f0f5f0f5f0
def w149:=0xfafa0000fafa0000
def w150:=0xfef0f0f0fef0f0f0
def w151:=0xff00aa00ff00aa00
def w152:=0xffafaaaaffafaaaa
def w153:=0xffe0ffe0ffe0ffe0
def w154:=0xfff000f0fff000f0
def w155:=0xfff0f0f0ff000000
def w156:=0xfffaaaaafffaaaaa
def w157:=0xf000f000000000
def w158:=0xf0fff000f0fff0
def w159:=0xfe00f000fe00f0
def w160:=0xf0affaa0f0affaa
def w161:=0xf0f0f00ffffff00
def w162:=0xff00ff0fff0fff0
def w163:=0x3333330033333300
def w164:=0x4c4c4c4c4c4c4c4c
def w165:=0x5550555055505550
def w166:=0xaa00aa00aa00aa00
def w167:=0xafaf0000afaf0000
def w168:=0xf000f0f0f000f0f0
def w169:=0xfc00fc00fc00fc00
def w170:=0xff50ff50ff50ff50
def w171:=0xfffafffafffafffa
def w172:=0xffff00f0ffff00f0
def w173:=0xfffff0f0fffff0f0
def w174:=0xf0ff0000f0ff00
def w175:=0xfc00fc00fc00fc
def w176:=0xaaa0aaa0aaa0aaa
def w177:=0x1110fff01110fff0
def w178:=0x50ff000050ff0000
def w179:=0x50ff50ff00000000
def w180:=0x5454545454545454
def w181:=0x5f0f00005f0f0000
def w182:=0xaa00aaaaaa00aaaa
def w183:=0xaafaaafaaaaaaaaa
def w184:=0xafaaaaaaafaaaaaa
def w185:=0xc0f0c0f0c0f0c0f0
def w186:=0xccfcccfccccccccc
def w187:=0xcf00cf00cf00cf00
def w188:=0xe0eee0eee0eee0ee
def w189:=0xef0fee00ef0fee00
def w190:=0xf0000000f0000000
def w191:=0xf00ff0f0000f0000
def w192:=0xf0a0a0a0f0a0a0a0
def w193:=0xf0a0ffaaf0a0ffaa
def w194:=0xf0c0f0c0f0c0f0c0
def w195:=0xf0f0000000000000
def w196:=0xf0fff0f0f0fff0f0
def w197:=0xfaffaaaafaffaaaa
def w198:=0xfafffafaaaffaaaa
def w199:=0xff0f0000ffff0000
def w200:=0xff0faa0aff0faa0a
def w201:=0xffaaff00ffaaff00
def w202:=0xffafffaf00000000
def w203:=0xffe00000ffe00000
def w204:=0xfff0f0f0fff00000
def w205:=0xfffa0000fffa0000
def w206:=0xffff0f00ffffff00
def w207:=0xf0f000000000
def w208:=0xaf00aa00af00aa
def w209:=0xf00000f0f0f0f0
def w210:=0xfa00fa00fa00fa
def w211:=0xfc00fc00cc00cc
def w212:=0x300ff000300ff00
def w213:=0xc0c0c0c0c0c0c0c
def w214:=0xe00eeee0e00eeee
def w215:=0xf0000000f000000
def w216:=0xf00ff00ff00ff00
def w217:=0xf0f0f00ff0fff00
def w218:=0x1100110011001100
def w219:=0x1f001f001f001f00
def w220:=0x5500ffff00000000
def w221:=0x5f005f005f005f00
def w222:=0x5f0f55005f0f5500
def w223:=0xaaeeaaaaaaeeaaaa
def w224:=0xaf00af00ff00ff00
def w225:=0xafaaaaaaffaaaaaa
def w226:=0xafaaffaaafaaffaa
def w227:=0xbbaabbaabbaabbaa
def w228:=0xcc0ccc00cc0ccc00
def w229:=0xcf00cf00ff00ff00
def w230:=0xddccddccddccddcc
def w231:=0xeeaa0000eeaa0000
def w232:=0xf0f000f0f0f000f0
def w233:=0xf0f0a0a0f0f0a0a0
def w234:=0xf0f0f000f0f0f000
def w235:=0xf0f50000f0f50000
def w236:=0xf0ffa0aaf0ffa0aa
def w237:=0xf0fff0f0000f0000
def w238:=0xf1f1f1f100000000
def w239:=0xfafaaaaafafaaaaa
def w240:=0xfefefafaeeeeaaaa
def w241:=0xff00fff0ff00fff0
def w242:=0xff11ffff00000000
def w243:=0xff500000ff500000
def w244:=0xff55ff00ff55ff00
def w245:=0xffa0ffa0ffa0ffa0
def w246:=0xfff0aaa0fff0aaa0
def w247:=0xffff00f0ffff0000
def w248:=0xaaaa0000aaaa
def w249:=0xf0f00000f0f0
def w250:=0xaa000000aa0000
def w251:=0xaaaaaa00aaaaaa
def w252:=0xcc00cc00cc00cc
def w253:=0xf0f00000f0f000
def w254:=0xff00cc00ff00cc
def w255:=0xff00f000ff0000
def w256:=0x1000f0a1100ffaa
def w257:=0x500050005000500
def w258:=0x500050055005500
def w259:=0xe0a0e0aeeaaeeaa
def w260:=0xe0e0a0a0e0e0a0a
def w261:=0xf0a0000ffaa0000
def w262:=0xf0a0a0a0f0a0a0a
def w263:=0xfff0aaa0fff0aaa
def w264:=0x1100ffaa00000000
def w265:=0x111f0000111f0000
def w266:=0x11ee11aa11ee11aa
def w267:=0x11eeff0011eeff00
def w268:=0x11f111ff00000000
def w269:=0x2020202020202020
def w270:=0x20a020a020a020a0
def w271:=0x3300ffff00000000
def w272:=0x3322332233223322
def w273:=0x3f0f00003f0f0000
def w274:=0x3f0f33003f0f3300
def w275:=0x4454445444544454
def w276:=0x44f444f444f444f4
def w277:=0x5050ffff00000000
def w278:=0x5055505000550000
def w279:=0x5505550055055500
def w280:=0x55aa55aa55aa55aa
def w281:=0x8a8a8a8a8a8a8a8a
def w282:=0xa000a000a000a000
def w283:=0xaaaafafaaaaaaaaa
def w284:=0xaafaaaaaaafaaaaa
def w285:=0xafffaaaaafffaaaa
def w286:=0xb0b0b0b0b0b0b0b0
def w287:=0xbabababababababa
def w288:=0xbbaaffaabbaaffaa
def w289:=0xccccfcfccccccccc
def w290:=0xccdcccdcccdcccdc
def w291:=0xcceecccccceecccc
def w292:=0xcfcf0000cfcf0000
def w293:=0xd0d0d0d0d0d0d0d0
def w294:=0xe0e4e0e400440044
def w295:=0xe0e4e0e4e0e4e0e4
def w296:=0xe0ee0000e0ee0000
def w297:=0xe0ffe0e0e0ffe0e0
def w298:=0xeaeaeaeaeaeaeaea
def w299:=0xeca0eca0eca0eca0
def w300:=0xee00ee44ee00ee44
def w301:=0xeeaa0000ffaaffaa
def w302:=0xeeae0000eeae0000
def w303:=0xeeff0000eeff0000
def w304:=0xeeffaaaaeeffaaaa
def w305:=0xefee0f00efee0f00
def w306:=0xefee0f0affeeffaa
def w307:=0xf000ffff00000000
def w308:=0xf00ff000000f0000
def w309:=0xf030f030f030f030
def w310:=0xf0a0ffaa0000ffaa
def w311:=0xf0e0f0e0f0e0f0e0
def w312:=0xf0f0c0c0f0f0c0c0
def w313:=0xf0f5000000550000
def w314:=0xf0f5f0f000550000
def w315:=0xf0f5f0f500000000
def w316:=0xf0ffa0aa00ff00aa
def w317:=0xf0fff0fa00ff00aa
def w318:=0xf0ffffff00000000
def w319:=0xf2f2f2f2f2f2f2f2
def w320:=0xf5f00000f5f00000
def w321:=0xf5f05500f5f05500
def w322:=0xfaaaaaaafaaaaaaa
def w323:=0xfaaafaaa00000000
def w324:=0xfaaaffaafaaaffaa
def w325:=0xfaff0000faff0000
def w326:=0xfaffaaaaaaffaaaa
def w327:=0xfafff0f0aaff0000
def w328:=0xfcccfcccfcccfccc
def w329:=0xfcf0fcf0fcf0fcf0
def w330:=0xfef0f0f0eee00000
def w331:=0xfefeaaaafefeaaaa
def w332:=0xff000f00ff000f00
def w333:=0xff00cc00ff00cc00
def w334:=0xff00fff000000000
def w335:=0xff0fffff00000000
def w336:=0xff110000ff110000
def w337:=0xff505050ff505050
def w338:=0xff550000ff550000
def w339:=0xffafff00ffafff00
def w340:=0xffafffaaffafffaa
def w341:=0xffccccccffcccccc
def w342:=0xffe0e0e0ffe0e0e0
def w343:=0xffee0000ffee0000
def w344:=0xffeeaaaaffeeaaaa
def w345:=0xffeeffee00000000
def w346:=0xffeeffeeffeeffee
def w347:=0xfff00f00fff0ff00
def w348:=0xfff0ccc0fff0ccc0
def w349:=0xfff0f0f000000000
def w350:=0xfff0ffa0fff0ffa0
def w351:=0xfff0ffc0fff0ffc0
def w352:=0xfffaffaafffaffaa
def w353:=0xfffafffa00000000
def w354:=0xfffafffaffaaffaa
def w355:=0xfffcff00fffcff00
def w356:=0xcccc0000cccc
def w357:=0xfafa0000fafa
def w358:=0xfff00000fff0
def w359:=0xf000000ff0000
def w360:=0xf0000ffff0000
def w361:=0xff0f0000f0000
def w362:=0x33000000330000
def w363:=0x50505000505050
def w364:=0x54005400540054
def w365:=0x550000ffff0000
def w366:=0xa000a000a000a0
def w367:=0xaf000000af0000
def w368:=0xcccccc00cccccc
def w369:=0xeeaaaa00eeaaaa
def w370:=0xf050f000f050f0
def w371:=0xfc000000fc0000
def w372:=0xfcfcfc00fcfcfc
def w373:=0xff00f000ff00f0
def w374:=0x100afaa0100afaa
def w375:=0x302ffaa0302ffaa
def w376:=0x3ff000003ff0000
def w377:=0x5000500ff00ff00
def w378:=0x500550005005500
def w379:=0x500ff000500ff00
def w380:=0x504ffcc0504ffcc
def w381:=0x505000055550000
def w382:=0x5050000ffff0000
def w383:=0x555000005550000
def w384:=0x5ff000005ff0000
def w385:=0xccc0ccc0ccc0ccc
def w386:=0xe0a0e0affaaffaa
def w387:=0xf000000ff000000
def w388:=0xf000000ff00ff00
def w389:=0xf000000fff00000
def w390:=0xf000000ffff0000
def w391:=0xf000f00fff0ff00
def w392:=0xf000f00fff0fff0
def w393:=0xf003f000f003f00
def w394:=0xf005f000f005f00
def w395:=0xf00fff0fff0fff0
def w396:=0xf0a0000ffaaffaa
def w397:=0xf0a0a0affaaaaaa
def w398:=0xf0e0f0affeeffaa
def w399:=0xf0e0f0e0f0e0f0e
def w400:=0xf0f0a0a0f0f0a0a
def w401:=0xf0fff00ffffff00
def w402:=0xf3f00000f3f0000
def w403:=0xf5a0f5a0f5a0f5a
def w404:=0xf5f00000f5f0000
def w405:=0xff00ff0ff00ff00
def w406:=0xff0f0f00ff0f0f0
def w407:=0xfff0000ffff0000
def w408:=0xfff00f00f0f0000
def w409:=0xfff0f000fff0f00
def w410:=0xfff0f00ffffff00
def w411:=0xfffff000fffff00
def w412:=0x10f010b010f010b0
def w413:=0x10f010f000000000
def w414:=0x11ee110011ee1100
def w415:=0x11ff11bb00000000
def w416:=0x11ffaaaa11ffaaaa
def w417:=0x11ffffff00ee0000
def w418:=0x11ffffff00ff0000
def w419:=0x1f0a1f0a1f0a1f0a
def w420:=0x20aa20aa20aa20aa
def w421:=0x22a222a222a222a2
def w422:=0x2a2a2a2a2a2a2a2a
def w423:=0x2aaa2aaa2aaa2aaa
def w424:=0x3000300030003000
def w425:=0x3000ff003000ff00
def w426:=0x3030ffff00000000
def w427:=0x3033303000330000
def w428:=0x30ff000030ff0000
def w429:=0x30ff303000ff0000
def w430:=0x30ff30ff00000000
def w431:=0x3222322232223222
def w432:=0x3232323232323232
def w433:=0x3300000033000000
def w434:=0x4455000044550000
def w435:=0x5000550050005500
def w436:=0x5000ff005000ff00
def w437:=0x5050000050500000
def w438:=0x5055000050550000
def w439:=0x50ff505000ff0000
def w440:=0x50ff505050ff5050
def w441:=0x5400540054005400
def w442:=0x5454000054540000
def w443:=0x5500550000000000
def w444:=0x5500ff005500ff00
def w445:=0x5505000055050000
def w446:=0x5510551055105510
def w447:=0x5544000055440000
def w448:=0x5550000055500000
def w449:=0x5550505055505050
def w450:=0x5550550055505500
def w451:=0x5550555055005500
def w452:=0x55ff000055ff0000
def w453:=0x8080808080808080
def w454:=0xa0aaa0aaa0aaa0aa
def w455:=0xa5f0a5f0a5f0a5f0
def w456:=0xa8a8a8a8a8a8a8a8
def w457:=0xa8fca8fca8fca8fc
def w458:=0xaa00ff00aa00ff00
def w459:=0xaa88aa88aa88aa88
def w460:=0xaaa0aaa0aaa0aaa0
def w461:=0xaaaf0000aaaf0000
def w462:=0xaafafaaaaafafaaa
def w463:=0xaafeaaaaaafeaaaa
def w464:=0xaafeaafeaafeaafe
def w465:=0xaaffaaaaffffaaaa
def w466:=0xaf000000af000000
def w467:=0xaf00aa00af00aa00
def w468:=0xaf00ff00af00ff00
def w469:=0xafaa0000afaa0000
def w470:=0xafaaaaaaffaaffaa
def w471:=0xafaaaaaaffffaaaa
def w472:=0xafaf0000ffff0000
def w473:=0xaff0aff0aff0aff0
def w474:=0xafff0000afff0000
def w475:=0xbabababa00000000
def w476:=0xbbaaaaaabbaaaaaa
def w477:=0xbbaabbaa00000000
def w478:=0xc000c000c000c000
def w479:=0xc8c8c8c8c8c8c8c8
def w480:=0xcc80cc80cc80cc80
def w481:=0xccfccc00ccfccc00
def w482:=0xccfcccccccfccccc
def w483:=0xccffccccccffcccc
def w484:=0xcececececececece
def w485:=0xcfc0cfc0fff0fff0
def w486:=0xcfcccccccfcccccc
def w487:=0xcfcf0000ffff0000
def w488:=0xd050d050d050d050
def w489:=0xdcdcdcdcdcdcdcdc
def w490:=0xdd550000dd550000
def w491:=0xddccffccddccffcc
def w492:=0xe0e4e4e4e0e4e4e4
def w493:=0xe0e4eeee0044eeee
def w494:=0xe0eea0aae0eea0aa
def w495:=0xe0ff0000e0ff0000
def w496:=0xe0ffa0aae0ffa0aa
def w497:=0xe4f0e4f0e4f0e4f0
def w498:=0xeccceccceccceccc
def w499:=0xecfcecfcecfcecfc
def w500:=0xee00aa00ee00aa00
def w501:=0xee00aaaaee00aaaa
def w502:=0xeefeeeaaeefeeeaa
def w503:=0xefaaefaaefaaefaa
def w504:=0xefefaaaaefefaaaa
def w505:=0xf00000f0f00000f0
def w506:=0xf00f0000f00f0000
def w507:=0xf00ff0f0f00ff0f0
def w508:=0xf0c0f0f0f0c0f0f0
def w509:=0xf0c0ffccf0c0ffcc
def w510:=0xf0f0fcfcf0f0fcfc
def w511:=0xf0f0fff00000ff00
def w512:=0xf0f3f0f0f0f3f0f0
def w513:=0xf0f5f5f500000000
def w514:=0xf0fef0f000ee0000
def w515:=0xf0ffc0ccf0ffc0cc
def w516:=0xf0fff00000ff0000
def w517:=0xf0fff000f0fff000
def w518:=0xf0fff0f000000000
def w519:=0xf0ffffff00ff0000
def w520:=0xf1a0ffaaf1a0ffaa
def w521:=0xf4f4f4f4f4f4f4f4
def w522:=0xf5f0f5f000000000
def w523:=0xf5f0f5f055005500
def w524:=0xf5f0fff0f5f0fff0
def w525:=0xfa00fa00fa00fa00
def w526:=0xfa00ff000000ff00
def w527:=0xfa00ff00aa00ff00
def w528:=0xfaaaffaaaaaaffaa
def w529:=0xfaff000000ff0000
def w530:=0xfaff0000aaff0000
def w531:=0xfafffafa00ff0000
def w532:=0xfafffaff00000000
def w533:=0xfc000000fc000000
def w534:=0xfc00fcfccc00cccc
def w535:=0xfc00fcfcfc00fcfc
def w536:=0xfca8fca8fca8fca8
def w537:=0xfcfc0000cccc0000
def w538:=0xfcfff0f0ccff0000
def w539:=0xfcfffcfcccffcccc
def w540:=0xfeaafeaafeaafeaa
def w541:=0xfef0faf0fef0faf0
def w542:=0xfefaf0f0fefaf0f0
def w543:=0xfefefafaaeaeaaaa
def w544:=0xfefefef0ee0eee00
def w545:=0xff00000000000000
def w546:=0xff000f00ff00ff00
def w547:=0xff00f000ff000000
def w548:=0xff00f000ff00f000
def w549:=0xff00ffccff00ffcc
def w550:=0xff00fff0ff00ff00
def w551:=0xff030000ff030000
def w552:=0xff050000ff050000
def w553:=0xff05ff00ff55ff00
def w554:=0xff05ff00ffffff00
def w555:=0xff0ff0000f0f0000
def w556:=0xff0ff000ff0f0000
def w557:=0xff11aaaaff11aaaa
def w558:=0xff300000ff300000
def w559:=0xff30ff30ff00ff00
def w560:=0xff30ff30ff30ff30
def w561:=0xff330000ff330000
def w562:=0xff50ff00ff50ff00
def w563:=0xff50ff50ff00ff00
def w564:=0xffafffaa0f0f0000
def w565:=0xffccffff00000000
def w566:=0xffcfff00ffcfff00
def w567:=0xfff00000ff000000
def w568:=0xfff00f00fff0fff0
def w569:=0xfff0faf0fff0faf0
def w570:=0xfff0ff00ff00ff00
def w571:=0xfff0ffff00000000
def w572:=0xfff0ffffff00ff00
def w573:=0xfffaaaaaffaaaaaa
def w574:=0xfffaf0f0ffaa0000
def w575:=0xfffafafaffaaaaaa
def w576:=0xfffaff00fffaff00
def w577:=0xfffafffaff00ff00
def w578:=0xffff0ff0ffff0ff0
def w579:=0xfffff000fffff000
def w580:=0xfffff0f000000000
def w581:=0xfffff0ffffff0000
def w582:=0xfffffff0ffff0000
def w583:=0xffffffffee00ee00

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w2,w286],[w298,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w47,w2,w3],[w25,w2,w3],[w2,w145,w3],[w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [531]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w138,w101],[w143,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w138,w2,w4],[w101,w2,w3],[w143,w2,w3],[w35,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [0x1100]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [786]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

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
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1736164148113840152
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14]]
def s3_d_2:=[[w138,w48,w4],[w213,w47,w2],[w422,w4,w3],[w432,w2,w3],[w164,w2,w3],[w180,w4,w3],[w143,w6,w3],[w456,w4,w3],[w2,w286,w4],[w2,w479,w3],[w2,w4,w293],[w2,w4,w319],[w2,w4,w521],[w2,w105,w3],[w4,w298,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 15 = s3_d_2.length := rfl
def s3_d_3:=[[w138,w2,w4,w3],[w213,w2,w4,w3],[w101,w2,w4,w3],[w47,w2,w4,w3],[w25,w2,w4,w3],[w48,w2,w4,w3],[w143,w2,w4,w3],[w35,w2,w4,w3],[w2,w145,w4,w3],[w2,w4,w6,w3],[w2,w4,w3,w80],[w2,w4,w3,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (decHints s3_P 18 [0x3b52b2081b1a0b10,0x674923]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0x410b860a75392]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 1776697163244902568
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false),(12297829382473034410,3,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(2,[(1,0,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(0,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(1,[(2,0,1)]),(2,[(3,1,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(2,0,1),(3,3,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,128,2048,4096]
def s4_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4,5,19,20,6,18,21,7,8,9,22,23],[24,29,10,25,26,27,28,31,11,12,30,35,13,14,15,16],[17,32,33,34,36,37,38]]
def s4_d_2:=[[w176,w105,w20],[w105,w20,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [8]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3:=[[w176,w142,w4,w3],[w176,w35,w4,w20],[w269,w2,w4,w20],[w101,w47,w2,w20],[w47,w2,w20,w328],[w431,w2,w20,w3],[w164,w35,w2,w20],[w281,w2,w4,w20],[w35,w2,w105,w20],[w35,w4,w20,w95],[w2,w4,w40,w20],[w2,w4,w105,w20],[w2,w498,w20,w3],[w2,w105,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 12 [0x968408486449]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 14 = s4_d_3.length := rfl
def s4_d_4:=[[w176,w2,w4,w20,w3],[w269,w2,w4,w3,w0],[w101,w47,w2,w3,w0],[w101,w2,w4,w20,w3],[w424,w2,w4,w20,w3],[w47,w35,w2,w4,w0],[w47,w2,w4,w20],[w164,w35,w2,w3,w0],[w142,w2,w4,w20,w3],[w281,w2,w4,w3,w0],[w282,w2,w4,w20,w3],[w35,w2,w4,w20],[w35,w2,w105,w3,w0],[w2,w4,w293,w3,w0],[w2,w4,w489,w3,w0],[w2,w4,w40,w3,w0],[w2,w4,w105,w3,w0],[w2,w4,w6,w20,w3],[w2,w4,w20,w3,w95],[w2,w4,w20,w3,w328],[w2,w105,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 73 [0x23c1ca07a0746901,0xb453ba511008b70b,0xb9b00eb5fb8b91b5,0x9b26ab88115b7cb6,0xb0bb46b00bbb405c,0x4c40b4103b014b5a,0x44cb]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5:=[[w101,w2,w4,w3,w0],[w47,w2,w4,w3,w0],[w48,w2,w4,w3,w0],[w35,w2,w4,w3,w0],[w2,w4,w6,w3,w0],[w2,w4,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 125 [0x22b112bcb0062322,0xab3362ba2b270e23,0x204b727b117b0200,0x3236c21e05b7b1e0,0xfb24e0332ceb1130,0xb111b03228b6bc8c,0xb1b04b030e00b0b1,0x7c2431e2322006,0xb5a0c5db0c311db3,0x5ac51e06b09b99cb,0x105b2e03b]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 6 = s4_d_5.length := rfl
def s4_d_6:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 21 [0x60021e1700a293b2,0x1104b2e1]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 646276407923050744
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,2048]
def s5_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 623758066183571624
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,128,2048]
def s6_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 4095 4 12 4096 68736258049 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 252205427482166144
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,256,512]
def s7_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0xcfe0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 252426429319400576
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,10,11,14,15,23,24,25],[0,1,2,3,4,5,6,8,9,12,13,16,17,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,1024,2048,16384,32768,8388608,16777216,33554432]
def s8_QM : List Nat := [1,2,4,8,16,32,64,256,512,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_7:=[[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1efe0]) s8_cfg (LevelN_nil true s8_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 12306273760625339080
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 1781200831592798392
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,128,2048,4096]
def s11_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0xafe0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 628261734531467448
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,2048]
def s12_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_3:=[[w14,w2,w4,w3],[w143,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [0x2103]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12451517064844979404
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 252447320040333184
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(17361641481138401520,5,[1,0,3,4],false),(12297641735351828480,5,[1,2,3],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[4,2,0,1],true),(281470681808895,4,[1,3,2,0],false),(9838263505978427528,3,[2,3,4],false),(13889313184910721216,3,[0,3,4],false),(12249977906276641280,3,[4,2,1],true),(264913582878960,3,[1,3,0],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(0,[]),(3,[]),(5,[]),(6,[]),(10,[]),(7,[]),(8,[]),(0,[(0,0,2)]),(9,[]),(0,[(0,1,2)]),(0,[(0,0,2),(3,4,1)]),(2,[(0,0,1)]),(3,[(0,0,2)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(1,[(0,2,3)]),(1,[(3,1,2)]),(1,[(3,1,3)]),(3,[(0,1,2)]),(3,[(2,0,2)]),(3,[(3,0,1)]),(0,[(0,0,2),(1,4,1)]),(1,[(0,1,3),(3,4,2)]),(1,[(3,1,2),(3,4,3)]),(3,[(3,0,1),(3,3,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[7,8,9,10,11,12,14,15,23,24,25],[0,1,2,3,4,5,6,13,16,17,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [128,256,512,1024,2048,4096,16384,32768,8388608,16777216,33554432]
def s14_QM : List Nat := [1,2,4,8,16,32,64,8192,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 27 27 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,1,2,4,6,5,7,8,9,41,27,28,31,36,37],[46,10,11,29,33,34,35,38,47,48,51,12,14,30,32,39],[40,42,43,45,49,13,44,50,52,53,54,55,59,15,16,17],[18,19,20,21,22,23,24,25,26,56,57,58,60,61,62,63],[64,65]]
def s14_d_3:=[[w47,w299,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4:=[[w270,w112,w4,w0,w1],[w270,w4,w3,w0,w1],[w420,w4,w3,w0,w1],[w421,w4,w3,w0,w1],[w140,w112,w4,w0,w1],[w140,w4,w490,w3,w0],[w140,w4,w3,w10,w0],[w140,w4,w329,w0,w1],[w423,w4,w3,w0,w1],[w47,w164,w35,w0,w1],[w47,w35,w103,w0,w1],[w47,w35,w4,w10,w0],[w112,w35,w4,w0,w1],[w112,w2,w4,w10,w0],[w112,w2,w4,w0,w1],[w221,w35,w4,w20,w1],[w221,w35,w4,w3,w10],[w35,w480,w3,w0,w1],[w35,w4,w187,w0,w1],[w35,w4,w20,w10,w0],[w35,w4,w20,w245,w1],[w35,w4,w309,w0,w1],[w35,w4,w3,w10,w245],[w4,w488,w3,w0,w1],[w4,w299,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 5 [0xbdd0bac1]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 25 = s14_d_4.length := rfl
def s14_d_5:=[[w366,w35,w4,w3,w0,w1],[w251,w4,w3,w10,w0],[w252,w35,w4,w3,w0,w1],[w368,w2,w4,w3,w10,w0],[w14,w47,w2,w4,w0,w1],[w385,w2,w4,w3,w0,w1],[w140,w103,w4,w3,w0,w1],[w140,w4,w3,w0,w1],[w47,w35,w4,w0,w1],[w47,w2,w103,w3,w0,w1],[w47,w2,w4,w3,w10,w0],[w112,w2,w103,w4,w0,w1],[w112,w2,w4,w3,w0,w1],[w112,w2,w4,w0,w1],[w51,w2,w4,w3,w10,w0],[w164,w35,w4,w3,w0,w1],[w221,w35,w4,w3,w0,w1],[w453,w35,w4,w3,w0,w1],[w282,w35,w4,w3,w0,w1],[w35,w103,w4,w3,w0,w1],[w35,w4,w20,w0,w1],[w35,w4,w3,w10,w0],[w35,w4,w3,w0,w245,w1],[w459,w4,w3,w0,w1],[w2,w478,w4,w3,w0,w1],[w2,w145,w103,w3,w0,w1],[w2,w145,w4,w20,w0,w1],[w2,w145,w4,w3,w10,w0],[w2,w103,w4,w3,w10,w0],[w2,w103,w4,w329,w0,w1],[w2,w104,w4,w3,w0,w1],[w2,w4,w187,w3,w0,w1],[w2,w4,w20,w3,w10,w0],[w2,w4,w309,w3,w0,w1],[w2,w4,w194,w0,w1],[w2,w4,w3,w10,w0,w341],[w2,w4,w3,w0,w29],[w2,w4,w3,w0,w561],[w2,w4,w3,w0,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 25) (nx := s14_x_4) (decHints s14_P 150 [0x8d51eb01e10e517b,0x9b3c1ccc1b2bab3a,0x4b3b7558c700331c,0xb0c0cb04b9dcb557,0xbd5c0c0b0c4c31b2,0xb6bac77c6c033b30,0x776cdb334b4c01bf,0x7c9c55117d5b5500,0x3db8bc1155b55cb5,0xabb3442478159c0,0xa2c3aabad5c59b12,0x2478eb5bcda8c8b3,0x5511665511665544,17]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 39 = s14_d_5.length := rfl
def s14_d_6:=[[w252,w2,w4,w3,w0,w1],[w14,w2,w4,w3,w0,w1],[w47,w2,w4,w3,w0,w1],[w51,w2,w4,w3,w0,w1],[w35,w4,w3,w0,w1],[w2,w145,w4,w3,w0,w1],[w2,w103,w4,w3,w0,w1],[w2,w4,w20,w3,w0,w1],[w2,w4,w3,w10,w0],[w2,w4,w3,w0,w57,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 39) (nx := s14_x_5) (decHints s14_P 295 [0x42210f004946b334,0x2246b8b50f640e14,0xe04fd2246b331e4,0x42b0e040f640e144,0x24202007232440e0,0xe0200bb07621200f,0x2325d4b2b02523b0,0x8276212928000e27,0x6c88bc6da41e287,0x2e01e17c0b9c8c03,0xe0db01e188b85bbb,0x3832d1e1eb11e012,0xe06116844fb021e0,0x393dfc0ec558dc20,0xb4495b993ab9b939,0x16225c4ccb0e0edf,0x7b1c0d24423bdc61,0x3c2fb00db07b37b3,0x40061160e040ec2,0xe11b5e1eb2e14d1d,0xd62c30f64b55fc2,0x80e15441d6556a44,0x81e24232322cc277,0xf6244240202020f2,0x2112260]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 10 = s14_d_6.length := rfl
def s14_d_7:=[[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 10) (nx := s14_x_6) (decHints s14_P 29 [0x8b003c7e3002b2e3,0x1b0ab1e12c0b3b9b,0x1e1bb101010]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 4485090715960753726
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32]
def s15_QM : List Nat := [1,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 7 5 3 8 4681 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1:=[[w4,w319],[w484,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2:=[[w138,w4,w3],[w101,w4,w3],[w4,w6,w3],[w4,w3,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 2 [1]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3:=[[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [786]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 283168147373949934
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,256,512]
def s16_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x5e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 274160810678158286
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,128,256,512]
def s17_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 211109453807616750
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512]
def s18_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 4489280207450874
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s19_B s15_B s15_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(1229782938247303441,4,[2,3,4],false),(12297829382473034410,4,[4,3,1,2],true),(1085102592571150095,4,[0,4,1,3],false),(14355442858917939,4,[0,2,4],false),(4919131752989213764,4,[2,3,4],false),(57421771435671756,4,[0,2,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(4,[]),(2,[]),(0,[]),(5,[]),(6,[]),(1,[(1,0,1)]),(4,[(1,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,15,16,17,18,19],[0,2,8,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,4096,8192,16384,32768,65536,131072,262144,524288]
def s19_QM : List Nat := [1,4,256,1024,2048,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,5,4,6,11,12,9,10,7,8,13]]
def s19_d_4:=[[w357,w4,w3,w0,w1],[w400,w4,w3,w0,w1],[w2,w4,w11,w1,w173],[w4,w3,w11,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5:=[[w16,w2,w4,w3,w0,w1],[w2,w4,w3,w0,w1,w173],[w2,w4,w3,w11,w1],[w4,w3,w80,w0,w1],[w4,w3,w0,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 54 [0xb81162705030503,0x4030011721266211,0x3004400493110e04,0x33a31b8]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 5 = s19_d_5.length := rfl
def s19_d_6:=[[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 5) (nx := s19_x_5) (decHints s19_P 29 [0x5e052e02b6e085e0,0x1a12217210e05002,0x1e29]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 1074687859516641002
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s20_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 215613122155512574
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512]
def s21_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12316407014408104684
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 2457099251006136
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,2,3,1],false),(723401728380766730,3,[1,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(0,[(0,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,9,11,12,13,15,19],[0,1,2,6,8,10,14,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,128,512,2048,4096,8192,32768,524288]
def s23_QM : List Nat := [1,2,4,64,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4,6,11,12,7,8,9,10,5,13,14,15]]
def s23_d_4:=[[w248,w70,w4,w3,w1],[w358,w2,w4,w3,w11],[w2,w4,w3,w549,w1],[w2,w4,w3,w19,w11],[w2,w4,w510,w0,w1],[w2,w4,w96,w11,w1],[w2,w4,w11,w1,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 7 = s23_d_4.length := rfl
def s23_d_5:=[[w248,w2,w4,w3,w0,w1],[w356,w2,w4,w3,w0,w1],[w70,w2,w4,w3,w1],[w213,w2,w4,w3,w0,w1],[w101,w2,w4,w3,w0,w1],[w143,w2,w4,w3,w0,w1],[w2,w4,w3,w96,w0,w1],[w2,w4,w3,w0,w1,w134],[w2,w4,w3,w0,w1,w173],[w2,w4,w3,w11,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 7) (nx := s23_x_4) (decHints s23_P 25 [0x761b52330e0910b5,0x8a1700163313]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 10 = s23_d_5.length := rfl
def s23_d_6:=[[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 10) (nx := s23_x_5) (decHints s23_P 37 [0x24091e0132120b26,0x482b41e01a7125,0x1e0413b10e04b]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 786453085251308266
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,2048]
def s24_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 167761645959119444
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,4,6,9],[0,1,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,16,64,512]
def s25_QM : List Nat := [1,2,8,32,128,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 4095 4 12 4096 68736258049 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5:=[[w2,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xbfe0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 167947016747657964
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (71777214294589695,5,[1,2,0,4],false) := mkSlice (w := 0) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3689292520605548544,5,[0,3,2],false) := mkSlice (w := 16) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (1085086035472220160,5,[0,3,1],false) := mkSlice (w := 16) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (12297829382473034410,4,[3,2,1,4],false) := mkSlice (w := 1) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (868082074056920076,3,[4,3,0],true) := mkSlice (w := 2) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_13 : SliceProp true s26_R s26_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_14 : SliceProp true s26_R s26_T (723401728380766730,3,[3,1,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(1085102592571150095,6,[0,3,1,4],false),(18446462603027742720,6,[0,1,2,3],false),(17361641481138401520,5,[1,0,3,4],false),(71777214294589695,5,[1,2,0,4],false),(3689292520605548544,5,[0,3,2],false),(1085086035472220160,5,[0,3,1],false),(12297829382473034410,4,[3,2,1,4],false),(281470681808895,4,[0,1,2,3],false),(3472328296227680304,4,[0,3,4],false),(14355442858917939,4,[2,0,4],false),(67555025218437360,4,[1,0,4],false),(868082074056920076,3,[4,3,0],true),(2459565876494606882,3,[3,2,4],false),(723401728380766730,3,[3,1,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_14
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(1,[]),(7,[]),(10,[]),(6,[]),(8,[]),(11,[]),(0,[]),(5,[]),(9,[]),(14,[]),(2,[(2,0,3)]),(12,[]),(0,[(2,0,1)]),(13,[]),(0,[(1,0,1)]),(2,[(1,0,3)]),(2,[(0,0,3)]),(1,[(2,0,1)]),(5,[(1,0,1)]),(2,[(3,0,3)]),(5,[(2,0,1)]),(1,[(0,0,1)]),(5,[(0,0,1)]),(6,[(0,0,1)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(5,[(3,0,1)]),(9,[(1,0,1)]),(2,[(1,0,3),(0,0,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,9,11,13,15,18,20,22,25],[0,1,4,8,10,12,14,16,17,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768,262144,1048576,4194304,33554432]
def s26_QM : List Nat := [1,2,16,256,1024,4096,16384,65536,131072,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 32 32 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,5,1,4,6,8,7,3,10,11,12,13,9,14,15],[17,18,16,19,40,34,41,20,21,23,32,33,36,37,38,22],[35,39,43,53,42,44,45,46,24,25,26,27,28,47,48,51],[57,58,62,74,29,30,31,49,50,52,54,55,56,59,60,61],[63,64,65,66,67,68,69,70,71,72,73,75,76]]
def s26_d_5:=[[w70,w280,w2,w4,w3,w1],[w70,w182,w4,w3,w0,w1],[w70,w2,w4,w3,w201,w1],[w70,w2,w291,w3,w0,w1],[w70,w36,w4,w3,w0,w1],[w280,w2,w4,w3,w1],[w166,w2,w4,w3,w201,w1],[w182,w4,w3,w0,w9,w1],[w74,w2,w4,w3,w0,w244],[w74,w2,w4,w148,w0,w1],[w74,w2,w4,w524,w0,w1],[w74,w2,w230,w3,w0,w1],[w74,w2,w491,w3,w0,w1],[w74,w36,w4,w3,w0],[w2,w291,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 11 [0x3b3b0b7b0e472200]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 15 = s26_d_5.length := rfl
def s26_d_6:=[[w87,w2,w4,w3,w0,w1],[w250,w70,w2,w4,w3,w0,w1],[w250,w2,w4,w3,w0,w1],[w70,w12,w2,w4,w3,w0,w1],[w70,w17,w2,w4,w3,w1],[w70,w33,w2,w4,w3,w0,w1],[w70,w74,w2,w4,w3,w0,w1],[w70,w2,w4,w3,w0,w338,w1],[w70,w2,w4,w3,w0,w9,w1],[w70,w2,w4,w3,w9,w1],[w251,w2,w4,w3,w0,w1],[w12,w182,w2,w4,w3,w0,w1],[w12,w74,w2,w4,w3,w0],[w12,w2,w36,w4,w3,w0,w1],[w12,w2,w4,w3,w0,w9,w1],[w26,w2,w4,w3,w9,w1],[w17,w74,w2,w4,w3,w0,w1],[w444,w74,w2,w4,w3,w0,w1],[w165,w2,w4,w3,w0,w1],[w33,w166,w2,w4,w3,w0,w1],[w33,w458,w2,w4,w3,w0,w1],[w33,w74,w2,w4,w3,w0],[w33,w2,w4,w3,w0,w244,w1],[w452,w2,w4,w3,w0,w1],[w454,w2,w4,w3,w0,w1],[w166,w74,w2,w4,w3,w0,w1],[w166,w2,w4,w3,w9,w1],[w182,w2,w4,w3,w0,w1],[w460,w2,w4,w3,w0,w1],[w74,w2,w4,w3,w0,w201,w1],[w74,w2,w4,w3,w0,w9,w1],[w2,w81,w4,w3,w0],[w2,w81,w4,w3,w0,w1],[w2,w36,w4,w3,w0,w1],[w2,w68,w4,w3,w0,w1],[w2,w4,w3,w149,w0],[w2,w4,w3,w0,w338,w1],[w2,w4,w3,w0,w244,w1],[w2,w4,w3,w0,w31,w9,w1],[w2,w4,w3,w0,w31,w1],[w2,w4,w3,w0,w27,w1],[w2,w4,w3,w0,w201,w1],[w2,w4,w3,w9,w11,w1],[w2,w4,w148,w0,w1],[w2,w230,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 15) (nx := s26_x_5) (decHints s26_P 711 [0x741b48118243b0e4,0xbcb625c0c30b7b44,0x277cc3b728b771ba,0xeb776b78870e1782,0xc0fb0c1c734337eb,0x8b223e0406622002,0x3e01b730ab730307,0x2000b7b2e0667b7b,0x62273371e081181e,0x730774002277006,0xe3557974bc470407,0x306578b475907701,0x60020b03734376c4,0xbb97c6b8822000b0,0x707359c9ac6b4735,0x80140e01124a4117,0x1d640e144a733408,0x4933033401b1ba14,0x379b044593349b54,0x8b73e081181e28b3,0xe00b01e11e21e022,0xe021000b01173372,0x602408b03c737030,0xb27722bd4002c400,0x3300330811823b3,0x2aa211ecec770c6c,0x7337060e8dc01001,0xca1fcfc0e60b11aa,0x4c47434c4370771d,0x71e21e0464642424,0x43435e03e21e0676,0x23e081181e244c47,0x741c0e41e076673e,0x114188443b4244bc,0xb7b034300403308,0x1e01e14242001100,0x51e1514a4a214337,0x67aa752e14646454,0x1b7303067675e11e,0x1b01818723b2ebeb,0xb9b3030440e71b40,0x418183b23b2ebeb1,0x4403034437000e74,0x181876b723b2dbdb,0x420e476b706b00b7,0x18182440e2471e06,0xb0303ab3c43371e0,0x8180d0d3b23b21ed,0xe60b0060b4002e71,0x60b00680b8ad60b1,0x1e01e1424286880b,0x1e21e022e141d4bb,0x64642421e01e11e0,0x1e03e249d47c1e04,0x1e01e61e01e2]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 45 = s26_d_6.length := rfl
def s26_d_7:=[[w70,w2,w4,w3,w0,w1],[w12,w2,w4,w3,w0,w1],[w138,w2,w4,w3,w0,w1],[w26,w2,w4,w3,w0,w1],[w17,w2,w4,w3,w0,w1],[w33,w2,w4,w3,w0,w1],[w166,w2,w4,w3,w0,w1],[w74,w2,w4,w3,w0,w1],[w2,w4,w3,w80,w0,w1],[w2,w4,w3,w10,w0,w1],[w2,w4,w3,w0,w9,w1],[w2,w4,w3,w0,w11,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 45) (nx := s26_x_6) (decHints s26_P 687 [0x168cb221e4b220e0,0xbab0c5bbb9b8cb16,0x24b4b2a0f6c31b31,0x1c0bb9b00cb66cb,0xb4b24b622c1b1b3c,0xb06604b21b202204,0xbcab75c01b061b6c,0x7992220f7cfb770f,0xe00e385151585229,0xc305ccc01e529920,0xe302205529521e3a,0x130033001e305501,0x6101e120e1a0e181,0x11ea513130e100e1,0xe682e11e51e6182e,0xe51e181181e11e51,0xe010f0e080f0e01,0x50e033e010020e02,0x1e50e02d001e11e2,0x1012e01e21e082e1,0xe011f21e05b3e01e,0x881e001f11e02b21,0x4250f60f1e0334e0,0xc43d01c2e0464642,0x1e20e02003e244,0x9240e31e01e60e06,0xd048514158429949,0x4938c30edfb4b0ff,0x38c342c44d454549,0xe51e31e90e59552e,0x20e020e04b005e31,0xf0e033e080e010e0,0x5d2e06d01e61e200,0x1e21e03e24d8b8b,0x799270e31e01e61e,0x40f0785151585299,0x1e938c30cdab7f0f,0x8c3e33d3c7d5d1e5,0x1e592e31e90e5955,0x3e1814a4aac6e353,0x2182e14545464618,0xe109e11e51e6a2e1,0x33113190f5110160,0xf0e01e51e21e511,0xe03e21e33e09c0e,0x8010e01e33e0202,0x21e030032e01e33e,0xb9b06d04640b47b4,0xb25b6246b47d2e0b,0x5b4225b025b205b0,0x8d605b25b25b7b24,0x60b16841480b2d06,0xfcc06b0bb4b9b60b,0xaa2fb436b34d0fc0,0xf16068d601e1812,0x22082e11e5dd2e13,0x110105252a2e1210,0x515050182e1812e0,0x113131]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 12 = s26_d_7.length := rfl
def s26_d_8:=[[w2,w4,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 12) (nx := s26_x_7) (decHints s26_P 35 [0xfb9c3c8ab9b81e2b,0x2b80e2b82c336c1c,0x53385c87c82b333e,0xc33bb]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def stop_T : Nat := 1157141473184902826
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,17,21),(3,2,10),(4,2,18),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,9,[3,0,1,2,4],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,3,2,1,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[5,3,2,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,5,3,2,4],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,5,0,1,4],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914689804861440,7,[3,2,1,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,6,[5,2,3,1],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689292520605548544,6,[5,2,3,0],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348813882916864,6,[3,2,0,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446462598732840960,6,[2,1,0,3],false) := mkSlice (w := 48) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3435973836,5,[0,3,2,4],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,3,2,4],false) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3472328296227680304,5,[3,5,0,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148820866244280320,5,[2,3,1],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292519746568192,5,[2,3,0],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2459565876494606882,4,[4,2,5,3],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,2,5,3],true) := mkSlice (w := 3) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6124988953138320640,4,[2,5,1,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (57421771435671756,4,[0,4,5,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,5,0,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17294086455919964160,4,[5,1,0,4],false) := mkSlice (w := 12) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (56294136361779,4,[3,0,2,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (264913582878960,4,[3,0,1,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (16711935,4,[0,1,4,2],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18374966855136706560,4,[2,1,0,4],false) := mkSlice (w := 40) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (281470681743360,4,[3,0,1,2],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1145324612,4,[3,2,4],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4919131751843889152,4,[3,2,4],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2459565875921944576,3,[4,2,3],true) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (5764695485306654720,3,[5,1,4],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3458817291183992832,3,[5,0,4],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (52982716575792,3,[3,0,5],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (6124988951712235520,3,[2,1,4],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3674993371027341312,3,[2,0,4],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (56294136348672,3,[3,0,2],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,9,[3,0,1,2,4],false),(6148914691236517205,8,[5,3,2,1,4],false),(3689348814741910323,8,[5,3,2,0,4],false),(14757395258967641292,7,[0,5,3,2,4],false),(17361641481138401520,7,[3,5,0,1,4],false),(6148914689804861440,7,[3,2,1,4],false),(6148820867675914240,6,[5,2,3,1],false),(3689292520605548544,6,[5,2,3,0],false),(3689348813882916864,6,[3,2,0,4],false),(18446462598732840960,6,[2,1,0,3],false),(252645135,5,[0,1,3,4],false),(3435973836,5,[0,3,2,4],false),(14757395255531667456,5,[0,3,2,4],false),(1085102592318504960,5,[0,1,3,4],false),(3472328296227680304,5,[3,5,0,4],false),(6148820866244280320,5,[2,3,1],false),(3689292519746568192,5,[2,3,0],false),(2459565876494606882,4,[4,2,5,3],true),(9838263505978427528,4,[4,2,5,3],true),(6124988953138320640,4,[2,5,1,4],false),(57421771435671756,4,[0,4,5,2],false),(3674993371882992384,4,[2,5,0,4],false),(17294086455919964160,4,[5,1,0,4],false),(56294136361779,4,[3,0,2,5],false),(264913582878960,4,[3,0,1,5],false),(16711935,4,[0,1,4,2],false),(18374966855136706560,4,[2,1,0,4],false),(281470681743360,4,[3,0,1,2],false),(1145324612,4,[3,2,4],false),(84215045,4,[1,3,4],false),(202116108,4,[0,3,4],false),(4919131751843889152,4,[3,2,4],false),(361700864106168320,4,[1,3,4],false),(868082073854803968,4,[0,3,4],false),(2459565875921944576,3,[4,2,3],true),(5764695485306654720,3,[5,1,4],false),(3458817291183992832,3,[5,0,4],false),(52982716575792,3,[3,0,5],false),(6124988951712235520,3,[2,1,4],false),(13369548,3,[0,4,2],false),(3674993371027341312,3,[2,0,4],false),(56294136348672,3,[3,0,2],false)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(6,[]),(29,[]),(4,[]),(14,[]),(15,[]),(22,[]),(3,[]),(11,[]),(17,[]),(20,[]),(5,[]),(7,[]),(19,[]),(24,[]),(30,[]),(2,[]),(35,[]),(28,[]),(25,[]),(0,[]),(18,[]),(8,[]),(16,[]),(12,[]),(39,[]),(13,[]),(21,[]),(23,[]),(26,[]),(37,[]),(36,[]),(34,[]),(15,[(1,0,1)]),(4,[(1,2,3)]),(3,[(1,0,2)]),(6,[(0,2,3)]),(30,[(1,0,1)]),(9,[(3,0,3)]),(30,[(1,0,2)]),(6,[(3,1,2)]),(3,[(3,2,4)]),(15,[(3,0,1)]),(6,[(2,1,2)]),(32,[]),(9,[(2,0,3)]),(1,[(1,1,2)]),(4,[(1,2,4)]),(4,[(2,0,4)]),(5,[(2,0,1)]),(27,[]),(6,[(2,2,3)]),(4,[(1,2,3),(0,5,4)]),(5,[(1,0,1)]),(31,[]),(15,[(0,1,2)]),(3,[(1,0,4)]),(4,[(1,2,4),(1,2,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(3,[(1,2,4)]),(2,[(0,0,2)]),(2,[(1,1,3)]),(3,[(1,2,3)]),(6,[(0,1,2)]),(15,[(2,0,1)]),(38,[]),(6,[(3,2,3)]),(15,[(1,0,2)]),(1,[(0,1,3)]),(4,[(2,0,1)]),(33,[]),(6,[(1,2,3)]),(6,[(0,1,3)]),(7,[(2,1,2)]),(16,[(1,0,1)]),(0,[(3,0,4)]),(4,[(1,1,4)]),(14,[(2,2,3)]),(15,[(0,0,2)]),(1,[(3,1,3)]),(2,[(3,1,2)]),(7,[(3,1,2)]),(15,[(2,1,2)]),(1,[(0,3,4)]),(2,[(0,1,3)]),(5,[(0,0,2)]),(9,[(0,0,3)]),(30,[(1,1,2)]),(28,[(1,0,1)]),(28,[(2,0,2)]),(5,[(0,2,0),(1,4,1)]),(0,[(0,0,4)]),(2,[(2,1,3)]),(14,[(0,0,1)]),(6,[(0,3,2),(3,4,1)]),(4,[(0,0,1)]),(2,[(0,1,2)]),(15,[(3,1,2)]),(0,[(3,0,4),(1,5,3)]),(1,[(0,3,4),(0,1,3)]),(5,[(0,2,3),(0,0,2)]),(0,[(0,3,4)]),(0,[(3,0,3)]),(0,[(3,3,4)]),(6,[(3,1,3)]),(16,[(2,0,1)]),(2,[(0,3,4)]),(2,[(3,1,3)]),(5,[(0,2,3)]),(25,[(2,0,2)]),(0,[(3,0,3),(0,0,4)]),(3,[(1,0,2),(3,4,5)]),(5,[(0,2,3),(3,4,0)]),(6,[(0,3,2),(1,4,1)]),(4,[(1,1,2)]),(4,[(2,0,3)]),(15,[(0,0,1)]),(15,[(3,0,2)]),(2,[(0,3,4),(0,1,3)]),(2,[(1,3,1),(0,5,0)]),(2,[(3,1,2),(0,0,2)]),(3,[(1,0,4),(1,2,3)]),(15,[(1,1,2)]),(29,[(0,0,2)]),(1,[(0,3,1),(3,5,2)]),(2,[(0,3,4),(1,5,1)]),(40,[]),(0,[(0,0,3)]),(1,[(3,2,3)]),(7,[(0,1,2)]),(7,[(1,2,3)]),(28,[(3,1,2)]),(0,[(1,3,0),(0,5,4)]),(0,[(3,0,4),(0,0,4)]),(1,[(0,3,4),(1,5,1)]),(2,[(0,3,1),(3,5,2)]),(6,[(3,1,2),(3,4,3)]),(41,[]),(4,[(2,1,2)]),(4,[(2,1,4)]),(5,[(3,0,2)]),(10,[(0,2,3)]),(0,[(3,3,0),(3,5,4)]),(2,[(0,0,2),(0,3,4)]),(2,[(0,3,4),(3,5,0)]),(5,[(0,2,3),(2,4,0)]),(6,[(1,1,2),(0,1,2)]),(6,[(2,1,2),(1,4,3)]),(1,[(0,3,1),(0,3,4),(1,6,1)]),(5,[(0,2,0),(1,4,1),(0,2,3)]),(2,[(2,2,3)]),(7,[(0,2,3)]),(10,[(3,2,3)]),(29,[(3,1,2)]),(30,[(3,0,2)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(3,5,0)]),(1,[(0,3,4),(1,5,2)]),(1,[(0,3,4),(2,5,2)]),(1,[(1,1,2),(0,3,4)]),(2,[(0,0,2),(0,1,3)]),(2,[(0,2,0),(3,5,1)]),(2,[(0,3,1),(3,5,0)]),(2,[(2,2,1),(1,5,3)]),(2,[(3,1,3),(0,3,4)]),(3,[(1,0,4),(3,2,5)]),(4,[(1,1,2),(1,2,3)]),(4,[(2,0,4),(2,0,3)]),(5,[(0,2,3),(1,4,0)]),(5,[(0,2,3),(1,4,1)]),(6,[(3,2,3),(2,2,3)]),(1,[(0,3,1),(3,5,2),(0,3,4)]),(3,[(2,2,4)]),(5,[(0,0,1)]),(7,[(2,2,3)]),(16,[(1,0,2)]),(16,[(3,0,1)]),(28,[(0,1,2)]),(29,[(1,1,2)]),(33,[(1,0,1)]),(0,[(0,3,4),(1,5,0)]),(0,[(2,3,0),(3,5,4)]),(0,[(3,0,4),(3,5,3)]),(2,[(0,3,1),(1,5,2)]),(5,[(0,2,3),(0,4,0)]),(6,[(2,1,2),(2,3,4)]),(15,[(2,0,1),(2,2,3)]),(1,[(0,3,4),(1,2,1),(0,3,6)]),(2,[(0,3,1),(0,2,0),(1,5,6)]),(2,[(0,3,1),(3,5,0),(0,3,4)]),(2,[(0,3,1),(3,5,2),(0,3,4)]),(5,[(0,2,0),(0,2,3),(1,5,0)]),(5,[(0,2,0),(0,2,3),(3,5,0)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,2,3)]),(7,[(0,1,3)]),(16,[(0,0,1)]),(16,[(1,1,2)]),(25,[(1,0,2)]),(28,[(3,0,1)]),(30,[(0,1,2)]),(30,[(3,0,1)]),(0,[(0,3,0),(3,5,4)]),(0,[(1,0,3),(0,0,3)]),(0,[(3,0,4),(2,0,3)]),(1,[(1,2,1),(0,3,5)]),(1,[(2,1,2),(0,3,4)]),(1,[(3,2,1),(3,5,3)]),(1,[(3,2,1),(3,5,4)]),(2,[(0,2,0),(0,5,1)]),(2,[(1,3,1),(0,5,4)]),(2,[(3,3,1),(3,5,4)]),(6,[(0,3,1),(1,4,2)]),(6,[(0,3,1),(3,4,2)]),(6,[(3,1,2),(1,4,3)]),(15,[(0,2,1),(1,3,0)]),(15,[(3,0,1),(1,3,2)]),(16,[(1,0,1),(0,0,1)]),(1,[(0,3,4),(0,5,1),(1,6,2)]),(1,[(0,3,4),(2,5,1),(3,5,1)]),(2,[(2,2,1),(0,2,0),(3,6,1)]),(0,[(1,2,3)]),(7,[(3,2,3)]),(16,[(0,0,2)]),(16,[(0,1,2)]),(30,[(2,0,2)]),(30,[(2,1,2)]),(0,[(0,0,4),(0,0,3)]),(0,[(0,0,4),(1,3,5)]),(0,[(0,3,4),(3,5,0)]),(0,[(2,0,3),(3,3,4)]),(0,[(2,3,0),(1,5,2)]),(0,[(3,0,3),(2,0,3)]),(0,[(3,0,4),(0,0,3)]),(0,[(3,0,4),(2,5,3)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,3,4),(0,2,3)]),(2,[(0,3,4),(3,5,1)]),(2,[(3,3,1),(3,5,2)]),(2,[(3,3,2),(3,5,1)]),(2,[(3,3,2),(3,5,4)]),(4,[(1,2,3),(2,5,4)]),(4,[(2,1,4),(1,5,2)]),(4,[(2,1,4),(1,5,3)]),(4,[(3,1,0),(1,5,2)]),(6,[(1,3,2),(0,1,4)]),(6,[(1,3,2),(3,1,4)]),(7,[(0,3,2),(1,4,1)]),(7,[(0,3,2),(3,4,1)]),(7,[(1,3,1),(2,4,2)]),(7,[(3,1,2),(3,4,3)]),(0,[(0,0,4),(3,5,4),(1,6,3)]),(0,[(2,3,0),(1,5,2),(0,0,4)]),(2,[(0,0,2),(0,3,4),(0,2,3)]),(5,[(0,2,0),(0,2,3),(1,5,1)]),(5,[(0,2,3),(0,4,0),(1,5,1)]),(5,[(0,2,3),(1,4,1),(3,4,0)]),(5,[(0,2,3),(3,4,0),(2,4,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,14,15,18,33,35,41,42,44,45,46,47,49,50,60],[6,12,21,22,28,34,36,37,39,40,48,52,56,57,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,16384,32768,262144,8589934592,34359738368,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,1152921504606846976]
def stop_QM : List Nat := [64,4096,2097152,4194304,268435456,17179869184,68719476736,137438953472,549755813888,1099511627776,281474976710656,4503599627370496,72057594037927936,144115188075855872,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 260 260 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1,5,6,4,10,3,14,9,15,8,7,17,18,13],[12,19,25,33,11,23,30,38,27,31,29,28,39,43,34,26],[32,36,35,49,42,37,40,24,21,52,45,64,51,55,41,22],[57,53,75,16,48,65,88,68,67,46,56,61,47,62,60,70],[72,91,63,73,76,69,74,90,79,78,82,83,87,71,89,113],[261,263,285,298,319,84,95,260,264,273,276,280,299,314,58,81],[86,92,93,262,268,277,282,308,311,322,94,98,100,146,265,266],[269,278,281,283,289,290,293,294,300,306,307,309,310,312,315,324],[328,365,407,426,481,59,66,80,96,99,101,111,112,272,274,284],[295,313,317,327,329,344,345,348,362,377,404,422,431,437,476,477],[537,44,85,102,103,104,114,150,267,270,271,275,287,288,291,296],[297,303,316,320,323,330,335,337,341,355,356,357,358,359,364,368],[376,378,396,401,433,446,453,454,459,465,466,475,522,524,97,109],[126,279,286,292,301,302,318,325,331,333,336,340,342,343,347,354],[360,363,367,370,373,379,380,385,389,394,397,403,408,409,413,414],[420,424,427,438,439,449,450,455,458,473,474,489,492,493,506,508],[509,513,523,532,533,544,554,745,20,108,115]]
def stop_d_3:=[[w21,w75,w8,w0],[w41,w6,w129,w0],[w2,w8,w73,w130],[w2,w8,w73,w18],[w86,w73,w18,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 5 = stop_d_3.length := rfl
def stop_d_4:=[[w55,w21,w294,w3,w0],[w108,w2,w8,w7,w0],[w108,w6,w7,w0,w15],[w159,w41,w6,w3,w5],[w256,w8,w6,w3,w0],[w256,w6,w3,w0,w1],[w259,w21,w8,w3,w0],[w60,w21,w8,w6,w0],[w60,w41,w6,w7,w0],[w60,w2,w8,w73,w0],[w22,w86,w7,w18,w1],[w21,w16,w8,w6,w0],[w21,w121,w6,w0,w1],[w21,w75,w6,w0,w1],[w21,w493,w3,w0,w1],[w21,w85,w0,w1],[w21,w42,w8,w3,w0],[w21,w6,w0,w29,w1],[w21,w6,w0,w19,w1],[w398,w8,w6,w3,w0],[w16,w41,w6,w7,w0],[w16,w2,w8,w73,w0],[w110,w6,w7,w0,w19],[w413,w2,w76,w0,w1],[w46,w86,w0,w1,w5],[w41,w13,w3,w24,w5],[w41,w6,w3,w54,w0],[w266,w8,w3,w0,w5],[w266,w8,w3,w24,w5],[w268,w86,w3,w0,w1],[w39,w42,w8,w3,w24],[w2,w4,w73,w18,w1],[w2,w75,w8,w54,w0],[w2,w13,w8,w7,w130],[w2,w13,w8,w7,w18],[w2,w13,w8,w129,w0],[w2,w76,w8,w7,w0],[w2,w76,w544,w0,w1],[w2,w99,w6,w7,w24],[w2,w63,w8,w7,w24],[w2,w63,w8,w54,w0],[w2,w8,w6,w330,w0],[w2,w8,w3,w73,w24],[w2,w8,w49,w24,w583],[w2,w6,w330,w0,w1],[w2,w6,w73,w18,w1],[w91,w6,w7,w0,w19],[w75,w8,w23,w7,w0],[w75,w8,w7,w0,w9],[w13,w86,w7,w18,w1],[w76,w86,w7,w0,w1],[w76,w7,w44,w0,w1],[w302,w86,w7,w0,w18],[w99,w23,w6,w7,w0],[w99,w6,w7,w0,w15],[w63,w8,w23,w7,w0],[w8,w23,w6,w129,w0],[w8,w23,w3,w73,w0],[w8,w6,w306,w3,w0],[w8,w6,w129,w543,w0],[w8,w6,w129,w0,w9],[w6,w306,w3,w0,w1],[w6,w7,w0,w203,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 33 [0x2fcd51fc1fe0fe0f,0xf2b61fc1fc1ff2f8,0xdfcdcdbb61f82fc0,0xdfd1fc1f61f7b0b0,0xf1ccde0fbb0df0b0,0xbb51fcdc70dfad0d,0xad0df]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 63 = stop_d_4.length := rfl
def stop_d_5_0:=[[w55,w21,w6,w3,w0],[w55,w21,w6,w3,w0,w9],[w55,w295,w3,w0,w9,w5],[w108,w2,w4,w7,w0,w1],[w108,w2,w8,w3,w0,w5],[w108,w2,w6,w7,w0,w1],[w108,w6,w3,w0,w15,w5],[w361,w2,w4,w28,w0,w1],[w208,w8,w6,w3,w0,w5],[w59,w41,w6,w3,w0,w5],[w88,w52,w8,w6,w3,w5],[w88,w52,w6,w3,w1,w5],[w88,w32,w8,w6,w3,w0],[w88,w32,w6,w3,w0,w1],[w88,w13,w8,w3,w0,w5],[w88,w300,w8,w3,w0,w5],[w88,w8,w6,w7,w3,w0],[w88,w8,w6,w3,w24,w5],[w71,w42,w3,w34,w1],[w369,w8,w6,w3,w0,w5],[w137,w2,w8,w3,w24,w5],[w137,w8,w23,w3,w0,w5],[w14,w21,w6,w0,w1],[w253,w89,w2,w4,w7,w0],[w174,w2,w4,w7,w0,w29],[w174,w2,w4,w7,w38,w1],[w211,w2,w4,w7,w19,w1],[w159,w2,w13,w8,w3,w5],[w159,w8,w6,w3,w9,w5],[w12,w46,w6,w9,w1,w5],[w12,w41,w6,w3,w0,w5],[w12,w39,w6,w3,w9,w1],[w67,w412,w6,w0,w1,w5],[w67,w46,w6,w0,w1,w5],[w67,w52,w8,w6,w3,w5],[w67,w32,w8,w6,w3,w0],[w67,w415,w6,w3,w0,w1],[w67,w39,w6,w3,w0,w1],[w67,w40,w6,w7,w0,w1],[w67,w8,w6,w7,w3,w0],[w67,w8,w6,w3,w24,w5],[w89,w462,w4,w3,w0,w5],[w374,w8,w6,w3,w0,w5],[w214,w2,w8,w3,w0,w5],[w259,w21,w6,w3,w0,w1],[w386,w6,w3,w0,w1],[w60,w41,w6,w3,w0,w5],[w60,w2,w13,w8,w7,w0],[w60,w2,w8,w6,w54,w0],[w60,w2,w6,w54,w0,w1],[w60,w8,w23,w6,w7,w0],[w60,w8,w6,w7,w0,w9],[w60,w8,w6,w7,w0,w15],[w260,w8,w23,w6,w7,w0],[w77,w21,w6,w0,w1],[w77,w13,w7,w0,w1,w15],[w26,w85,w0,w1,w15,w5],[w22,w110,w6,w3,w0,w1],[w22,w141,w2,w7,w18,w1],[w22,w25,w2,w7,w18,w1],[w22,w2,w228,w7,w18,w1],[w22,w2,w4,w308,w7,w1],[w22,w2,w4,w0,w29,w65],[w22,w2,w4,w0,w204,w1],[w22,w2,w6,w7,w18,w1],[w392,w2,w4,w7,w106,w1],[w216,w2,w4,w7,w18,w1],[w261,w21,w6,w3,w0,w1],[w21,w16,w6,w7,w0,w1],[w21,w16,w6,w0,w1],[w21,w43,w6,w3,w0,w1],[w21,w17,w4,w30,w0,w1],[w21,w2,w4,w0,w29,w1],[w21,w2,w4,w0,w19,w1],[w21,w225,w4,w3,w0,w1],[w21,w91,w4,w3,w0,w1],[w21,w40,w6,w0,w9,w1],[w21,w40,w6,w0,w1],[w21,w294,w6,w3,w0,w1],[w21,w13,w6,w3,w9,w1],[w21,w42,w6,w3,w0,w1],[w21,w8,w6,w3,w0],[w21,w8,w6,w3,w0,w9],[w21,w8,w6,w3,w0,w1],[w21,w6,w30,w0,w9,w1],[w21,w6,w30,w0,w1],[w21,w6,w3,w313,w0,w1],[w21,w6,w3,w0,w31,w1],[w21,w6,w0,w11,w1],[w16,w41,w6,w3,w0,w5],[w16,w2,w4,w73,w0,w1],[w16,w2,w13,w8,w7,w0],[w16,w2,w8,w6,w54,w0],[w16,w2,w6,w7,w94,w0],[w16,w2,w6,w73,w0,w1],[w16,w115,w6,w7,w0,w1],[w16,w13,w6,w7,w9,w1],[w16,w8,w23,w6,w7,w0],[w16,w8,w6,w7,w0,w9],[w43,w2,w6,w7,w0,w19],[w110,w2,w4,w7,w0,w19],[w110,w6,w7,w0,w11,w1],[w217,w141,w2,w7,w0,w1],[w161,w2,w4,w7,w0,w29],[w161,w2,w4,w7,w0,w19],[w78,w6,w0,w1,w15,w5],[w162,w2,w4,w7,w1,w206],[w162,w2,w4,w7,w1,w45],[w162,w2,w4,w0,w1,w65],[w46,w72,w6,w9,w1,w5],[w46,w139,w6,w0,w1,w5],[w46,w2,w13,w8,w24,w5],[w46,w2,w76,w0,w1,w5],[w46,w2,w8,w147,w0,w5],[w46,w36,w6,w0,w1,w5],[w46,w13,w8,w23,w0,w5],[w46,w42,w8,w0,w1,w5],[w46,w42,w8,w0,w5],[w52,w2,w53,w8,w3,w5],[w52,w2,w63,w8,w3,w5],[w52,w13,w8,w23,w3,w5],[w52,w13,w23,w3,w1,w5],[w264,w41,w8,w6,w3,w0],[w264,w41,w6,w3,w0,w1],[w41,w32,w8,w6,w3,w0],[w41,w32,w6,w3,w0],[w41,w32,w6,w3,w0,w9],[w41,w32,w6,w3,w0,w1],[w41,w13,w8,w3,w0,w5],[w41,w42,w8,w3,w0,w5],[w41,w8,w6,w7,w3,w0],[w41,w8,w6,w3,w0,w34],[w41,w8,w6,w3,w0,w5],[w41,w6,w7,w3,w0,w1],[w41,w6,w3,w119,w0,w5],[w41,w6,w3,w0,w34,w1],[w41,w6,w3,w0,w24,w5],[w177,w23,w6,w3,w0,w5],[w177,w6,w3,w0,w15,w5],[w32,w2,w13,w8,w3,w24],[w32,w2,w13,w3,w24,w1],[w32,w2,w53,w8,w3,w0],[w32,w36,w8,w6,w3,w0],[w32,w13,w8,w23,w3,w0],[w32,w13,w23,w3,w0,w1],[w32,w231,w6,w3,w0,w9],[w32,w42,w8,w3,w0,w9],[w32,w8,w6,w3,w0,w107],[w32,w6,w3,w0,w31,w9],[w32,w6,w3,w0,w107,w1],[w265,w2,w6,w7,w0,w1],[w414,w2,w8,w3,w24,w5],[w267,w2,w8,w6,w3,w5],[w267,w2,w6,w3,w1,w5],[w268,w2,w76,w3,w0,w1],[w72,w39,w6,w3,w9,w1],[w139,w39,w6,w3,w0,w1],[w139,w6,w7,w3,w0,w1],[w139,w6,w49,w0,w1,w5],[w39,w2,w13,w8,w3,w24],[w39,w2,w8,w147,w3,w0],[w39,w36,w6,w3,w0,w1],[w39,w13,w8,w23,w3,w0],[w39,w42,w8,w3,w0],[w39,w42,w8,w3,w0,w1],[w39,w6,w3,w31,w9,w1],[w39,w6,w49,w0,w1,w15],[w39,w6,w49,w9,w1],[w416,w8,w6,w3,w0,w5],[w417,w2,w8,w6,w3,w0],[w418,w2,w8,w6,w3,w0],[w121,w6,w7,w0,w9,w1],[w141,w2,w7,w10,w18,w1],[w33,w4,w7,w44,w0,w19],[w222,w4,w7,w44,w0,w1],[w2,w224,w4,w7,w18,w1],[w2,w91,w4,w7,w0,w19],[w2,w4,w229,w7,w18,w1],[w2,w4,w40,w28,w0,w1],[w2,w4,w13,w7,w18,w1],[w2,w4,w76,w7,w0,w1],[w2,w4,w8,w7,w0,w130],[w2,w4,w8,w7,w0,w18],[w2,w4,w8,w129,w0],[w2,w4,w189,w7,w0,w1],[w2,w4,w79,w7,w19,w45],[w2,w4,w79,w0,w204,w1],[w2,w4,w92,w191,w0,w1],[w2,w4,w92,w237,w0,w1],[w2,w4,w116,w7,w38,w1],[w2,w4,w308,w28,w0,w1],[w2,w4,w191,w7,w0,w1],[w2,w4,w191,w28,w0,w1],[w2,w4,w191,w0,w1],[w2,w4,w125,w0,w19,w1],[w2,w4,w7,w28,w0,w29],[w2,w4,w7,w28,w0,w19],[w2,w4,w7,w28,w18,w1],[w2,w4,w7,w126,w19,w1],[w2,w4,w7,w18,w155,w1],[w2,w4,w7,w106,w19],[w2,w4,w3,w28,w126,w1],[w2,w4,w28,w0,w29],[w2,w186,w7,w0,w19,w1],[w2,w40,w6,w28,w0,w1],[w2,w75,w8,w7,w0],[w2,w13,w8,w7,w3,w24],[w2,w13,w8,w3,w54,w0],[w2,w13,w8,w3,w130,w5],[w2,w13,w8,w3,w18,w5],[w2,w13,w8,w49,w24,w5],[w2,w13,w6,w7,w18,w1],[w2,w13,w3,w54,w0,w1],[w2,w53,w8,w7,w3,w0],[w2,w53,w8,w3,w0,w37],[w2,w53,w8,w3,w0,w242],[w2,w53,w8,w3,w24,w5],[w2,w76,w8,w3,w0,w5],[w2,w76,w6,w7,w0,w1],[w2,w76,w7,w0,w1],[w2,w99,w8,w6,w7,w0],[w2,w99,w6,w7,w0,w1],[w2,w99,w6,w3,w24,w5],[w2,w63,w8,w7,w0],[w2,w63,w8,w7,w0,w1],[w2,w63,w8,w3,w24,w5],[w2,w8,w147,w49,w0,w5],[w2,w8,w6,w7,w0,w130],[w2,w8,w6,w7,w0,w18],[w2,w8,w6,w7,w0,w19],[w2,w8,w6,w7,w24,w11],[w2,w8,w6,w3,w514,w0],[w2,w8,w6,w3,w28,w0],[w2,w8,w6,w150,w24,w5],[w2,w8,w6,w129,w0],[w2,w8,w6,w54,w0,w11],[w2,w8,w3,w73,w0],[w2,w8,w3,w73,w0,w1],[w2,w6,w189,w7,w0,w1],[w2,w6,w7,w0,w203,w1],[w2,w6,w54,w0,w11,w1],[w223,w53,w8,w3,w0,w5],[w223,w8,w6,w3,w0,w242],[w183,w4,w7,w0,w19,w1],[w36,w40,w6,w7,w0,w1],[w36,w53,w8,w3,w0,w5],[w36,w8,w6,w7,w3,w0],[w36,w8,w6,w3,w0,w37],[w68,w4,w0,w200,w1,w5],[w68,w85,w0,w1,w5],[w91,w6,w7,w0,w11,w1],[w4,w8,w3,w54,w240,w0],[w75,w8,w23,w3,w0,w5],[w75,w8,w3,w0,w9,w5],[w75,w6,w7,w0,w9,w1],[w492,w3,w0,w27,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 63) (nx := stop_x_4) (decHints stop_P 497 [0xb3bc1f3bac9c3b9c,0xac0dfe0fe0f7b7b3,0xf82fe0f51f82f51f,0xa0df301dfba0dfc0,0xf22b2b203f2d03fb,0x2f02b007f7b0e003,0xf00bb61fbb7b7ba,0xb3b43f7b301f05cc,0xb3f55f47f92fc0f3,0xfc70df0389f53fbb,0x2f87fc2fe0f77ff3,0x2b0dfcdd0fd6fbb9,0xac0e2b00e0fff0df,0x2f2b03003b3b2b2b,0xb339c35f3b14e6ff,0x39cf6f002b2be1f2,0x2b03b63fa2f402b0,0x2bc1f3b3b25f002b,0x9c3b43fd1fb9ff1f,0xb3b7b3b3bd6fac3b,0x33f141df3bf1f7b7,0xeac02bf6fac9c2b0,0x7b2b7b00e2b002b0,0xf02fc0f2b63f007b,0xdf389f73fabc3f37,0xfc70df2b9c73f131,0x3ff6fab02fc2f3f3,0xf4b2f9c2bb2f42be,0xb0df145f83ff2ff2,0xbb1fb1f1cfb0dfaf,0xdfb1ffb0dfac7b6,0x5c1c0df7b7b67b4b,0x3c0f3301f01f301f,0xf3c0fc0fe60dfc0f,0x1d3b01f33c0fe60d,0xdf9ab3b2e60df71f,0x5c392f79fd1f3e60,0xf201df02f33fc0f2,0x7c0df1e321d71f61,0x60dfab3ab3babc0f,0xc7c0df3c0fb70dfe,0x193f83f3b70df330,0xb0df2d6eb0df3a3f,0xdf3b6ac3b3bab1ce,0xbac66a3f63b2deb0,0x660f7b60f7b2d2d3,0x3f8a0dfd0f25faa6,0xbdcdbd2beb37f2be,0xba88cdaa0df88bba,0x2f412b2b7f2fabbb,0xb2b1e42b2bbd0dff,0xfaad0ff3fbbec412,0xbaa9fa89f33d0fc2,0xfbbc3fb3faa7bcdb,0x7f9abbc3f131df67,0x14fbb0df47fcdeb4,0x2bbb0df0e2bd2f2b,0xa99f51f65f83f57f,0xf81f0031df22f81f,0xd3faa7b7baa31f34,0x6bb12f31f57b12fa,0x547fc3f47fb3f21f,0x7f33a12f81f51f2b,0xcd87fcd91fabbcd7,0xfd3f7ba55fcdaacd,0xa3b7b3b7b3b75f99,0xaa7b7ba9f7bcd53f,0x3bdb0df0b0b0ea7b,0x31df0e2f2b73faa,0xf25c3be3f0e0ac41,0xfe1fc2f2bc2f0cf3,208]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:=[[w494,w8,w6,w3,w0,w5],[w496,w6,w3,w0,w1,w5],[w501,w8,w6,w3,w0,w5],[w13,w42,w8,w3,w24,w5],[w13,w86,w3,w18,w1,w5],[w13,w8,w23,w7,w3,w0],[w13,w8,w23,w3,w24,w5],[w13,w8,w23,w49,w0,w5],[w13,w8,w3,w0,w107,w5],[w13,w8,w3,w9,w24,w5],[w13,w8,w3,w24,w107,w5],[w13,w23,w3,w24,w1,w5],[w13,w6,w193,w3,w1,w5],[w53,w8,w23,w3,w0,w5],[w53,w8,w3,w0,w9,w5],[w76,w86,w3,w0,w1,w5],[w85,w7,w0,w9,w1],[w85,w7,w0,w1,w15],[w85,w3,w0,w27,w1,w5],[w301,w8,w6,w3,w0,w9],[w301,w6,w3,w0,w9,w1],[w42,w8,w7,w3,w0,w9],[w42,w8,w3,w0,w34],[w42,w8,w3,w0,w34,w1],[w42,w8,w49,w0,w5],[w302,w86,w3,w0,w18,w5],[w86,w7,w0,w18,w1],[w99,w23,w6,w3,w0,w5],[w99,w6,w3,w0,w15,w5],[w63,w8,w23,w3,w0,w5],[w63,w8,w3,w0,w9,w5],[w63,w6,w7,w0,w1,w15],[w8,w23,w6,w7,w0,w11],[w8,w23,w6,w3,w54,w0],[w8,w23,w6,w150,w0,w5],[w8,w23,w6,w541,w0,w5],[w8,w147,w3,w0,w107,w5],[w8,w6,w193,w3,w0,w5],[w8,w6,w7,w3,w0,w107],[w8,w6,w7,w0,w11,w15],[w8,w6,w3,w236,w0,w5],[w8,w6,w3,w520,w0,w5],[w8,w6,w3,w54,w240,w0],[w8,w6,w3,w54,w0,w9],[w8,w6,w3,w54,w0,w15],[w8,w6,w3,w0,w557,w5],[w8,w6,w150,w0,w15,w5],[w8,w6,w542,w0,w9,w5],[w23,w6,w3,w54,w0,w1],[w6,w310,w7,w3,w0,w1],[w6,w7,w3,w316,w0,w1],[w6,w7,w3,w317,w0,w1],[w6,w7,w3,w326,w0,w1],[w6,w7,w3,w198,w0,w1],[w6,w7,w44,w0,w18,w1],[w6,w7,w44,w0,w19,w1],[w6,w7,w0,w29,w9,w1],[w6,w7,w0,w29,w152,w1],[w6,w7,w0,w9,w19,w1],[w6,w7,w0,w153,w1,w15],[w6,w7,w0,w19,w156,w1],[w6,w7,w0,w19,w15],[w6,w7,w9,w38,w1],[w6,w3,w28,w44,w0,w1],[w6,w3,w28,w198,w0,w1],[w6,w3,w73,w0,w1,w15],[w6,w3,w54,w240,w0,w1],[w6,w3,w54,w0,w9,w1],[w6,w3,w0,w203,w15,w5],[w502,w3,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 63) (nx := stop_x_4) (decHints stop_P 160 [0x75f304f5a3fbbe0f,0x27f71f17fc6fbb1c,0xdf93f4d45f3b271f,0x7f2b1e0ac14fab0,0x2b0e01cbb0df2b00,0x933f1f3bab7b002b,0xc333b3b5c3b3b5c9,0xb7bbb67bbb60ebb5,0xb14f2b04f24f7b6b,0x2be6f2ba60df24f2,0xfe0f2bbb2bbb55ab,0xb522f7b34f222f65,0xe0fe0f3cd34f65f8,0xb0c22f69f30c3b1d,0xc3d1f3bb79f5ccd3,0x2f8b8b32bd2f3cd0,0xbe2f2b2b063f0ada,0x2bb2f8b5582f22f8,0x5c02b08bac2bac1e,0x3f0bb3b5c1cdb0df,0x4b5c2b2b99e2fcd3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 326 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w55,w84,w6,w3,w0,w9,w5],[w55,w2,w4,w7,w0,w11],[w55,w2,w188,w3,w0,w5],[w55,w2,w6,w7,w0,w11],[w55,w68,w4,w3,w0,w5],[w55,w68,w6,w3,w0,w5],[w55,w6,w7,w3,w0,w9],[w55,w6,w3,w0,w34,w9],[w55,w6,w3,w0,w9,w11,w5],[w58,w2,w4,w3,w28,w0],[w108,w2,w4,w3,w0,w1,w5],[w108,w2,w6,w3,w0,w1,w5],[w109,w2,w4,w92,w7,w0,w1],[w109,w2,w4,w92,w0,w1],[w109,w2,w4,w7,w28,w0,w1],[w109,w2,w4,w28,w0,w1],[w136,w84,w2,w4,w0,w1],[w136,w2,w4,w3,w10,w0,w1],[w136,w2,w4,w3,w0,w31,w1],[w136,w6,w3,w0,w9,w1],[w208,w6,w3,w0,w1,w5],[w59,w52,w2,w8,w6,w3,w5],[w59,w52,w2,w6,w3,w1,w5],[w59,w32,w2,w8,w6,w3,w0],[w59,w32,w2,w6,w3,w0,w1],[w59,w2,w13,w8,w3,w0,w5],[w59,w2,w53,w8,w3,w0,w5],[w59,w2,w8,w6,w7,w3,w0],[w59,w2,w8,w6,w3,w0,w242],[w59,w2,w8,w6,w3,w24,w5],[w59,w223,w8,w6,w3,w0,w5],[w59,w8,w23,w6,w3,w0,w5],[w59,w8,w6,w3,w0,w9,w5],[w59,w8,w6,w3,w0,w15,w5],[w59,w23,w6,w3,w0,w1,w5],[w88,w8,w23,w6,w3,w0,w5],[w88,w8,w6,w3,w0,w1,w5],[w88,w8,w6,w3,w0,w5],[w71,w13,w3,w0,w1,w15,w5],[w71,w13,w3,w9,w1,w5],[w71,w42,w3,w9,w1,w5],[w71,w6,w7,w3,w0,w1,w15],[w71,w6,w7,w3,w9,w1],[w71,w6,w3,w31,w9,w1,w5],[w71,w6,w3,w34,w9,w1],[w137,w2,w40,w3,w0,w1,w5],[w137,w2,w8,w3,w0,w5],[w120,w2,w4,w7,w28,w0,w1],[w120,w2,w4,w28,w0,w1],[w209,w2,w4,w196,w0,w1],[w157,w2,w4,w7,w0,w19,w1],[w14,w158,w2,w4,w7,w0,w1],[w14,w12,w22,w2,w4,w7,w1],[w14,w89,w2,w4,w3,w10,w5],[w14,w26,w6,w0,w1,w15,w5],[w14,w22,w2,w4,w7,w94,w1],[w14,w22,w2,w4,w7,w1,w206],[w14,w22,w2,w4,w7,w1,w45],[w14,w22,w2,w4,w0,w1,w65],[w14,w22,w2,w4,w50,w1],[w14,w21,w2,w4,w0,w1],[w14,w161,w2,w4,w7,w0,w1],[w14,w25,w2,w7,w10,w0,w1],[w14,w48,w4,w0,w27,w1,w5],[w14,w2,w104,w7,w10,w0,w1],[w14,w2,w4,w7,w94,w0,w1],[w14,w2,w4,w7,w28,w0,w1],[w14,w2,w4,w7,w10,w9,w1],[w14,w2,w4,w7,w10,w45],[w14,w2,w4,w7,w0,w31,w1],[w14,w2,w4,w7,w0,w27,w1],[w14,w2,w4,w7,w0,w154,w1],[w14,w2,w4,w28,w0,w1],[w14,w68,w4,w0,w1,w15,w5],[w14,w68,w6,w0,w1,w5],[w14,w6,w7,w0,w9,w1],[w14,w6,w7,w0,w1,w15],[w14,w6,w3,w10,w9,w1,w5],[w14,w6,w3,w0,w27,w1,w5],[w253,w89,w2,w4,w3,w0,w5],[w66,w89,w2,w4,w3,w0,w5],[w66,w48,w4,w0,w27,w1,w5],[w66,w2,w184,w4,w0,w1,w5],[w66,w2,w4,w7,w0,w27,w1],[w66,w184,w4,w0,w1,w5],[w66,w6,w3,w0,w27,w1,w5],[w174,w2,w4,w3,w0,w29,w5],[w174,w2,w4,w3,w38,w1,w5],[w158,w2,w4,w7,w0,w1],[w158,w2,w56,w3,w0,w1,w5],[w211,w2,w4,w7,w11,w1],[w159,w2,w4,w8,w3,w0,w5],[w159,w2,w8,w6,w3,w0,w5],[w12,w46,w2,w4,w0,w1,w5],[w12,w46,w2,w6,w0,w1,w5],[w12,w52,w2,w8,w6,w3,w5],[w12,w32,w2,w8,w6,w3,w0],[w12,w39,w2,w4,w3,w0,w1],[w12,w39,w2,w6,w3,w0,w1],[w12,w2,w4,w40,w7,w0,w1],[w12,w2,w4,w7,w3,w126,w1],[w12,w2,w4,w7,w237,w0,w1],[w12,w2,w4,w7,w0,w29],[w12,w2,w4,w7,w0,w19],[w12,w2,w4,w7,w18,w1],[w12,w2,w4,w7,w38,w1],[w12,w2,w4,w237,w0,w1],[w12,w2,w40,w6,w7,w0,w1],[w12,w2,w13,w8,w3,w0,w5],[w12,w2,w53,w8,w3,w0,w5],[w12,w2,w8,w6,w7,w3,w0],[w12,w2,w8,w6,w3,w0,w37],[w12,w2,w8,w6,w3,w24,w5],[w12,w36,w8,w6,w3,w0,w5],[w12,w13,w6,w3,w9,w1,w5],[w12,w8,w23,w6,w3,w0,w5],[w12,w8,w6,w3,w0,w9,w5],[w12,w6,w7,w3,w44,w0,w1],[w67,w40,w6,w3,w0,w1,w5],[w67,w13,w6,w3,w0,w1,w5],[w67,w300,w6,w3,w0,w1,w5],[w67,w8,w6,w3,w0,w5],[w67,w6,w7,w3,w0,w1],[w255,w22,w2,w4,w7,w3,w1],[w89,w2,w4,w505,w3,w0,w5],[w89,w2,w4,w7,w3,w0],[w89,w2,w4,w3,w0,w37],[w212,w2,w4,w3,w9,w1,w5],[w375,w2,w4,w3,w0,w1,w5],[w258,w16,w2,w4,w7,w0,w1],[w380,w2,w4,w3,w0,w1,w5],[w214,w2,w4,w3,w0,w1,w5],[w214,w2,w6,w3,w0,w1,w5],[w60,w2,w4,w8,w7,w0],[w60,w2,w13,w8,w3,w0,w5],[w60,w2,w8,w6,w7,w0],[w60,w2,w8,w6,w7,w0,w1],[w60,w8,w23,w6,w3,w0,w5],[w60,w8,w6,w3,w0,w9,w5],[w60,w8,w6,w3,w0,w15,w5],[w260,w8,w23,w6,w3,w0,w5],[w77,w2,w13,w7,w0,w1],[w77,w13,w42,w3,w0,w1,w5],[w77,w13,w3,w0,w1,w15,w5],[w77,w6,w7,w0,w9,w1],[w77,w6,w7,w0,w1,w15],[w77,w6,w3,w0,w27,w1,w5],[w389,w2,w4,w7,w0,w1],[w26,w2,w4,w0,w200,w1,w5],[w26,w2,w85,w0,w1,w5],[w26,w2,w8,w6,w3,w24,w5],[w26,w40,w6,w0,w1,w15,w5],[w26,w8,w23,w6,w3,w0,w5],[w26,w8,w6,w3,w0,w15,w5],[w22,w16,w25,w2,w7,w0,w1],[w22,w16,w2,w4,w7,w94,w0],[w22,w16,w2,w4,w7,w0,w206],[w22,w16,w2,w6,w7,w0,w1],[w22,w110,w2,w4,w3,w0,w1],[w22,w217,w2,w4,w7,w0,w1],[w22,w162,w2,w4,w7,w1],[w22,w25,w2,w7,w0,w11,w1],[w22,w2,w4,w30,w0,w50,w1],[w22,w2,w4,w7,w3,w106,w1],[w22,w2,w4,w7,w0,w29,w1],[w22,w2,w4,w7,w0,w18,w1],[w22,w2,w4,w7,w0,w19,w1],[w22,w2,w4,w7,w0,w347,w1],[w22,w2,w4,w7,w0,w38,w1],[w22,w2,w4,w7,w18,w1],[w22,w2,w4,w3,w94,w0,w65],[w22,w2,w4,w3,w28,w0,w1],[w22,w2,w4,w3,w0,w247],[w22,w2,w4,w0,w11,w1,w65],[w22,w6,w7,w3,w0,w1,w15],[w391,w2,w4,w7,w0,w38,w1],[w61,w411,w2,w4,w3,w1,w5],[w61,w2,w4,w7,w0,w38,w1],[w61,w6,w3,w9,w1,w5],[w216,w16,w2,w4,w7,w0,w1],[w395,w2,w4,w7,w0,w1],[w261,w21,w2,w4,w3,w0,w1],[w396,w2,w4,w3,w0,w1],[w262,w6,w3,w0,w27,w1,w5],[w397,w2,w4,w7,w3,w0,w1],[w84,w2,w4,w0,w132,w5],[w84,w40,w6,w0,w9,w1,w5],[w84,w13,w6,w3,w9,w1,w5],[w84,w8,w6,w3,w0,w9,w5],[w84,w6,w30,w0,w9,w1,w5],[w21,w16,w2,w4,w7,w0,w1],[w21,w16,w2,w4,w0,w1],[w21,w43,w2,w4,w3,w0,w1],[w21,w17,w4,w3,w0,w1],[w21,w2,w4,w30,w0,w9,w1],[w21,w2,w4,w30,w0,w1],[w21,w2,w4,w7,w0,w11,w1],[w21,w2,w4,w3,w313,w0,w1],[w21,w2,w4,w3,w10,w0,w1],[w21,w2,w4,w3,w0,w31,w1],[w21,w2,w4,w0,w11,w1],[w21,w4,w6,w3,w0,w1],[w21,w6,w7,w3,w0,w9,w1],[w21,w6,w7,w3,w0,w1],[w21,w6,w3,w0,w9,w1],[w21,w6,w3,w0,w1],[w160,w17,w4,w3,w0,w1,w5],[w160,w6,w3,w0,w9,w1,w5],[w160,w6,w3,w0,w1,w5],[w16,w17,w4,w7,w44,w0,w1],[w16,w2,w224,w4,w7,w0,w1],[w16,w2,w115,w4,w7,w0,w1],[w16,w2,w4,w229,w7,w0,w1],[w16,w2,w4,w13,w7,w0,w1],[w16,w2,w4,w8,w7,w0],[w16,w2,w4,w92,w0,w1],[w16,w2,w4,w125,w0,w1],[w16,w2,w4,w7,w94,w0],[w16,w2,w4,w7,w28,w0,w1],[w16,w2,w4,w7,w126,w0,w1],[w16,w2,w4,w7,w0,w199],[w16,w2,w4,w7,w0,w31],[w16,w2,w4,w7,w0,w155,w1],[w16,w2,w4,w28,w0,w1],[w16,w2,w186,w7,w0,w1],[w16,w2,w13,w8,w3,w0,w5],[w16,w2,w13,w6,w7,w0,w1],[w16,w2,w8,w6,w7,w0],[w16,w183,w4,w7,w0,w1],[w16,w13,w6,w3,w9,w1,w5],[w16,w8,w23,w6,w3,w0,w5],[w16,w8,w6,w3,w0,w9,w5],[w16,w6,w7,w44,w0,w1],[w16,w6,w7,w0,w9,w1],[w43,w401,w2,w4,w7,w3,w0],[w43,w2,w4,w116,w30,w7,w0],[w43,w2,w4,w30,w7,w0,w106],[w43,w2,w4,w7,w0,w29],[w43,w2,w4,w7,w0,w19],[w43,w2,w4,w7,w0,w38,w1],[w43,w2,w6,w7,w0,w11,w1],[w43,w91,w6,w7,w3,w0,w1],[w43,w6,w7,w3,w0,w9,w1],[w110,w2,w4,w7,w0,w11,w1],[w110,w6,w7,w3,w0,w1],[w217,w2,w4,w7,w0,w18,w1],[w161,w2,w4,w7,w0,w11,w1],[w403,w2,w4,w0,w1,w5],[w78,w25,w2,w0,w1,w5],[w78,w33,w2,w4,w0,w1,w5],[w78,w2,w104,w0,w1,w5],[w78,w2,w4,w506,w0,w1,w5],[w78,w2,w4,w0,w29,w1,w5],[w78,w2,w4,w0,w1,w172,w5],[w78,w2,w4,w0,w1,w578,w5],[w78,w2,w4,w0,w1,w15,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 326) (nx := stop_x_5) (decHints stop_P 1846 [0xe8ba9c5c3b382f9,0xf980dfaae0fa8ba,0xb0b0e6996980df6e,0xea0e8ba0e8b0ea60,0x6aa3f0df0ea7b7b0,0xe9bc225c7b0e61e9,0xb35c7b6697b99222,0x1f0e3b333e3b1e33,0xe93390e37b7bc1f5,0x433b7b3e39a5c3b1,0xe4cb6b42b2b486b,0x1f43f25261fe0f22,0xf40c1df3c1df33fd,0x42b2b80e4b8ffb1d,0xb48c1df9c1df1cb8,0xe040442b2b80e41c,0xb05c5c2b5c2b5c34,0x229976f4bad2b002,0x1dc91df2b2b8b92f,0xfba0dfdd0df7b68f,0xba0dfdd0df7b1d3b,0x3f88f3190dfda1df,0x770df03f2d0ab2d0,0x1df60c0bcc30f23b,0xdf09f2d36f26c5f,0xeca0bbe1dfebf309,0x50f3bd09f3b6f1df,0xdfab5f1df2bd236f,0x3b3112df602df6f1,0xc53f3b329212dfdd,0x36c6c3b3132df6c0,0x6c229dd770dfdd3b,0x2dde1fb4ff6f4b22,0xfdddd99770df07f2,0xdf35f25f23fe6fa2,0xe6994b223ff1f6a0,0x9694b4b2b2b664b0,0xb92b2b92b993b4b6,0x2b1c52b5d09963f3,0x3b0e2b3b002b2b3b,0xb0094b2bac0e2b0e,0x2b2b1e963f990904,0x96967b503f993b9a,0x3f602f66dd73f1e2,0x3c1df4cb03f7b7b0,0xe4b8f4c1df2e4cbf,0x8f4fb2b2bec1df80,0xc1df8b7f1df2b2bb,0x11bb7b4188b38b5f,0x6be61df077f64f6b,0xd0df40f7afaed0df,0x116b141e2f48fae,0xc41df044e011aa0,0x416af3140e0b2f7b,0x1488147d222b8b6b,0x7b8b14cbfd4f14cb,0xe42b2b446b0e4ad,0x1e417d7b7b846b6b,0x2b2bec1df82e4bbf,0x66505cf60e04cf44,0xdf02b0e08cf7b2e0,0xe07b7b57b2b7bc32,0xad2b2b7b00b2f2b2,0xad08b0e09cf1c0e0,0x2b2b1e052e1cad0,0x99f7b612df97b8b0,0x67b60c68626b83f2,0xb1e13371f45f7b0c,0xba11447b4486bbb7,0x1bbb91b479f4a442,0x671df14c17f27f6c,0xd7b68f1d93f066f0,0xb3291df0bea1df1,0xa1df0cc1cc388f0b,0xdc1df18bf4137f05,0x130c1df4cb4f2f,0x111e4ec1dfcbf44a,0xc1df45542b842b2b,0xb2b4842b2b771e48,0x2b8477449c1df44b,0x1e14414a42b1e42b,0xb52b42b0e42b2b84,0x80e40c1df4cb454b,0xb008f1df80e42b2b,0xb0bcc1d3b00d1df2,0xffbf2d1b6c9f1df5,0xa0b1cfebf0b0b33c,0x3fbf0b0b3bf1dfec,0xf1df92bd236f50f3,0x93f3b5c3bbf1df39,0x112df9602df9937f,0x3b322212df9923b3,0xa0df00342df5ba3f,0xf2b4b981f0932df7,0x389f2b0e4b57f3b3,0x2770df23f3b3b47f,0x312f55f3c3fd3f1e,0xe2b732df1a0df2b,0xb0e312f2b81f0033,0x441e3483f11e32b2,0x9c837315f6b64433,0xb1dfa4e867f250e2,0x88aa88bba89b1dfb,0x6f3b770df88abbaa,0x3f0c0bcc64d1df64,0xaece8faecaaececf,0xf14fec7e1dfee1df,0x80dfd2f0eabb480d,0xf3f0eac2fa670df4,0xdf24f2b5acdd0f0a,0x70df670dfa04f480,0xf14fe0f3b3002dfc,0xce3f3b3d22df96c,0x4f3b33e0df80fd2f,0x65f9e0f3b3ee0df2,0x2ba2baa0ba02b0a0,0x1e2b0b0b52b57b5a,0x6b5ac2e0b7b2b34f,0xdf07b6ac4b0dfac5,0x2b3b2b0034f1c8c0,0xb552b50e2b3bac0e,0x22f2b3b2b2b3b3b2,0xc3b5c00670df2b00,0x3b34f1c5d1c5d5d1,0xb3002b2b3b3b550e,0xc0e80e188b2e87b7,0x5cf0604cf88bb9,0xa077f060e060e06a,0x2df90a70dfbd0e0,0x33b3c22df2bc3b34,0x3cb8cb391f9cbb35,0x44f9c161df30e7f5,0x1140f44775f4032b,0xe06be61df16baa00,0xe2fcb8fc8fc14411,0x97f88b1144d4f40f,0x4bdbd2b2b40e1411,0x1f44f88d4f141df4,0xb001cb4cbb9f87f9,0xe1411e02e1410b0,0xf632df308b97f414,0x61e0661e140e1075,0x641dfcb8739c0e06,0xdf118100880e1811,0x230df85feb3b0e41,0xb87b3302df900110,0x5c66f0e010417b50,0xb0df5cbb3b35c03b,0xe43354f9c9c94b04,0x442b2b95feb2b001,0x43b2b0a7f400b7f3,0x9fa5f14d9f44002b,0x4d9f0e0b5fac04d,0x47ba51df9c07b040,0xc5f7b2b140443af0,0xbeb4e9f001e42b2b,0xb7b02b2b0e0eb3b3,0xb0e3beb3beb3b2b2,0x5cebac7b7b0e3b6,0xb0330e02b3b3b02b,0x2b09c000e3b003b3,0x4f007ba7f09c07b0,0x2b351df2bf9f1e05,0xb51f1af3b2b2b0af,0x2ba5f2b02b02b2,0x3b031df2b9c2b3af,0xb7b02b2b0251df3b,0xa51df9c9c85f002,0xb2b7b022f2b2bc7f,0xc1f9c3bd7f2af3b2,0xf02bb2f0c5f2b03b,0x7b2b7b95f2b02bb5,0xac1e20cac9c0202b,0x9c73112b1df5e0ac,0xf7ab4e7f9c13b1df,0xf7cb1df1126f1b0d,0x10e8381e51df059b,0x3a38338ab1df3381,0x11441488aabaa0e,0x8811cb8001144140,0x1df17cb88bb161df,0x2f7fc6c0df8cb89c,0x440e34001144145f,0x41cb13471d8f3311,0x4410e4cb82b2b82e,0xbcc65d1df63b0011,0x2b52f1dff51df5b0,0xdf04aff7f057d1df,0xfaec0ea00a3ecf51,0x3308fec8e1df33e8,0xea061df0e318f3aa,0x900114414af51df0,0xf99f7f03b5c012df,0x8f23b3002dfc70d,0x1df3b3922df96cf0,0xdf03303aa18f5bd5,0x3a50a0e07a0dfa32,0xb0e03002b0302b00,0x7f001e2b33202df2,0x54f2b2b318f552bf,0xab812e32b0095f2b,0x8001144188a0031a,0xdf488b85584b1df1,0xf488bb28f7784cc1,0xc7b2b0ef1df878ab,0xdf2b300303028f59,0xdf7cb6b430a7f532,0x30033b3b5afcb961,0x33b3b003b002b2b,0xf300961df0375f0e,0x8f714434d5fab740,0x550e05053e090043,0x64f0e150011]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w78,w2,w56,w0,w1,w5],[w78,w2,w6,w0,w1,w5],[w405,w2,w4,w3,w0,w1],[w162,w2,w4,w7,w0,w1],[w406,w2,w4,w0,w1,w5],[w408,w2,w4,w7,w0,w1],[w263,w6,w3,w0,w1,w5],[w410,w2,w4,w7,w3,w0,w1],[w46,w72,w2,w4,w0,w1,w5],[w46,w72,w2,w6,w0,w1,w5],[w46,w2,w13,w8,w0,w1,w5],[w46,w2,w13,w8,w0,w5],[w46,w13,w6,w0,w1,w15,w5],[w46,w13,w6,w9,w1,w5],[w46,w42,w6,w0,w1,w5],[w46,w6,w0,w9,w1,w5],[w46,w6,w0,w1,w15,w5],[w52,w2,w13,w8,w3,w1,w5],[w52,w2,w13,w8,w3,w5],[w52,w2,w8,w6,w3,w11,w5],[w52,w2,w6,w3,w11,w1,w5],[w52,w8,w23,w6,w3,w0,w5],[w52,w8,w6,w3,w0,w15,w5],[w52,w23,w6,w3,w0,w1,w5],[w41,w8,w6,w3,w0,w9,w5],[w41,w8,w6,w3,w0,w1,w5],[w41,w8,w6,w3,w0,w5],[w41,w6,w3,w0,w9,w1,w5],[w41,w6,w3,w0,w1,w5],[w177,w2,w8,w6,w3,w0,w5],[w177,w2,w6,w3,w0,w1,w5],[w32,w2,w4,w8,w3,w0,w24],[w32,w2,w4,w3,w0,w24,w1],[w32,w2,w13,w8,w3,w0],[w32,w2,w13,w8,w3,w0,w1],[w32,w2,w8,w6,w3,w0,w24],[w32,w2,w6,w3,w0,w24,w1],[w32,w8,w23,w6,w3,w0],[w32,w8,w23,w6,w3,w0,w1],[w32,w8,w6,w3,w0,w9],[w32,w8,w6,w3,w0,w9,w1],[w32,w8,w6,w3,w0,w15],[w32,w23,w6,w3,w0,w1],[w32,w6,w3,w0,w9,w1],[w265,w2,w6,w3,w0,w1,w5],[w72,w39,w2,w4,w3,w0,w1],[w72,w39,w2,w6,w3,w0,w1],[w72,w2,w13,w8,w3,w0,w5],[w72,w2,w6,w7,w3,w0,w1],[w72,w2,w6,w49,w0,w1,w5],[w72,w13,w6,w3,w9,w1,w5],[w72,w42,w6,w3,w0,w1,w5],[w72,w6,w3,w0,w9,w1,w5],[w139,w13,w6,w3,w0,w1,w5],[w139,w6,w3,w0,w1,w5],[w39,w2,w4,w49,w0,w1],[w39,w2,w13,w8,w3,w0],[w39,w2,w13,w8,w3,w0,w1],[w39,w2,w6,w49,w0,w1],[w39,w13,w6,w3,w0,w1,w15],[w39,w13,w6,w3,w9,w1],[w39,w42,w6,w3,w0,w1],[w39,w6,w3,w0,w9,w1],[w39,w6,w3,w0,w1,w15],[w39,w6,w3,w9,w1],[w219,w6,w3,w0,w1,w15,w5],[w419,w6,w3,w0,w9,w1,w5],[w121,w2,w4,w7,w0,w1],[w121,w2,w6,w7,w0,w1],[w121,w6,w3,w0,w9,w1,w5],[w111,w2,w4,w7,w0,w18,w1],[w111,w2,w4,w7,w0,w19,w1],[w111,w2,w4,w3,w28,w0,w1],[w427,w2,w4,w3,w28,w0,w1],[w429,w2,w4,w7,w3,w0,w1],[w51,w2,w4,w7,w0,w19,w1],[w51,w2,w4,w7,w18,w1],[w141,w2,w7,w0,w18,w1],[w141,w2,w3,w10,w18,w1,w5],[w163,w2,w7,w0,w11,w1],[w273,w2,w4,w7,w0,w1],[w274,w2,w4,w7,w0,w1],[w25,w279,w3,w0,w1,w5],[w25,w2,w116,w7,w3,w0,w1],[w25,w2,w7,w3,w28,w0,w1],[w25,w2,w7,w3,w0,w155,w1],[w25,w2,w7,w0,w29,w1],[w25,w2,w7,w0,w18,w1],[w25,w2,w7,w0,w19,w1],[w25,w2,w7,w0,w38,w1],[w25,w2,w3,w28,w0,w1],[w25,w144,w3,w10,w0,w1,w5],[w275,w2,w3,w10,w0,w1,w5],[w276,w2,w3,w10,w0,w1,w5],[w113,w2,w4,w7,w0,w18,w1],[w113,w2,w4,w7,w0,w19,w1],[w113,w2,w4,w3,w28,w0,w1],[w48,w4,w7,w3,w0,w27,w1],[w48,w4,w0,w27,w97,w1,w5],[w48,w4,w0,w27,w11,w1,w5],[w278,w2,w4,w7,w3,w0,w1],[w278,w2,w4,w3,w28,w0,w1],[w178,w179,w2,w4,w3,w0,w1],[w439,w2,w4,w7,w3,w0,w1],[w179,w2,w4,w0,w11,w1],[w17,w181,w2,w4,w7,w0,w1],[w17,w2,w4,w7,w320,w0,w1],[w17,w2,w4,w7,w0,w29,w1],[w17,w2,w4,w7,w0,w19,w1],[w17,w2,w4,w7,w38,w1],[w17,w4,w30,w7,w0,w9,w1],[w122,w4,w3,w149,w0,w1,w5],[w122,w4,w3,w0,w31,w1,w5],[w165,w4,w3,w0,w34,w1],[w33,w2,w4,w7,w0,w19],[w33,w4,w7,w44,w0,w11,w1],[w33,w4,w3,w44,w0,w50,w1],[w33,w4,w95,w0,w11,w1,w5],[w181,w2,w4,w7,w0,w1],[w222,w2,w4,w7,w0,w1],[w102,w4,w3,w0,w27,w1,w5],[w455,w2,w4,w0,w1,w5],[w2,w81,w4,w30,w7,w0],[w2,w225,w4,w7,w3,w0,w1],[w2,w115,w4,w7,w0,w11,w1],[w2,w91,w4,w7,w0,w11,w1],[w2,w473,w4,w0,w1,w5],[w2,w228,w7,w0,w18,w1],[w2,w104,w7,w0,w29,w1],[w2,w4,w485,w7,w0,w1],[w2,w4,w75,w7,w0,w1],[w2,w4,w297,w3,w0,w1,w5],[w2,w4,w497,w3,w0,w1,w5],[w2,w4,w13,w3,w18,w1,w5],[w2,w4,w53,w7,w3,w0,w1],[w2,w4,w53,w3,w0,w37,w1],[w2,w4,w76,w3,w0,w1,w5],[w2,w4,w63,w7,w0,w1],[w2,w4,w8,w7,w3,w0,w24],[w2,w4,w8,w7,w0,w11],[w2,w4,w8,w3,w54,w0],[w2,w4,w8,w3,w0,w130,w5],[w2,w4,w8,w3,w0,w18,w5],[w2,w4,w8,w150,w0,w5],[w2,w4,w6,w7,w0,w18,w1],[w2,w4,w6,w7,w0,w19,w1],[w2,w4,w6,w3,w28,w0,w1],[w2,w4,w189,w3,w0,w1,w5],[w2,w4,w79,w7,w0,w18,w1],[w2,w4,w79,w7,w0,w19,w1],[w2,w4,w79,w7,w11,w1,w45],[w2,w4,w79,w3,w28,w0,w1],[w2,w4,w79,w0,w11,w1,w65],[w2,w4,w20,w0,w246,w1,w5],[w2,w4,w92,w3,w28,w0,w1],[w2,w4,w92,w0,w11,w1],[w2,w4,w116,w30,w7,w0,w1],[w2,w4,w116,w7,w11,w1],[w2,w4,w116,w3,w62,w1],[w2,w4,w117,w3,w37,w1],[w2,w4,w507,w0,w1,w5],[w2,w4,w192,w0,w97,w1,w5],[w2,w4,w125,w3,w0,w31,w1],[w2,w4,w125,w0,w11,w1],[w2,w4,w93,w0,w19,w1,w5],[w2,w4,w93,w0,w205,w1,w5],[w2,w4,w310,w7,w3,w0,w1],[w2,w4,w311,w0,w31,w1,w5],[w2,w4,w195,w7,w0,w18,w1],[w2,w4,w30,w7,w28,w0,w1],[w2,w4,w30,w7,w0,w106,w1],[w2,w4,w30,w7,w0,w155,w1],[w2,w4,w30,w28,w0,w1],[w2,w4,w7,w3,w314,w0,w1],[w2,w4,w7,w3,w94,w0,w65],[w2,w4,w7,w3,w316,w0,w1],[w2,w4,w7,w3,w516,w0,w1],[w2,w4,w7,w3,w28,w0,w1],[w2,w4,w7,w3,w317,w0,w1],[w2,w4,w7,w3,w527,w1],[w2,w4,w7,w3,w528,w0,w1],[w2,w4,w7,w3,w530,w0],[w2,w4,w7,w3,w326,w0,w1],[w2,w4,w7,w3,w327,w0,w1],[w2,w4,w7,w3,w198,w0,w1],[w2,w4,w7,w3,w534,w0,w1],[w2,w4,w7,w3,w0,w573,w1],[w2,w4,w7,w3,w0,w574,w1],[w2,w4,w7,w3,w0,w575,w1],[w2,w4,w7,w3,w553,w1],[w2,w4,w7,w28,w0,w11,w1],[w2,w4,w7,w321,w0,w1],[w2,w4,w7,w44,w0,w18,w1],[w2,w4,w7,w44,w0,w19,w1],[w2,w4,w7,w126,w11,w1],[w2,w4,w7,w118,w0,w18,w1],[w2,w4,w7,w118,w0,w19,w1],[w2,w4,w7,w10,w0,w18,w1],[w2,w4,w7,w10,w0,w38,w1],[w2,w4,w7,w10,w18,w1],[w2,w4,w7,w10,w38,w1],[w2,w4,w7,w0,w29,w18,w1],[w2,w4,w7,w0,w29,w9,w1],[w2,w4,w7,w0,w29,w152,w1],[w2,w4,w7,w0,w29,w50,w1],[w2,w4,w7,w0,w29,w1],[w2,w4,w7,w0,w29,w65],[w2,w4,w7,w0,w29,w45],[w2,w4,w7,w0,w199,w11],[w2,w4,w7,w0,w200,w1],[w2,w4,w7,w0,w555,w1],[w2,w4,w7,w0,w556,w1],[w2,w4,w7,w0,w27,w97,w1],[w2,w4,w7,w0,w27,w11,w1],[w2,w4,w7,w0,w9,w19,w1],[w2,w4,w7,w0,w57,w19,w1],[w2,w4,w7,w0,w153,w1],[w2,w4,w7,w0,w19,w204,w1],[w2,w4,w7,w0,w19,w38,w1],[w2,w4,w7,w0,w19,w156,w1],[w2,w4,w7,w0,w19,w15],[w2,w4,w7,w0,w19,w65],[w2,w4,w7,w0,w19,w45],[w2,w4,w7,w0,w154,w1],[w2,w4,w7,w0,w347,w1],[w2,w4,w7,w0,w568,w1],[w2,w4,w7,w0,w246,w1],[w2,w4,w7,w0,w348,w1],[w2,w4,w7,w0,w204,w1],[w2,w4,w7,w0,w38,w1],[w2,w4,w7,w0,w350,w1],[w2,w4,w7,w0,w351,w1],[w2,w4,w7,w0,w11,w247],[w2,w4,w7,w18,w57,w1],[w2,w4,w7,w18,w50,w1],[w2,w4,w7,w106,w11,w1],[w2,w4,w7,w9,w38,w1],[w2,w4,w3,w82,w94,w0],[w2,w4,w3,w82,w0,w31],[w2,w4,w3,w235,w0,w34,w1],[w2,w4,w3,w314,w0,w1],[w2,w4,w3,w513,w0,w27,w1],[w2,w4,w3,w64,w0,w34,w1],[w2,w4,w3,w28,w44,w0,w1],[w2,w4,w3,w28,w198,w0,w1],[w2,w4,w3,w28,w118,w0,w1],[w2,w4,w3,w28,w539,w0,w1],[w2,w4,w3,w28,w10,w0],[w2,w4,w3,w28,w0,w37,w1],[w2,w4,w3,w28,w0,w1],[w2,w4,w3,w62,w0,w27,w1],[w2,w4,w3,w318,w0,w27,w1],[w2,w4,w3,w519,w0,w1],[w2,w4,w3,w526,w83,w1],[w2,w4,w3,w83,w529,w0],[w2,w4,w3,w83,w554,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 326) (nx := stop_x_5) (decHints stop_P 1938 [0x66064f06501100,0x440e14140b001141,0x100882e1d4f116b,0xb7af148f1141aa0e,0xe01e1330e140c66,0xc1c1e21c2b41e1a1,0x71df0af0df711001,0x1fca0df880df58f1,0x6ca0df0ea660ea6b,0xfca0df771df66e5f,0xfaa3e69af0e6ca0d,0xb1f5da6a21f6371d,0xb6ac880df066f8af,0x71df69c0df0e6ac7,0x64b0df7b66006601,0x1f006880dfac7bac,0xb66e5f58f0e6b1fb,0xf61e03e63e07b666,0xe066f0b1fb1f0093,0x1e0b3fb1f001e1c1,0x69966b1c0dfd71df,0x660b0ba630f61b1b,0x1c0df3e61c0dfbaf,0x1e7baaf1c0df7b7b,0x2bafe6f41f1d9229,0xf6f99229c3f01f3b,0x1df933b921dd71df,0x41f781df15fdaf28,0x991d381df01f0e29,0xfe71df0e215f221d,0xf78fe3feaf1d1d41,0xc0f081df41fc0f53,0x5f15f481df15fcaf,0x9c0fc0f41f681df1,0x291e201fb81df930,0xe15f01ff71df15f2,0xf981dfd51df1d1d0,0xb21d0e01fa3f1d01,0x301b4e0dffaf30b1,0xd0b3bdb70dfe81df,0xb0b7b0bb70df0b3b,0xdf7b3b0b0ba0bcc0,0x7b3b3b0bf3b3b190,0xfaa0b0ba7b333b3b,0xb3bf5fabaa7bf81d,0xf374f6b091df0e33,0x2bf0b3f81dfb70d,0x30bb70df0b3091df,0x4f331c1c2e31c3b3,0x3b3e3033b0bf25f7,0xdf000e3712df3bac,0x281df081df74f591,0x691df0e3b7b3bcaf,0xf2bf1e33b3b190df,0xe31c3b2e3ab381d,0x1c3b55f333b33b00,0x303be1f2bf333b3,0xe031c1e33b3bf5f,0xb0e3b6b3b00812df,0x1bf1e01e30e3b6b6,0x2e0dfa91df291e3,0xdf500ab0c3bf91df,0x2f91df171df2b9f0,0x26c3b290c6c94b3b,0xa1df2d8af2a1df4b,0xf6c6a0df1e26c4b0,0x1f31f660fa2d1a1d,0xba0b0b2d60ba663,0xb06f667a1df63b0b,0xbaa1e65bf0e63b3,0xf6bf0ba663a1df0b,0x1f60fa6a2d3b3a0d,0x1f84f667bf631f63,0xa1df2d084f3a0e63,0xf3bac3b63b3a0df0,0x600667bfac606652,0x63b66f91df62d63b,0x3b63a0df3b6ac3b,0x6bf2e6ac62d2d60e,0x52f4e0ac0e67a1df,0xd2d37f62d63e05e6,0xce057f2d1e3b1e02,0x3b3b63b63b5e052f,0x5c9a1df5e063b3b6,0x41166f502df25c2d,0xa501e0df1e100114,0x16f00a0e02b2b00,0x6f5c0df9aa0e0d0f,0xbabebab426f480f1,0xa1f70df7d7d88b88,0xb2beba58eb8eb714,0xbd5bd8855bdeb542,0xe5eb2b2bbd5eb55,0x55d5f4b9f42b442b,0xdf0b1df4a40b1df,0x771148b0e4aa2b8a,0x5a117733a5110011,0xc2b5e91b1ba5545a,0x9cbb054b5c2b2b5,0x53e0bbbb0bb0a055,0xe2b2e52b5002b2b5,0xb5002bbb553391f3,0xbb8bbb8bbb8b1e58,0xb2b0eb0a552b2b00,0x3b2bbb552bbb5e0e,0xe2bbb0e2b009c03b,0xb88b32b333b1df40,0x17145c47719c8b88,0xb1082b72b111e02b,0xb082b0082b82b082,0x41e0880011aa042,0x74488b558b8d9f41,0x8f01888b98fbb8b7,0x11001177116039,0x2b2b1177332b2b8a,0x6b642b42b2b2b1df,0x8773a90df38331e0,0xb50bbb7b1e8a90df,0x4b1df79cef1df47,0x42b55e12df52b110,0x55ab487f442e542b,0xe11ea1a3e04bb4bb,0x883e101001144551,0xbebaa5a11b0df16b,0xa1a4433a55a5a5ae,0x9bfbd71b4b6b7611,0x1bd4b255db303170,0xa7b7baa5a8b1df13,0x3bd88110ea55a5a5,0xaa88aa88bba8a80b,0x883b0b8a8a5e8a7b,0xbbbb0b80b3bff1df,0x33a37b80b0b1e80b,0x1b99b1df1b9bda88,0x686686880c6ab1df,0xdf49bfbd2beb51e8,0x557d5fcab1df48b1,0xcb848bfbb8b861f8,0x44340fcb1df13150,0xfdb1df1a8f88b88b,0x8f1fb1db1df7aff2,0x11410041fba8f6b4,0xb7babf11f1134884,0x1661bb62e86b86bb,0x1000e44b4b332b2b,0xf41c8f4c8f6b4114,0xb33641df4171532d,0x8b18314a5188b18c,0x6f88bb2b8bb9c181,0x471632df81fb1e4d,0xb7b71732df71fb71,0x7b817b886b1e86bb,0x71832df6b3e86bbb,0xdf8a90df716b89c8,0xb2b7b7b171871932,0xc1df71cb484fb442,0xbada32df77111e08,0xffc3b0df43b0df32,0x31fa88b8b98fb32d,0xff2faa6baf2f31fa,0xbbdf2fdbf0eabd0d,0x9fdbf7d7d5bd4abe,0x8bbad4fc448b8b87,0xb0b1dfbb8bb2b82b,0xb1e49d88fc8d8f8b,0x4471f8118a88bbb8,0xdf1c32df14478abb,0x40100d32dffc8c41,0x44771e18a1e04473,0xe2f1aa1a0010e011,0x44002b2b11448181,0x100445f446af4a4a,0x1c1c1e04811844,0x10011771e1001177,0xfe32df7b7b11771e,0xe1008b82e40e9fc8,0x878b0e8487b41140,0x8b78b88042df7441,0xb55888b8b142df7d,0x7d1e8b2b2b445af8,0xb8bc80df4488557d,0x5545eb42b42b42b2,0xd0e4838f44db1df4,0x44112e6b8b8b7b49,0x773e100775e10077,0xbb8b5a7711cb0e8b,0x7d1e8b7711aa80e5,0x77111e897fa8f7d,0x2e10077483e1a41e,0x10e0771e10077114,0x52b48b1141411a00,0x2b4877bd4454542b,0xf44eb0e4ebeb42e,0x4c9f442b2b487744,0x44cc1df80e414114,0xa44040e0242dfeb0,0x8110c7b481141101,0x844112b2b1311338,0xdfcb801342df17b4,0x1df51cb84cb5c442,0xb2b4dc1df4cba4dc,0xb414844844df0df2,0x411cb12b2b6b831f,0x1cb12b2b660e480e,0xe86b0e8bb7b6b841,0x2b2b886b2e8bb7b1,0x5e4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:=[[w2,w4,w3,w44,w0,w155,w1],[w2,w4,w3,w327,w0,w1],[w2,w4,w3,w531,w0,w1],[w2,w4,w3,w126,w50,w1],[w2,w4,w3,w538,w0,w1],[w2,w4,w3,w73,w0,w1],[w2,w4,w3,w54,w0,w1],[w2,w4,w3,w10,w339,w5],[w2,w4,w3,w0,w37,w31],[w2,w4,w3,w0,w37,w19],[w2,w4,w3,w0,w31,w131],[w2,w4,w3,w0,w31,w202,w1],[w2,w4,w3,w0,w31,w345,w1],[w2,w4,w3,w0,w27,w349,w1],[w2,w4,w3,w0,w27,w69,w1],[w2,w4,w3,w0,w34,w19,w1],[w2,w4,w3,w0,w34,w205,w1],[w2,w4,w3,w0,w564,w1],[w2,w4,w3,w0,w342,w1,w5],[w2,w4,w3,w37,w18,w1],[w2,w4,w3,w106,w69,w1],[w2,w4,w28,w0,w11,w1],[w2,w4,w322,w0,w97,w1,w5],[w2,w4,w323,w0,w11,w1],[w2,w289,w7,w0,w11,w1],[w2,w290,w3,w0,w31,w1,w5],[w2,w481,w3,w0,w1,w5],[w2,w186,w7,w0,w11,w1],[w2,w56,w7,w0,w29,w1],[w2,w56,w3,w0,w31,w1,w5],[w2,w56,w3,w0,w154,w1,w5],[w2,w75,w8,w3,w0,w5],[w2,w75,w6,w7,w0,w1],[w2,w296,w8,w6,w3,w0,w5],[w2,w296,w6,w3,w0,w1,w5],[w2,w495,w6,w3,w0,w1,w5],[w2,w297,w6,w3,w0,w1,w5],[w2,w98,w8,w6,w3,w24,w5],[w2,w98,w6,w3,w24,w1,w5],[w2,w13,w8,w147,w3,w0,w5],[w2,w13,w8,w7,w3,w0],[w2,w13,w8,w7,w3,w0,w1],[w2,w13,w8,w3,w49,w0,w5],[w2,w13,w8,w3,w119,w0,w5],[w2,w13,w8,w3,w0,w24,w5],[w2,w13,w8,w3,w0,w11,w5],[w2,w13,w8,w3,w24,w1,w5],[w2,w13,w8,w3,w24,w5],[w2,w13,w8,w49,w0,w1,w5],[w2,w13,w8,w49,w0,w5],[w2,w13,w6,w3,w18,w1,w5],[w2,w53,w8,w3,w0,w5],[w2,w53,w6,w7,w3,w0,w1],[w2,w53,w6,w3,w0,w37,w1],[w2,w76,w6,w3,w0,w1,w5],[w2,w76,w3,w0,w1,w5],[w2,w85,w7,w0,w1],[w2,w85,w3,w10,w0,w1,w5],[w2,w99,w8,w6,w3,w0,w5],[w2,w99,w6,w3,w0,w1,w5],[w2,w63,w8,w3,w0,w1,w5],[w2,w63,w8,w3,w0,w5],[w2,w63,w6,w7,w0,w1],[w2,w8,w147,w3,w0,w24,w5],[w2,w8,w6,w305,w3,w0,w5],[w2,w8,w6,w7,w3,w0,w24],[w2,w8,w6,w7,w0,w11],[w2,w8,w6,w7,w0,w11,w1],[w2,w8,w6,w3,w64,w0,w5],[w2,w8,w6,w3,w54,w0],[w2,w8,w6,w3,w54,w0,w1],[w2,w8,w6,w3,w10,w24,w5],[w2,w8,w6,w3,w0,w130,w5],[w2,w8,w6,w3,w0,w18,w5],[w2,w8,w6,w3,w0,w19,w5],[w2,w8,w6,w3,w24,w11,w5],[w2,w8,w6,w150,w0,w1,w5],[w2,w8,w6,w150,w0,w5],[w2,w6,w189,w3,w0,w1,w5],[w2,w6,w305,w3,w0,w1,w5],[w2,w6,w7,w3,w94,w0,w1],[w2,w6,w7,w3,w28,w0,w1],[w2,w6,w7,w0,w29,w1],[w2,w6,w7,w0,w18,w1],[w2,w6,w7,w0,w153,w1],[w2,w6,w7,w0,w19,w1],[w2,w6,w7,w0,w38,w1],[w2,w6,w3,w28,w0,w1],[w2,w6,w3,w73,w0,w1],[w2,w6,w3,w54,w0,w1],[w2,w6,w3,w0,w203,w1,w5],[w2,w6,w3,w0,w342,w1,w5],[w283,w4,w7,w0,w11,w1],[w183,w4,w7,w0,w11,w1],[w463,w4,w3,w0,w1,w5],[w81,w4,w7,w3,w44,w0,w1],[w36,w4,w6,w7,w3,w0,w1],[w36,w4,w6,w3,w0,w37,w1],[w36,w4,w7,w3,w44,w0,w1],[w36,w4,w3,w83,w0,w1],[w36,w4,w3,w0,w34,w1],[w36,w4,w3,w0,w131,w1],[w36,w40,w6,w3,w0,w1,w5],[w36,w13,w6,w3,w0,w1,w5],[w36,w53,w6,w3,w0,w1,w5],[w36,w8,w6,w3,w0,w5],[w36,w6,w7,w3,w0,w1],[w36,w6,w3,w0,w37,w1],[w465,w4,w3,w0,w34,w1],[w225,w4,w7,w3,w0,w1],[w470,w4,w3,w82,w0,w1],[w471,w4,w3,w62,w0,w1],[w68,w40,w6,w0,w1,w5],[w68,w8,w6,w3,w0,w1,w5],[w68,w8,w6,w3,w0,w5],[w115,w4,w7,w3,w0,w1,w15],[w115,w4,w3,w83,w0,w1],[w115,w6,w7,w3,w0,w1],[w226,w6,w3,w0,w1,w5],[w124,w4,w3,w0,w34,w1],[w124,w13,w6,w3,w0,w1,w5],[w124,w8,w6,w3,w0,w5],[w91,w4,w7,w3,w0,w9,w1],[w91,w4,w3,w83,w0,w1],[w91,w6,w7,w3,w0,w1],[w285,w6,w3,w0,w1,w5],[w288,w8,w6,w3,w0,w1,w5],[w288,w8,w6,w3,w0,w5],[w4,w40,w3,w0,w27,w1,w5],[w40,w6,w7,w0,w9,w1],[w40,w6,w7,w0,w1,w15],[w40,w6,w3,w0,w27,w1,w5],[w75,w6,w3,w0,w9,w1,w5],[w295,w6,w3,w0,w9,w1,w5],[w188,w6,w3,w0,w1,w15,w5],[w98,w8,w23,w6,w3,w0,w5],[w98,w8,w6,w3,w0,w15,w5],[w98,w23,w6,w3,w0,w1,w5],[w500,w8,w23,w6,w3,w0,w5],[w13,w42,w8,w3,w0,w1,w5],[w13,w42,w8,w3,w0,w5],[w13,w8,w23,w3,w0,w1,w5],[w13,w8,w23,w3,w0,w5],[w13,w8,w3,w0,w9,w1,w5],[w13,w8,w3,w0,w9,w5],[w13,w6,w7,w3,w0,w1,w15],[w13,w6,w7,w3,w9,w1],[w13,w6,w3,w49,w9,w1,w5],[w13,w6,w3,w31,w9,w1,w5],[w13,w6,w3,w34,w9,w1],[w13,w6,w3,w9,w11,w1,w5],[w13,w6,w49,w0,w1,w15,w5],[w13,w6,w49,w9,w1,w5],[w53,w6,w3,w0,w9,w1,w5],[w85,w3,w0,w9,w1,w5],[w85,w3,w0,w1,w15,w5],[w231,w8,w6,w3,w0,w9,w5],[w231,w6,w3,w0,w9,w1,w5],[w42,w8,w3,w0,w9,w1,w5],[w42,w8,w3,w0,w9,w5],[w42,w6,w7,w3,w0,w9,w1],[w42,w6,w3,w0,w31,w1,w5],[w42,w6,w3,w0,w34,w1],[w42,w6,w49,w0,w1,w5],[w86,w3,w0,w18,w1,w5],[w63,w6,w3,w0,w9,w1,w5],[w63,w6,w3,w0,w1,w15,w5],[w8,w23,w6,w7,w3,w0],[w8,w23,w6,w7,w3,w0,w1],[w8,w23,w6,w3,w119,w0,w5],[w8,w23,w6,w3,w10,w0,w5],[w8,w23,w6,w3,w0,w24,w5],[w8,w23,w6,w3,w0,w11,w5],[w8,w6,w7,w3,w0,w9],[w8,w6,w7,w3,w0,w9,w1],[w8,w6,w7,w3,w0,w15],[w8,w6,w3,w119,w0,w9,w5],[w8,w6,w3,w119,w0,w15,w5],[w8,w6,w3,w0,w31,w9,w5],[w8,w6,w3,w0,w27,w5],[w8,w6,w3,w0,w34,w9],[w8,w6,w3,w0,w34,w9,w1],[w8,w6,w3,w0,w9,w24,w5],[w8,w6,w3,w0,w9,w11,w5],[w8,w6,w3,w0,w24,w107,w5],[w8,w6,w3,w0,w24,w15,w5],[w8,w6,w3,w0,w107,w1,w5],[w8,w6,w3,w0,w107,w5],[w8,w6,w3,w0,w11,w15,w5],[w23,w6,w3,w0,w24,w1,w5],[w6,w20,w0,w11,w1,w15,w5],[w6,w192,w3,w0,w27,w1,w5],[w6,w125,w3,w0,w9,w1],[w6,w93,w0,w171,w1,w5],[w6,w193,w3,w0,w1,w5],[w6,w30,w7,w0,w9,w1],[w6,w7,w3,w0,w31,w9,w1],[w6,w7,w3,w0,w27,w1],[w6,w7,w3,w0,w50,w1,w15],[w6,w7,w3,w0,w354,w1],[w6,w7,w44,w0,w11,w1],[w6,w7,w0,w9,w11,w1],[w6,w7,w0,w11,w1,w15],[w6,w3,w82,w0,w9,w1],[w6,w3,w235,w0,w9,w1,w5],[w6,w3,w315,w0,w9,w1],[w6,w3,w64,w197,w0,w1,w5],[w6,w3,w64,w0,w9,w1,w5],[w6,w3,w236,w0,w1,w5],[w6,w3,w62,w0,w9,w1],[w6,w3,w62,w0,w1,w15],[w6,w3,w238,w0,w9,w1],[w6,w3,w238,w0,w1,w15],[w6,w3,w324,w0,w1,w5],[w6,w3,w44,w0,w50,w1],[w6,w3,w197,w0,w1,w5],[w6,w3,w0,w37,w9,w1],[w6,w3,w0,w29,w9,w1,w5],[w6,w3,w0,w29,w152,w1,w5],[w6,w3,w0,w31,w34,w9,w1],[w6,w3,w0,w27,w97,w1,w5],[w6,w3,w0,w27,w11,w1,w5],[w6,w3,w0,w9,w131,w1],[w6,w3,w0,w9,w132,w1,w5],[w6,w3,w0,w9,w132,w5],[w6,w3,w0,w9,w202,w1],[w6,w3,w0,w9,w19,w1,w5],[w6,w3,w0,w9,w69,w1],[w6,w3,w0,w9,w205,w1,w5],[w6,w3,w0,w9,w353,w1],[w6,w3,w0,w152,w1,w5],[w6,w3,w0,w340,w1,w5],[w6,w3,w0,w153,w1,w15,w5],[w6,w3,w0,w19,w156,w1,w5],[w6,w3,w0,w19,w15,w5],[w6,w3,w0,w69,w1,w15],[w6,w3,w0,w156,w1,w5],[w6,w3,w0,w352,w1,w5],[w6,w3,w9,w38,w1,w5],[w6,w95,w0,w11,w1,w5],[w6,w49,w0,w9,w1,w5],[w6,w49,w0,w1,w15,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 326) (nx := stop_x_5) (decHints stop_P 2521 [0x2b88119c12b2b07b,0x4115c10e2b86b2e8,0xbeb0e3b0b446b80e,0x11a13b0e0ba16b10,0xb0df3b0b6b0e8a88,0xdf1ea6baa16b10bd,0x1a10bbb3b0e0be51,0xe47b80b0b1e8a881,0xb4b1e3fb84844fb0,0x41c8f7b7b33844,0x34fb444b4b7b40e1,0xb2b0e4141444b4b3,0x40e064484e411cb2,0x15f0df1006b41141,0x94b942dfdb98b8b1,0x7b7b4fb1e40edb4,0x4fc1df6b411414a0,0x1144541e10ea53e0,0xf002df0c99ec47b,0x1faec662280f6cf8,0xaa0e53caae8f0ea2,0x2b33550ed0f202df,0xfd0fa2b0ea0a0a2b,0xdf0b3667f29aae8,0x29980df030257b98,0xbdc91df2cf02f030,0xb770df25bbd3bf2b,0x65bf39af6e1df263,0xdf7b3b0bcc1b30f,0xb0b3b902df3b3b09,0xf0b7b333b3b7b3b0,0xf0b0ba7b0b0b0f1d,0xb7bf8ff3fa0b3d1d,0xdfab0ea7ba0b0ba0,0xd1df31f1df33b1a0,0x1fa6bbf51dfaa2b8,0xbcc0ba1bc6f7ba62,0xfcc0b17f6001dfab,0xb29f590dfd02df59,0xfcc0ba7b6abb63d3,0xdf091df590dff02d,0x590df19f590df702,0xd1df9590dfe02df9,0xdfb91df3d371df6,0xc0df7b663a1df0c,0xc0dff8faa7bf81df,0xbc6f8b0dfbb0b0b0,0xc12df6c6f6bc6f62,0xdf0e6c6fc6f7cf66,0x66c6f7b0e6a666e1,0xf7ba67bc6f66d1df,0xf5d1df1bbd59a6c6,0xc112df0c996c7d1d,0x6f1b1b226c212df6,0xebf7b88f2d7b68f3,0x3ab0ebf2b305502d,0xdf46f030db25fbf,0x4b5312df5ed1dfab,0xdf2b4bab0df4b4b5,0xdfb4f2b4bfb4f471,0xf9e04bb4f2b2bfd1,0xa0e0a2e09cf2e08c,0x2df2b7b2b7b5e05e,0x6d1ff12df297b061,0xdfac0df2e1df0b3a,0x594f0305acf250e1,0xf994e1dfa22cb0df,0x22dfaeccb0df122d,0xc1b1b6ec22cb0df2,0x6aa21faaf5e1dfae,0xbaa55aa3e1dfaa6a,0xaa5531f322df7b7,0xfa2b0eaa91df94f0,0xdf59faa3e1df4e1d,0xd0df291b30f62822,0xb3f8f3bcf0b37b8,0x31f422dfecaae1df,0xe1dfa8b7b7b0eabb,0xec0e1df7bae1dfaf,0xea3e1dfecaa7baa,0xdf31fb22df05aaec,0xe1df594f7b2b04f1,0x67f7b529ec0cf8b4,0xe22df0b3b3b522df,0xfaa0bcd3bf22df3b,0xd0e0b7b7b0b0bac2,0xfc2f33a30b3d1dfc,0x32df3b432dfafe1d,0x61dfa3cd004fa3b0,0x1b46f4d1df2902f0,0xb46f5d1df297e1df,0xc0df54b2958e1df1,0xe1df2e1df0cfd1fa,0x32df2b5bdaae1df5,0x7b9d0df62bcd0df2,0x60ccd0df622dfb6f,0xb101df62cf6b6f0e,0xdf0304b25ec7b667,0xdf031b8d0df252f1,0x2df161df502b0832,0xa0509c0932df2b34,0xd00d32df0c32df00,0xb2b52b1e01ea0e0a,0xad4e2ba32df55002,0x2bed1df2b7d1df2b,0xad8e1df2b2bfd1df,0xe02bad553344f2b,0x50ea0f32df02b00a,0x1df7b2b002b0e0aa,0x2df8bb32df552b3f,0x2df0e8b042df8be3,0xb0cf33f94f8b8b14,0x2b2b0028f8b9c8b8,0x242df2b0e0a055,0x2b8b3e03ea08b02b,0xe2b442dfbb2b58b,0x9c1cf2b0d1df2b9c,0xb0e2b9c0e2b009c0,0x542df3b7b3b7b0b3,0xf1df1f1df0e0b3b,0xf1ea7baa07b00b0b,0xb642df0b3b0b0b4a,0xb0b3bcd3b742df3,0x4f00a00e0b8d1df,0x7b0b0bcd1ea4f1df,0xb03f1df842df297b,0x8b8b114f0df1007,0x9947f1df6b411410,0x4ab455a90df111e4,0xb298f1df44141911,0x295a1df3671df2b4,0xe2993b99f1df24b5,0x2df5533cf291df31,0xb8f1df00330e2b93,0xb4b332b2b0e33cf2,0x32b2b3bf1df0033a,0xf0886b1e86bbb7b3,0x80bb3b05c1e0230d,0x990650080080e0,0x99a9f9bc05c222b5,0xb6696997b5c9bc22,0x6b90116f0df85c7,0x33008c08c005505c,0x9c02b000e3b03b0,0xe0991e255e7f007b,0x3b9030592b2b5033,0xf831c1c32292f0e9,0x2b30e055081310b7,0xdf030033b3b0e02b,0x900991e255300ef1,0x915f91d7b5c0e21d,0xb5c91d9929292922,0x7b27b65c7b99697,0xe3b0016f002b002b,0xc7ff9f0e03b3b50,0x32df003b0d0fd0f0,0xe3b00d0f0d0f00f,0x2557b0081fd0f005,0xf5580f202df6cf2b,0x9f980df254b0df82,0x6c3b31c622df73f6,0xdf1c232dfdd9b0df,0x31c5dd4b2d3b3ca1,0x22df5a0df23f6c3b,0x8fbb4b5b6c3b31c7,0x6c6c6bfab0c65b65,0xfbb660c65b63b66b,0xb6699e5fac66c12d,0x70df7a1df3b66aba,0xf4f6702df96696c7,0x1e23b6f4f7bac67b,0xbf5f2dd71dff02df,0xcf35f0e2770df223,0x3b06ff4f99771df7,0xf90bff4fbaf19f3b,0xf902df1c1c935f29,0x6c6b4b23b23b3bf4,0xf663b3b69966226c,0xf4f481df29f6d02d,0xff4f7b3b6f4f7b7b,0x4f1a1df305d0542d,0x3b7b2b2b1c1a0df3,0x51df3b5c4e3b7b7b,0xb60f7bacacf7fac3,0x7b7b94b9a1df5c3,0xa5c3b2e93b003b7b,0x5c3b7b002d993b9,0xdf84f60f2a1dfb6f,0x6b6f31f6ac0e68b0,0x7b60f7b667bf7b1e,0xc212df4b223b960f,0x8cf004b0600ac066,0x1c4b0ab0df4b1e0,0x4b009cf0077f001c,0xc332df380df1e04b,0x5b591df3b3881dfa,0x90c6b5922031d02b,0xe96922abb12df95b,0xc691df5cdaf995b1,0xb3b93b5c56fbb99a,0x9abab99a12df3b93,0xaf3b56f50e2b03b,0x3090900990c5b922,0x3b963f4b0e92b91e,0xc3b99a12dfb12df9,0x5b6fb6f66553b3b5,0x66b66c12dfbb0e65,0x2df4b802df7b61e5,0xe5b0fd12df94b931,0x4b0c1e5e12dfb4f4,0xb4f4b5b5b0c4bb4f,0xb222df4b964b4d4b,0x2e3322df52acf5d7,0x3b3314f1c3b522df,0xe3bf1fbcf65f1c3b,0xc422df333b902df1,0xe351c3b432df301,0x233baa0dfcd08f1c,0x9a2f50f73f69f939,0xfaff12df8b9219f2,0xe33b422df9122df,0xfbcfd2fac3bf22df,0x6f0e3b7b2e3b681d,0xe3b333b3b090df5,0x42df337b7bd7f1af,0xf3ab981df2b2b007,0xb032df1e318fac2a,0x1e32e3b33b24f1c3,0xf12f0e31cb22df3b,0x33b27f6aa0dfbbea,0xc380df1bf933bcd,0x37b0e967b33b90e2,0xb9781df93b5c3322,0xa5c3b99a12df1e97,0xfb81df905c2e33b9,0xfd02df78f0e3b12d,0x7b9222dfbb299259,0x822dfe02df78f33b,0x1d3b2d3f2a2f59f9,0xf950f2250f22bf5c,0x9929f974f5c9881d,0x923f5cbcf0e92292,0xdfe81dfacf995c5c,0x2f02df294b33bb22,0x3b2b094b64f950f9,0xc2b0e03b3b2b3b2b,0x570df2b002b002b8,0x12df5592e0903e9,0x1e2b1e20d922df2b,0xc5ab0eac02b570df,0x32e0242df2b0e03a,0xaf331e0b5fa5f0e0,0xb0e37b557b7b32b3,0xb02b308b2e0331e7,0x2b8c2b0e03b3b552,0x1ea50a033002b00,0x2b08b7a0df002b0,0xb7a0dfb32df0e08b,0xb007b7b2b7b552b7,0xe02b7bc5f2b7b2b2,0x2be32df8b2b7b2b1,0x558bb22df5d322df,0xb2b00961df8b5d9c,0x1e8b142df8b5d2,0x2b2e033b552b3b,0x2b3b2b002021e32b,0x2b1e02b1e03b3b55,0x2029c2b008c2b0e0,0x9c5dbcc22df55bc0,0x60e066550e601e2,0x3b09c2b62b002b2e,0x2b2b9c005d00550e,0x2b552b50e2b3b1e0,0x131df2b2e03b3b,0x3b8c0df00670df2b,0x955002b2b1e0550e,0xb6990e29292b2b1e,0xe02b1e02b02e0b02,0x5c5d9955333e02b0,0x3b4b3b4b3b292922,0x2df1e34b30335e03,0x7b302d32df2c29c3,0x34e032e937b7b37b,0x5e0903e92c290e39,0xdfad934e04e902c9,0x554b3b4b204b0e32,0x303007b4b5e03b3b,0x7e099550e9208b4b,0x204b90099558b903,0xb2b2b2e955959920,0x2df09929294b5c94,0x2042df302842dff3,0xdf8b5d5543facf8b,0x53b3b1e4b8b8b142,0xd99551e04b4b1e05,0x90995522000e5c5,0xb08bac4bac90225e,0x4b02200242df004,0x64b0e064b3e03e60,0x62b2b60e2b0e6556,0x70df2b2bb6f2b2b6,0x2b1e5d1c5d55b6fa,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 754 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w55,w26,w2,w4,w3,w0,w5],[w55,w26,w2,w6,w3,w0,w5],[w55,w2,w4,w7,w3,w0],[w55,w2,w4,w3,w0,w11,w5],[w55,w2,w6,w7,w3,w0],[w55,w2,w6,w3,w0,w11,w5],[w55,w6,w3,w0,w9,w5],[w207,w22,w2,w4,w3,w0,w1],[w207,w2,w4,w7,w0,w11,w1],[w58,w14,w2,w4,w7,w3,w0,w1],[w58,w14,w2,w4,w7,w0,w1],[w58,w14,w2,w56,w3,w0,w1,w5],[w58,w12,w2,w4,w7,w3,w0],[w58,w12,w2,w4,w3,w0,w37],[w58,w43,w2,w4,w7,w3,w0],[w58,w100,w2,w4,w3,w0,w5],[w58,w2,w4,w20,w11,w1,w5],[w58,w2,w4,w7,w0,w11,w1],[w58,w2,w4,w3,w64,w0,w5],[w58,w2,w4,w3,w62,w0,w1],[w58,w2,w4,w3,w0,w69,w1],[w58,w2,w56,w3,w0,w1,w5],[w109,w12,w2,w4,w7,w0,w1],[w109,w2,w4,w168,w0,w1,w5],[w109,w2,w4,w3,w0,w37,w1],[w359,w2,w4,w7,w3,w0,w1],[w360,w2,w4,w3,w0,w69,w1],[w135,w84,w2,w4,w0,w1,w5],[w135,w2,w4,w3,w10,w0,w1,w5],[w135,w2,w4,w3,w0,w31,w1,w5],[w135,w6,w3,w0,w9,w1,w5],[w136,w2,w4,w3,w0,w9,w1],[w136,w2,w4,w3,w0,w1],[w363,w2,w4,w3,w10,w0,w1,w5],[w364,w2,w4,w3,w0,w1,w5],[w87,w2,w4,w7,w3,w0,w1],[w87,w2,w4,w3,w0,w37,w1],[w87,w2,w4,w3,w0,w31,w5],[w87,w2,w4,w3,w0,w34,w1],[w87,w2,w4,w3,w0,w131,w1],[w87,w36,w4,w3,w0,w1,w5],[w87,w6,w3,w0,w9,w1,w5],[w365,w2,w4,w3,w0,w34,w1],[w367,w2,w4,w3,w0,w1,w5],[w208,w2,w4,w3,w0,w1,w5],[w59,w2,w4,w8,w3,w0,w5],[w59,w2,w4,w3,w0,w1,w5],[w59,w2,w8,w6,w3,w0,w1,w5],[w59,w2,w8,w6,w3,w0,w5],[w59,w2,w6,w3,w0,w1,w5],[w71,w2,w4,w7,w3,w0,w1],[w71,w2,w13,w3,w0,w1,w5],[w71,w2,w6,w7,w3,w0,w1],[w71,w6,w3,w0,w9,w1,w5],[w71,w6,w3,w0,w1,w15,w5],[w71,w6,w3,w9,w1,w5],[w137,w2,w4,w3,w0,w1,w5],[w137,w2,w6,w3,w0,w1,w5],[w120,w12,w2,w4,w7,w0,w1],[w120,w2,w4,w7,w0,w1],[w120,w2,w4,w196,w0,w1,w5],[w209,w12,w2,w4,w3,w0,w1],[w209,w2,w4,w3,w0,w1],[w157,w22,w2,w4,w3,w0,w1],[w157,w16,w2,w4,w7,w0,w1],[w157,w2,w4,w7,w0,w11,w1],[w14,w158,w2,w4,w3,w0,w1,w5],[w14,w12,w2,w4,w7,w0,w1],[w14,w26,w25,w2,w0,w1,w5],[w14,w26,w33,w2,w4,w0,w1,w5],[w14,w26,w2,w104,w0,w1,w5],[w14,w26,w2,w4,w0,w29,w1,w5],[w14,w26,w2,w4,w0,w1,w172,w5],[w14,w26,w2,w4,w0,w1,w15,w5],[w14,w26,w2,w56,w0,w1,w5],[w14,w26,w2,w6,w0,w1,w5],[w14,w22,w2,w4,w7,w0,w1],[w14,w22,w2,w4,w7,w1],[w14,w43,w2,w4,w7,w0,w1],[w14,w78,w2,w4,w0,w1,w5],[w14,w25,w2,w7,w0,w1],[w14,w25,w2,w3,w10,w0,w1,w5],[w14,w48,w2,w4,w10,w0,w1,w5],[w14,w180,w2,w4,w0,w1,w5],[w14,w114,w2,w4,w3,w0,w1,w5],[w14,w17,w2,w4,w7,w0,w1],[w14,w17,w2,w4,w3,w10,w1,w5],[w14,w33,w2,w4,w7,w0,w1],[w14,w33,w2,w4,w96,w0,w1,w5],[w14,w2,w123,w4,w0,w1,w5],[w14,w2,w68,w4,w0,w1,w5],[w14,w2,w104,w7,w0,w1],[w14,w2,w104,w3,w10,w0,w1,w5],[w14,w2,w4,w187,w0,w1,w5],[w14,w2,w4,w7,w3,w10,w0,w1],[w14,w2,w4,w7,w10,w0,w1],[w14,w2,w4,w7,w0,w29,w1],[w14,w2,w4,w7,w0,w9,w1],[w14,w2,w4,w7,w0,w50,w1],[w14,w2,w4,w7,w0,w1,w172],[w14,w2,w4,w7,w0,w1,w15],[w14,w2,w4,w7,w0,w1,w65],[w14,w2,w4,w7,w0,w1,w45],[w14,w2,w4,w7,w50,w1],[w14,w2,w4,w3,w10,w9,w1,w5],[w14,w2,w4,w3,w10,w45,w5],[w14,w2,w4,w3,w151,w0,w1,w5],[w14,w2,w4,w3,w0,w31,w1,w5],[w14,w2,w4,w3,w0,w27,w1,w5],[w14,w2,w4,w3,w0,w154,w1,w5],[w14,w2,w4,w62,w0,w1],[w14,w2,w4,w83,w0,w1],[w14,w2,w4,w80,w10,w0,w1,w5],[w14,w2,w4,w169,w0,w1,w5],[w14,w2,w4,w128,w0,w1],[w14,w2,w56,w7,w0,w1],[w14,w2,w56,w3,w10,w0,w1,w5],[w14,w2,w6,w7,w0,w1],[w14,w2,w6,w3,w10,w0,w1,w5],[w14,w6,w3,w0,w9,w1,w5],[w14,w6,w3,w0,w1,w15,w5],[w370,w2,w4,w3,w151,w0,w1,w5],[w66,w215,w2,w4,w0,w1,w5],[w66,w26,w2,w4,w0,w1,w5],[w66,w16,w2,w4,w0,w1,w5],[w66,w48,w2,w4,w10,w0,w1,w5],[w66,w2,w4,w7,w10,w0,w1],[w66,w2,w4,w7,w0,w1],[w66,w2,w4,w3,w10,w0,w45,w5],[w66,w2,w4,w3,w0,w27,w1,w5],[w66,w2,w6,w3,w10,w0,w1,w5],[w158,w2,w4,w3,w0,w1,w5],[w210,w90,w2,w4,w3,w0,w1,w5],[w210,w2,w4,w3,w10,w0,w1,w5],[w371,w2,w4,w3,w0,w1,w5],[w211,w2,w4,w7,w3,w0,w1],[w175,w12,w2,w4,w3,w1,w5],[w175,w33,w2,w4,w3,w0,w1,w5],[w175,w2,w4,w3,w10,w1,w5],[w372,w2,w4,w3,w0,w1,w5],[w12,w89,w2,w4,w3,w0,w5],[w12,w22,w2,w4,w7,w3,w0,w1],[w12,w61,w2,w4,w3,w0,w1,w5],[w12,w61,w2,w4,w3,w1,w5],[w12,w16,w2,w4,w7,w0,w1],[w12,w111,w2,w4,w7,w3,w0,w1],[w12,w25,w2,w7,w3,w0,w1],[w12,w25,w2,w3,w10,w0,w5],[w12,w25,w2,w3,w0,w37,w1],[w12,w113,w2,w4,w7,w3,w0,w1],[w12,w2,w4,w40,w3,w0,w1,w5],[w12,w2,w4,w13,w3,w0,w1,w5],[w12,w2,w4,w53,w3,w0,w1,w5],[w12,w2,w4,w8,w3,w0,w5],[w12,w2,w4,w6,w7,w3,w0,w1],[w12,w2,w4,w6,w3,w0,w37,w1],[w12,w2,w4,w79,w7,w3,w0,w1],[w12,w2,w4,w92,w7,w3,w0,w1],[w12,w2,w4,w92,w3,w0,w37,w1],[w12,w2,w4,w92,w3,w0,w1],[w12,w2,w4,w117,w3,w1,w5],[w12,w2,w4,w508,w0,w1,w5],[w12,w2,w4,w30,w7,w0,w1],[w12,w2,w4,w7,w3,w28,w0,w1],[w12,w2,w4,w7,w3,w44,w0,w1],[w12,w2,w4,w7,w3,w118,w0,w1],[w12,w2,w4,w7,w3,w10,w0],[w12,w2,w4,w7,w0,w11,w1],[w12,w2,w4,w3,w82,w0,w1],[w12,w2,w4,w3,w518,w0,w1],[w12,w2,w4,w3,w28,w0,w1],[w12,w2,w4,w3,w62,w0,w1],[w12,w2,w4,w3,w149,w0,w5],[w12,w2,w4,w3,w83,w0,w1],[w12,w2,w4,w3,w169,w1,w5],[w12,w2,w4,w3,w128,w0,w1],[w12,w2,w4,w3,w545,w0,w37],[w12,w2,w4,w3,w10,w0,w37],[w12,w2,w4,w3,w10,w0,w27,w5],[w12,w2,w4,w3,w0,w29,w5],[w12,w2,w4,w3,w0,w335,w1],[w12,w2,w4,w3,w0,w31,w5],[w12,w2,w4,w3,w0,w34,w1],[w12,w2,w4,w3,w0,w131,w1],[w12,w2,w4,w3,w0,w133,w5],[w12,w2,w4,w3,w0,w565,w1],[w12,w2,w4,w3,w0,w19,w5],[w12,w2,w4,w3,w0,w69,w1],[w12,w2,w4,w3,w0,w571,w1],[w12,w2,w4,w3,w18,w1,w5],[w12,w2,w4,w3,w38,w1,w5],[w12,w2,w4,w512,w0,w1,w5],[w12,w2,w482,w3,w0,w1,w5],[w12,w2,w56,w3,w0,w1,w5],[w12,w2,w40,w6,w3,w0,w1,w5],[w12,w2,w13,w6,w3,w0,w1,w5],[w12,w2,w53,w6,w3,w0,w1,w5],[w12,w2,w8,w6,w3,w0,w5],[w12,w2,w6,w7,w3,w0,w1],[w12,w2,w6,w3,w10,w0,w5],[w12,w2,w6,w3,w0,w37,w1],[w12,w284,w4,w3,w0,w1,w5],[w12,w36,w4,w6,w3,w0,w1,w5],[w12,w36,w6,w3,w0,w1,w5],[w12,w6,w3,w0,w9,w1,w5],[w67,w2,w4,w7,w3,w0,w1],[w67,w6,w3,w0,w1,w5],[w254,w2,w4,w7,w3,w0,w1],[w255,w2,w4,w7,w3,w0,w1],[w89,w2,w4,w3,w10,w0,w5],[w89,w2,w4,w3,w0,w5],[w212,w2,w4,w3,w127,w0,w1,w5],[w212,w2,w4,w3,w0,w1,w5],[w376,w2,w4,w3,w0,w1,w5],[w257,w102,w2,w4,w0,w1,w5],[w258,w2,w4,w7,w3,w0,w1],[w377,w2,w4,w3,w83,w0,w1],[w378,w2,w4,w3,w0,w1,w5],[w379,w2,w4,w3,w0,w1,w5],[w381,w2,w4,w7,w3,w0,w1],[w382,w2,w4,w3,w83,w0,w1],[w383,w2,w4,w3,w0,w1,w5],[w384,w2,w4,w3,w0,w1,w5],[w60,w2,w4,w8,w3,w0,w5],[w60,w2,w8,w6,w3,w0,w1,w5],[w60,w2,w8,w6,w3,w0,w5],[w77,w2,w13,w3,w0,w1,w5],[w77,w2,w6,w7,w0,w1],[w77,w2,w6,w3,w10,w0,w1,w5],[w77,w6,w3,w0,w9,w1,w5],[w77,w6,w3,w0,w1,w15,w5],[w215,w2,w4,w3,w0,w27,w1,w5],[w387,w2,w4,w7,w3,w0,w1],[w388,w2,w4,w3,w82,w0,w1],[w390,w2,w4,w3,w62,w0,w1],[w26,w163,w2,w3,w0,w1,w5],[w26,w102,w2,w4,w0,w1,w5],[w26,w2,w185,w4,w0,w1,w5],[w26,w2,w4,w40,w0,w1,w5],[w26,w2,w4,w8,w3,w0,w5],[w26,w2,w4,w232,w0,w1,w5],[w26,w2,w4,w233,w0,w1,w5],[w26,w2,w4,w3,w0,w37,w1],[w26,w2,w4,w3,w0,w27,w1,w5],[w26,w2,w4,w3,w0,w34,w1],[w26,w2,w40,w6,w0,w1,w5],[w26,w2,w8,w6,w3,w0,w1,w5],[w26,w2,w8,w6,w3,w0,w5],[w26,w6,w3,w0,w9,w1,w5],[w26,w6,w3,w0,w1,w15,w5],[w22,w16,w2,w4,w7,w0,w1],[w22,w43,w2,w4,w7,w3,w0,w1],[w22,w25,w2,w7,w3,w0,w1],[w22,w33,w2,w4,w7,w3,w0,w1],[w22,w2,w115,w4,w7,w3,w0,w1],[w22,w2,w4,w30,w7,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 754) (nx := stop_x_6) (decHints stop_P 6785 [0x69d1f962cb662cb2,0x66a65b960e1b6922,0x6abc60b0b60e360b,0x60ebc62bc2aa6a0e,0xe1b66226933f962,0x60e360b66a682f66,0xa6a0e6a2e6bc0b0b,0xe0b0e39e0b18fe3a,0xb2a8b8b1ea51faa1,0x669292a8b8ba8b28,0xaa0e6a60ea1b91b9,0xb338b30b0b2ea51f,0x30b330bde30b5e30,0xb0e3be0b0e343f6e,0xa0e8b0ea61faa1e0,0xfa8ba8b8b28b2a8b,0x1ba1ba6692928b92,0x2ea61faa0e6a60ea,0x27c220b338b30b0b,0xc697c697c97c00fe,0x2f63e395b995b997,0x343f3c1f99ac6ac9,0xb11e3d6f4e30e21e,0xcb1141e18c00e16,0x100882e16b10b0b0,0x1063df011cb0e16b,0x5511c13dfa116d01,0x2dfc80df16b140e1,0xf16b11a10e08b15e,0x8b8b1180e1cbc80d,0xf6b6b9dab7b17718,0x15aa506bad0c5fd2,0xdf7b446b6b16b6b,0xad7bfcfc6b9d33a6,0xdffc443e6b7bad6b,0xaf437b8a0df5bd51,0xe31e453f6b440e3c,0x3281df4344336b41,0xb44e30e4ab336b34,0x330e1ee1df0e3446,0x36bab33441e38311,0x422114611466b6b3,0x7766004644642b64,0xdf390df611449d6,0x9d6b6b6449d1e639,0x16b6b15aa506b8b0,0xb7b443e2df9d6b88,0xe6b9d1e6b7b6b8b8,0x662b68b8b84489d0,0x6b66bc66b0e64477,0xb0b5069c06b622cb,0x6166b0e160e76150,0xd66330e69c9c6446,0x506b8b084466b669,0x6b6b188177150b0b,0xb6b7b6b8b8b7b441,0xb6b84486b6b339d6,0x155161b1b506dc06,0x6490df616cc14466,0xdf7b68a0df1e6c0f,0x41447b6b0f446a60,0x438f44e61df961df,0x454bb52b42b46af8,0x4e1f25f4407f35f4,0xb444b80e42b2b80e,0xc4c480e44a2df44d,0x2e4e1ffb44b4b444,0x4ab40b4044b0fb88,0xdf844cfb4713df1e,0xe4e1ffb44b4bd03,0xb2df4540b5042b08,0xe417747114df2df5,0xe480e4fb2b2b80,0xdf4881e150b0b51e,0x1000e186d6b84813,0xbf1df4011816b81e,0xdb1df80e040552e0,0x1e040e09010411e0,0xd13df46b3828b5b6,0xc900f03df3828b0c,0x90ed4b0e020f9007,0x4e3df3e3df00e200,0x3e95e3df0e030e0,0x4e090e02c95e090e,0xe069feb033010101,0x101010b44eb4042,0xfe14ad463f00f1f4,0x4a1e15e01e13e001,0x4a2f5e10ba0ba0b4,0x540e14594822b4ad,0x40e3418220e41771,0x1e494b40e97c9911,0xb2df41540b53443b,0x331770e1444f2df1,0xab40b43433442e34,0x33c03df343e31441,0x3311e24494243344,0x3df343422e03df34,0x343e31441940b486,0x940b4963df30e40e,0x33e03df343e31441,0x33240e20e4912244,0x92b01e934963df34,0xe3df091e30293e20,0xe29332232b22e92,0xb1e0073df0fb039,0xb11000e16e31e11e,0x1541b52772113136,0x40e34180e4114774,0x2fb81e4fb44b4b11,0x20e41771541b5277,0xb4b02fdb4b133182,0xb98244fb4fb4b944,0x665b980e28922895,0xb0b80e380b30f2e8,0x68863d0c1e80c3d0,0x45240e542887b0e8,0x34160e41771540e2,0xb7b83e44b4b1140e,0x3f4bc3f0b366c625,0xd45fb4fb2f4b23fb,0x223f9b60df9a3f2d,0xeca733df3d79f662,0xe323f0b30f93faec,0xc23f37f0b0b27f0,0x93f63ddd23f89f0c,0x1f7b83f23f7b673f,0x55b94b223f17f3d7,0x4b4b05506c4b224b,0xdb4b004b0e34b066,0x2b3d3d0e4bdd4b4b,0xe04505507b7b662b,0x17747114140b1540,0xb442b42b0b8330e4,0xe64aa2e40b40b40,0x4b1b1b4b621b1b4b,0x64b66ecf64b0b0b6,0x1b1b664b81f6612f,0x2b0b0b2b2b4b0e6,0xb0b00b2b0552b2b0,0xb0b03c52b500a00,0x2b2b0e0b2b7b332b,0xb0b2b99f2b2ba9f,0xea2ba0b0ba3e0b2b,0x92269904b60662b1,0x2f6603306224b596,0xb2e6ecf4b67c6991,0xb64b64b62b2b64b4,0xf4b4bdd4b4b64b64,0x22dd9905d5d06c81,0xdd224b2ecfdd4bdd,0xcdb1efd9981f0330,0xb3b4b4b03f99f1c1,0x4b64b7c12f64b4b3,0x4b64b64b269924b6,0xd3f992b97c064b60,0x93b97c7c90e7c0e9,0xbac2bac2b992b93b,0xbd80df5c2ba9f3b2,0x9031df3b9dd967f2,0x3b5c5c3b9d80df5c,0x21771560e2652552,0xd613316226246244,0xb67b6dd0e60e0dfd,0x6625569220e603f7,0x2624b621b1b20550,0xfdddd0e6dd033062,0x7b66e3fdd1e6131d,0xe32e47446603f7b6,0x42b0d5f8464f0e40,0x44c2ff3f41bb4a40,0xe180e42b2b80e411,0x1d2df11ccf3e13d,0x8a44a1e15e01e13e,0x444b44fc485e18aa,0x80e44a2df4455445,0xb1141144b4b44fb4,0x2b08fb4fb413133f,0x4404f441bb40b404,0xe180e42b2b80e411,0xa1e15e01e13e001f,0xc485e10ba0b80b44,0x8c00e1602df6b14f,0x110b1dfcb142e1,0x140b1e02e1410b0b,0x1902df416b440e14,0xdfa1130118e1df01,0x1331140e155114e1,0xe01144140e1df81,0x11163df01141e1a1,0x15511f13dfa116d0,0x1ce2df8b1134140e,0xa1a0010e04d2df81,0xb411ae0df4140e14,0xf16bbd51df2414f6,0xe4334474717141d2,0x4154a5042b0d5f82,0xe41144c41df641df,0x4f44bb2b42b2b6b0,0xe52e04cf50fc0e42,0xcf0e05050e052e00,0xf515101ef1df5105,0xe150e155000e1f0,0x6cf11002df0e1500,0xe9f1bf1302df1f0f,0x5151402df4122f0,0x6011000e140e1460,0x6502bf60e0502df,0x1e060e06600e41df,0xdf6b10066022f065,0x51e06bf16b4e1702,0xc9f6bfc6b0e145aa,0x191f4111ea2e0100,0x124f6b75f6b1b9f1,0x11ea1e000fe15bf1,0xe034f6b77f6b191f,0x7e11ea1e11e01e13,0x1f1df80e182e133,0x16b446b1fc5aa51e,0x716b6b11fc0e1001,0xf511402df6110101,0x2df16cf171ef1d,0xe011003e146001e1,0xe0a0a52df2e0502f,0x5eb52b50e0970df0,0xe2f04fe0a60df5ad,0x2df5b162df2bad2b,0x7f8b224be2f8b2f5,0x6610100774e04b09,0x68b00a2b1e0a6011,0x2b2e06d2b06b2c9,0x10015aa504f62df,0xb0042e02b6b2b6b0,0xb04b08b2b6b006b2,0xaa50fc8083e01016,0xbad4ad4ad6b10015,0x90dfad00fc4e0ad6,0x60e1282df610900b,0x74e02e160e1663e0,0xe9f60e0e41df6070,0x1102e1001e1660e0,0x3e0482df2e155e1a,0xa5450e1a115e01e1,0xa60df444f7e1a5a5,0x170f50e1444f7d64,0x60e152e155771e05,0x4871719dab7b11db,0xe2df6bd9f3344f7b,0x6b0a7f0e2f7b1e83,0x6b17b6ba5a56b85f,0x46b54ffc0e44e6b1,0xfa11023dfa110101,0xfc0e1fc182e1482d,0x6b5e10ea5a55e011,0x10144e0114476b7,0x42e0b7f7b0ec2df0,0x1010100a545eb440,0xc495f485f0087f40,0x1741140e16d1e14f,0x1a5e010e00d2df1e,0x191f42e1a545a44a,0x146b46b46b46b114,0xd2dffc1fc0e18b2e,0xb445e1a5a5aa5e01,0x1fc08b4e01176b76,0xf1c05d2dffc01010,0xa51c1cfc0fc2e0f9,0x46b46b010100a5,0xdffc0e18b0e131e1,0xe07d2dffc3e12d2,0xb9f0e1a5a51a1e01,0x46b40e6bfc1fc0e1,0x3d2dffc2e4334411,0x4040e2b74717141,0x4a54970df45eb42b,0xfc4141df14175f4a,0xe008fe146b1e454f,0xe1a115e00e10113,0x6b1e191f112ea44a,0xf2c85fc7f28b46b4,0xb4b448b3e44be80d,0x4454f6b2e4644b44,0xf6b8b5b6fbfb465f,0x95f82218b10c123d,0x7f251df21919dc29,0xd9f267d223dfa7f9,0x1e13e01e17de141,0x7e1656565451e15e,0xe13e01e17de14646,0x1a5a5a5451e15e01,0x70e46b8b46b46b5e,0x177641146642b62e,0x13e01e17de146461,0x656565451e15e01e,0xe1a2e101146465e1,0xe0023df2e1470df5,0x2ea44a1e15e01e13,0x223df5b47b47b7e1,0xc5e0c33dfa8e047b,0xf5e0a00653df2e03,0xe09ea4e0f9f2e0b7,0xbd33df62b7b2b7b7,0x4b7bc7f0251df8,0xb0e0e93dfac007c9,0x1e0dd3df22020924,0xe0acac5ac4bac06,0xbc7f1e0b7f004b06,0xfd9004b02c4b004,0x2208b0e0f93df1c0,0xe1c01c1e02c2202c,0xb00f9f0022f0e052,0x2df686b6171e04b4,0x2e6a1e6a5f1af680,0x60017610c6116618,0x1281000e16186116,0xe180e11e6000e,0xb8788330d7f86172,0xba8802af0bb7b886,0xb886b886b816b187,0x1d2df5e17de10e86,0x81ea1e15e01e13e0,0xb64286bfc87e18aa,0xd7fb5f2171290af6,0x927b600b5f52af81,0x2112122151b1b529,0x62c8bb2c13311221,0x5b04488c5f6b81e,0xb65bf0df48251b1b,0x44263df94242c8b5,0xe41771540e14522,0x3e44b4b1140e3416,0x1540e145042b07b8,0xb0b8330e41771155,0xb440b0b40b0e42b2,0x747b4a44e51df440,0x1b44b44220e470e2,0xb0b0b0e46477441b,0xb64092247b8444b4,0x1b4b6bb624241e63,0x29920b0b4488771b,0x6224277217715115,0x3e2880e68bb61331,0xf342e3221e45b464,0x345b422331e2281d,0xf3440f1116f7cf0e,0xc4b1df86214c0d24,0xc22118816611668b,0x1447746b0e8660cb,0xd1df4154a5033071,0x343309f1443e1dfe,0x4380e30e438f440e,0xc42df14e42df10e3,0x33052b3b5ab511,0x2b2be52df852df2b,0x2b330552b5002b00,0x332b2b33abab3ab3,0x5b3264b32e20e32b,0xab4b3b4b332232b,0xb34b3e304b2b0033,0xc0e34b2b2babab3a,0x1462df14b62df130,0x514782df13b80df1,0xcc1d1b4b28f21cc1,0x326161df44b25b0b,0x82df2d61b4b4b08f,0xb0e1b892e282262b,0x21e8660e1b885b95,0xb0e25b220b382e32,0x3df38383368863d5,0x2df40b450b0b5046,0x428fab500692dfa8,0xab0b0b4b0563df38,0xf38ab33b82df40b4,0xfbd4f11b92df4b2d,0x25f14e92df15b2df,0xc11ffb1cf2dffbfb,0x40b4042b06b8fb44,0x114df2dfe92df4bb,0xb2b2b80e41e1f0e4,0xe462b481e480e4f,0x2b3a2df6b0e46477,0xb4044b06b844222b,0x4cc160e41441db41,0x3307b880e44b4b1,0xdf811774711458a5,0x383311880b2dfda2,0x83348464f483383e,0x5ff3fe92df440e38,0xdf0663df43fb6b13,0x4cb2df0fcf117f2,0x5119f2df50b38e5f,0x6b445afdb2df40b4,0xb2b331331e4bf2df,0xa5042b0334484332,0x44913df2c2df4154,0x47747110e4f92df1,0x483e4ec0df2b2b84,0x1540b50330446af8,0x4003df230df41177,0xe3438342e3433114,0x47114540b5042b00,0x41144e4fe4f41177,0x3434bb2b42b2b80e,0x42b42b481e4844fb,0x7f0e4c2f44bb4bb,0xf2df80e41e92df44,0x480e433e4f32b2bb,0x771540b5042b081e,0xb60e411448c8c411,0x4550e2484e4332b2,0x2004302240e74477,0xf3403348440e341e,0x771540b50033763d,0x331144603df5c411,0x40e3438443341e34,0xb0e460e47741b2b,0xb06b8221e42b2b0b,0xcc411771541b5042,0x332b2b60e41144cc,0xb4e3110b0b0082e4,0x1330e47b3e3880c7,0x623833444b4b1e3,0x420e1244114414a0,0xd5ffb44b4b444c4c,0xb4044b06b8824244,0x434c31441441db40,0x6b882e44b4b84113,0x332211e244940e24,0x331e23422c03df34,0x40b40033863df340,0xe34112e313314419,0x3df34036b0e32e40,0x31441940b4003396,0xe30e40e34112e313,0x11b23e41b44b4380,0x1e45b4b44abab424,0x1b4044b06b85b242,0x3ab31ab441441ab4,0xb882e44b4b641134,0x71720e47745544b6,0x44b4bd03dffb0e42,0xb06b88242446affb,0x31441771540b5044,0x3444b4b8411343fb,0xb5044b06b880e43,0x1343fb3144177154,0x6b880e4334b4b841,0x41722747744db4b4,0x44b4b713dffb0e48,0xfb82420e438ffb0e,0x411220e14414a44b,0x64ffb44b4b114418,0x54b44b4fb82420e4,0x61e477455441b1b4,0xb884e44b4b0b4cc4,0x1441db41b4044b07,0x4b1144cccc4160e4,0xb4044b07b882e44b,0xcc4160e41551db51,0xf3e4db4b4b1144cc,0x3df00a63df7b7bb0,0xdf7af0cc03c04b82,0xb0bcc1b4b1d3bb63,0xf3264af2b671df25,0x1b6cc63df48f4b18,0x65b2933df2d64b4b,0xd63df29af2171df2,0xd3d660e1b3d3d1e2,0x33df3d171df0e1b3,0x71df2e322aececa7,0x58f5b22771df0b33,0xf336e7f471df60e2,0x32b038af3d48f3f7,0xf0b0b2b0033e63df,0x53df553df2b0833d,0xc52b5002b002b2bb,0x2b3e5fab332b3303,0x2b0e38af2b7af0e3,0xe26624b0e32b332b,0x232b662626624b32,0x33f63df34b0332,0x4b2b0933df0b0b4b,0xf0e34bab334b3e30,0x7b0e34b2b2b3371d,0xe4144194a404903,0x44b4b11444c4c418,0x94bdc92fb882e4fb,0xb0e2845b563df344,0x2b4b2b4bc63df994,0xf63df34b2e324b22,0x4b32b29af1e25b5b,0xb0d93df994b230e2,0x4b1e30267e204b2,0x5b5b4b671dfcd3df,0xe262232b4b2b258f,0x3302334b1e24b330,0x14146b2df1540b50,0xfab33000e3177471,0xcf4b1e3443e3e71d,0x4b76fbaf4b6a0dfe,0xb68f1e36e22b4b2b,0xf4b4baaf6a0df2b2,0x1e31e2d71df26a0d,0x71df31e22b4b4b2b,0x3301e21e33e21e3e,0x47114140b1540b50,0x330b40e3550e3177,0xb503301e3a2e40b,0x44df2df5b2df4154,0x40e11e3177471141,0x71df443340eab4e3,0x2e6be20e34330e4f,0xe32236b65f640af4,0x4351df5b665b1e21,0xfe21e31e2081df4,0x1e41e364466445b0,0x6da0df6745e3caf3,0x177121b1b2299268,0xdff0f61331722766,0xb6869d6b9d1e6381,0x271771541b524926,0x2b2b1140e3416472,0x909d72df096b83e4,0x2e07001109199009,0x6b102b50b0b506b,0x86b0e36b80011007,0x6b09c02b3e09b2df,0xe0873df06b0daf00,0x41e1716b150b0b51,0x3df86b0e36b80e1,0x114116b1100e1002,0x100151b1b50915c,0x23e0100177922970,0x700100151b1b5200,0x66001001776224,0x350b0b508008446,0x6b841c2df4881001,0x803008033e07b2df,0x150b0b51e0f73df0,0x6b84303df488131e,0x31181e10011103df,0x71221541b5043811,0x1100304100774224,0x1221541b520021e0,0x1003041007742247,0x95b9820080e41e01,0x61e85b980e289228,0xb80e380b68192df,0xfa4e8a0c1e80ca0b,0xb3a80f025b88981d,0xa5f90dff81df2b50,0x9ec278f960dfa21f,0xfaecaa22ec9b60df,0x6ecc43df6aec323d,0xffaf0b0ba0e3ec0b,0x90dfe81dfa0cf90d,0xa21faaecaa960dff,0x2b0eab81df0eaeaf,0xa4b4ba1b1b04b0a0,0x91df56b0baa0ba2b,0xb0bf1e2ba2b52b52,0x6aa21f1b1b0a2b02,0xa00e0ba88f0ba6aa,0xa3c5aa50ba0b1e05,0xb00b000e5aa5a3c5,0x3b02b3b0f5f2b000,0xb0b03b3b0591df,0xb00b07e0b88f0b,0x5a52b7b2b7b0b00b,0x99007b0691df7b36,0x222b2b992b64b4b6,0x7d3df02b0e32b0ac,0xb552b50e2b7c0990,0xf5f3b0e2b667c7c2,0x2b960df2b1e02b2b,0x5d1c5d1c5d99002b,0xe31c01c225d1c22,0xc0bf09908d3df01c,0x1df3b1c5d1c550e1,0xdc29002b2b3b1c59,0xf72df806ff2df309,0x80e0b850088173df,0x6b81180e7816b855,0x886b1e86bbb7b88,0xb0b51e0273df06b,0x6b80e141e1716b15,0x101001f2df86b0e3,0x373df0801cb1142e,0x181e15581e0b51e0,0x112a2df6848c486,0x1b4641180e180e10,0xe344cb222e4242b2,0xaa3e46462b0b0b40,0x160e16600282df16,0x570f15001100172e,0xe1711000e150e15,0xe150e170f10e500,0x1b1b92992141e100,0x60e360b668686869,0x868668688bb60b0b,0x20e10e6008868668,0xa000e171e00e1612,0xe14c1220e110fa,0xe14a40b41e014110,0x1410083341e13141,0xef2df3022729841e,0x3141e14940b41e06,0x141006f2df3341e1,0x600473df066b41e,0x651e060e01b1b70f,0xf116606500b91df0,0x23df5353df52573d,0xbf050b3843df2266,0x62bc09c62b0d0df3,0x443df62269673df9,0x66a661b1b6523df6,0xc91df0b0b60e360b,0x1df6bc0e6bb0d0df,0x96aa6a3e6a21f6a9,0x3d3df2262e04b669,0x51e65d3df060e360,0x62b002b2b6060665,0xdf995d2b2bbc2b00,0xebc22bc008b5da83,0x9c04d3dfbc5d0e20,0xb91df6d3df05d0e3,0x22f05d055bc3bf5d,0xf7002b2b9c5dbcbc,0x1df07740f0e33a1d,0xf811445aa50daf7d,0x46f8f91df0e30a1d,0xa1df9a1df40f0ecb,0xbf1a1df1140f40fd,0x338cbcb41412b2b4,0x7a1df40f1cb83184,0x2b1e053b3b50e16b,0x33bb3e0505a1df00,0xb2e03b3b03b00bbb,0xf1e05a1df009c002,0xb009c19c0883384b,0xc18c7b0082df2b06,0x2df17bf15aa52e08,0x83380e106f1e14e,0x11ca1df118c11010,0x11cb0e106f140f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w22,w2,w4,w7,w3,w94,w0,w1],[w22,w2,w4,w7,w3,w0,w9,w1],[w22,w2,w4,w7,w3,w0,w1,w206],[w22,w2,w4,w7,w3,w0,w1,w15],[w22,w2,w4,w7,w3,w0,w1,w65],[w22,w2,w4,w7,w3,w0,w1,w45],[w22,w2,w4,w7,w0,w11,w1],[w22,w2,w4,w3,w0,w50,w1],[w22,w2,w4,w3,w0,w1,w65],[w22,w2,w6,w7,w3,w0,w1],[w393,w2,w4,w3,w0,w1,w5],[w394,w2,w4,w3,w0,w1,w5],[w61,w25,w2,w3,w0,w1,w5],[w61,w17,w2,w4,w3,w1,w5],[w61,w2,w226,w4,w3,w0,w1,w5],[w61,w2,w4,w30,w7,w0,w1],[w61,w2,w4,w7,w3,w0,w1],[w61,w2,w4,w3,w64,w0,w1,w5],[w61,w2,w4,w3,w10,w1,w5],[w61,w2,w4,w3,w0,w9,w1,w5],[w61,w2,w4,w3,w0,w38,w1,w5],[w61,w2,w4,w3,w0,w1,w5],[w61,w2,w4,w3,w9,w1,w5],[w61,w2,w6,w3,w0,w1,w5],[w216,w2,w4,w7,w3,w0,w1],[w262,w2,w4,w3,w0,w27,w1,w5],[w84,w2,w4,w30,w0,w9,w1,w5],[w84,w2,w4,w3,w0,w34,w1],[w84,w6,w3,w0,w9,w1,w5],[w21,w2,w4,w7,w3,w0,w9,w1],[w21,w2,w4,w7,w3,w0,w1],[w21,w2,w4,w3,w0,w9,w1],[w21,w2,w4,w3,w0,w1],[w160,w2,w4,w3,w0,w9,w1,w5],[w160,w2,w4,w3,w0,w1,w5],[w399,w2,w4,w0,w9,w1,w5],[w16,w111,w2,w4,w7,w0,w1],[w16,w51,w2,w4,w7,w0,w1],[w16,w25,w2,w7,w0,w1],[w16,w113,w2,w4,w7,w0,w1],[w16,w17,w2,w4,w7,w0,w1],[w16,w2,w4,w13,w3,w0,w1,w5],[w16,w2,w4,w8,w3,w0,w5],[w16,w2,w4,w6,w7,w0,w1],[w16,w2,w4,w79,w7,w0,w1],[w16,w2,w4,w168,w0,w1,w5],[w16,w2,w4,w93,w0,w1,w5],[w16,w2,w4,w195,w7,w0,w1],[w16,w2,w4,w7,w44,w0,w1],[w16,w2,w4,w7,w118,w0,w1],[w16,w2,w4,w7,w10,w0,w1],[w16,w2,w4,w7,w0,w9,w1],[w16,w2,w4,w7,w0,w57,w1],[w16,w2,w4,w7,w0,w50,w1],[w16,w2,w4,w3,w0,w37,w1],[w16,w2,w4,w3,w0,w31,w5],[w16,w2,w4,w3,w0,w34,w1],[w16,w2,w13,w6,w3,w0,w1,w5],[w16,w2,w8,w6,w3,w0,w5],[w16,w2,w6,w7,w0,w1],[w16,w6,w3,w0,w9,w1,w5],[w43,w25,w2,w7,w3,w0,w1],[w43,w17,w2,w4,w7,w3,w0,w1],[w43,w2,w91,w4,w7,w3,w0,w1],[w43,w2,w4,w116,w7,w3,w0,w1],[w43,w2,w4,w30,w7,w0],[w43,w2,w4,w30,w7,w0,w1],[w43,w2,w4,w7,w3,w10,w0],[w43,w2,w4,w7,w3,w0,w106,w1],[w43,w2,w4,w7,w3,w0,w9,w1],[w43,w2,w4,w7,w3,w0,w50,w1],[w43,w2,w4,w7,w0,w11,w1],[w43,w2,w6,w7,w3,w0,w1],[w110,w2,w4,w7,w3,w0,w1],[w161,w2,w4,w7,w3,w0,w1],[w402,w2,w4,w3,w0,w1,w5],[w404,w2,w4,w3,w0,w1,w5],[w78,w2,w4,w20,w0,w1,w5],[w78,w2,w4,w0,w1,w5],[w100,w25,w2,w3,w0,w1,w5],[w100,w2,w4,w307,w3,w0,w1],[w100,w2,w4,w7,w3,w0,w1],[w100,w2,w4,w3,w10,w0,w5],[w100,w2,w4,w3,w0,w1,w5],[w100,w2,w6,w3,w0,w1,w5],[w407,w2,w4,w7,w3,w0,w1],[w263,w2,w4,w3,w0,w1,w5],[w409,w2,w4,w3,w0,w1,w5],[w46,w2,w4,w13,w0,w1,w5],[w46,w2,w4,w0,w1,w5],[w46,w2,w13,w6,w0,w1,w5],[w46,w2,w6,w0,w1,w5],[w218,w2,w81,w4,w3,w0,w1,w5],[w218,w2,w4,w3,w148,w0,w1,w5],[w52,w2,w4,w8,w3,w0,w1,w5],[w52,w2,w4,w8,w3,w0,w5],[w52,w2,w4,w3,w0,w1,w5],[w52,w2,w8,w6,w3,w0,w1,w5],[w52,w2,w8,w6,w3,w0,w5],[w52,w2,w6,w3,w0,w1,w5],[w32,w2,w4,w8,w3,w0],[w32,w2,w4,w8,w3,w0,w1],[w32,w2,w4,w3,w0,w1],[w32,w2,w8,w6,w3,w0],[w32,w2,w8,w6,w3,w0,w1],[w32,w2,w6,w3,w0,w1],[w72,w2,w4,w13,w3,w0,w1,w5],[w72,w2,w4,w3,w0,w1,w5],[w72,w2,w13,w6,w3,w0,w1,w5],[w72,w2,w6,w3,w0,w1,w5],[w39,w2,w4,w13,w3,w0,w1],[w39,w2,w4,w3,w0,w1],[w39,w2,w13,w6,w3,w0,w1],[w39,w2,w6,w3,w0,w1],[w219,w2,w4,w3,w0,w1,w5],[w219,w2,w6,w3,w0,w1,w5],[w121,w2,w4,w3,w0,w1,w5],[w121,w2,w6,w3,w0,w1,w5],[w425,w2,w4,w3,w0,w1,w5],[w111,w2,w4,w7,w0,w11,w1],[w111,w2,w4,w3,w0,w50,w1],[w426,w2,w4,w3,w0,w1],[w428,w2,w4,w3,w0,w1,w5],[w430,w2,w4,w3,w0,w1],[w51,w2,w81,w4,w3,w0,w1,w5],[w51,w2,w4,w117,w3,w1,w5],[w51,w2,w4,w7,w0,w11,w1],[w51,w2,w4,w3,w64,w0,w1,w5],[w51,w2,w4,w3,w149,w0,w1,w5],[w51,w2,w4,w3,w0,w31,w1,w5],[w51,w2,w4,w3,w0,w19,w1,w5],[w51,w2,w4,w3,w18,w1,w5],[w271,w2,w4,w146,w3,w0,w1],[w271,w2,w4,w3,w0,w1],[w141,w2,w3,w0,w18,w1,w5],[w272,w2,w4,w3,w0,w31,w1,w5],[w90,w2,w4,w7,w0,w11,w1],[w90,w2,w4,w3,w64,w0,w5],[w163,w2,w7,w3,w0,w1],[w163,w2,w3,w0,w11,w1,w5],[w273,w2,w4,w3,w0,w1,w5],[w274,w2,w4,w3,w0,w1,w5],[w25,w2,w20,w3,w10,w0,w1,w5],[w25,w2,w20,w0,w11,w1,w5],[w25,w2,w117,w3,w0,w1,w5],[w25,w2,w30,w7,w0,w1],[w25,w2,w7,w3,w10,w0,w1],[w25,w2,w7,w3,w0,w50,w1],[w25,w2,w7,w0,w11,w1],[w25,w2,w3,w82,w0,w1],[w25,w2,w3,w64,w0,w1,w5],[w25,w2,w3,w62,w0,w1],[w25,w2,w3,w0,w37,w1],[w25,w2,w3,w0,w29,w1,w5],[w25,w2,w3,w0,w18,w1,w5],[w25,w2,w3,w0,w19,w1,w5],[w25,w2,w3,w0,w38,w1,w5],[w25,w2,w3,w0,w69,w1],[w25,w144,w3,w0,w1,w5],[w275,w2,w3,w0,w1,w5],[w434,w2,w4,w3,w0,w1,w5],[w276,w2,w3,w0,w1,w5],[w142,w2,w4,w148,w0,w1,w5],[w142,w2,w4,w0,w11,w1,w5],[w435,w2,w4,w3,w0,w1,w5],[w436,w2,w4,w3,w0,w1,w5],[w113,w2,w4,w7,w0,w11,w1],[w113,w2,w4,w3,w0,w50,w1],[w48,w178,w2,w4,w3,w0,w1,w5],[w48,w2,w4,w7,w3,w10,w0,w1],[w48,w2,w4,w3,w0,w243,w1,w5],[w48,w2,w4,w10,w0,w97,w1,w5],[w48,w2,w4,w10,w0,w11,w1,w5],[w48,w4,w3,w10,w0,w27,w1,w5],[w48,w4,w3,w0,w27,w1,w5],[w277,w2,w167,w4,w3,w0,w1],[w277,w2,w4,w3,w0,w1],[w438,w2,w4,w3,w0,w1,w5],[w178,w2,w123,w4,w3,w0,w1,w5],[w178,w2,w4,w3,w0,w1,w5],[w440,w2,w4,w3,w0,w1,w5],[w179,w2,w123,w4,w3,w0,w1],[w179,w2,w4,w3,w0,w1],[w441,w2,w4,w3,w0,w1,w5],[w442,w2,w4,w3,w0,w1,w5],[w180,w2,w4,w3,w10,w0,w1,w5],[w114,w102,w2,w4,w3,w0,w1,w5],[w114,w2,w81,w4,w3,w0,w5],[w114,w2,w4,w7,w3,w0,w1],[w114,w4,w3,w0,w27,w1,w5],[w443,w4,w3,w0,w34,w9,w1],[w17,w220,w2,w4,w3,w0,w1],[w17,w181,w2,w4,w3,w0,w1,w5],[w17,w102,w2,w4,w7,w0,w1],[w17,w2,w4,w146,w3,w0,w1,w5],[w17,w2,w4,w292,w3,w0,w1,w5],[w17,w2,w4,w303,w3,w0,w1,w5],[w17,w2,w4,w303,w3,w0,w5],[w17,w2,w4,w30,w7,w0,w1],[w17,w2,w4,w7,w148,w0,w1],[w17,w2,w4,w7,w0,w11,w1],[w17,w2,w4,w3,w82,w0,w1],[w17,w2,w4,w3,w64,w0,w1,w5],[w17,w2,w4,w3,w62,w0,w1],[w17,w2,w4,w3,w320,w0,w1,w5],[w17,w2,w4,w3,w522,w0,w1],[w17,w2,w4,w3,w325,w0,w1,w5],[w17,w2,w4,w3,w325,w0,w5],[w17,w2,w4,w3,w532,w0,w1],[w17,w2,w4,w3,w127,w0,w1,w5],[w17,w2,w4,w3,w128,w0,w1],[w17,w2,w4,w3,w0,w37,w1],[w17,w2,w4,w3,w0,w29,w1,w5],[w17,w2,w4,w3,w0,w133,w1,w5],[w17,w2,w4,w3,w0,w19,w1,w5],[w17,w2,w4,w3,w0,w69,w1],[w17,w2,w4,w3,w38,w1,w5],[w17,w2,w56,w3,w0,w1,w5],[w17,w2,w499,w3,w0,w1,w5],[w17,w68,w4,w3,w0,w1,w5],[w17,w287,w4,w3,w0,w1,w5],[w17,w227,w4,w3,w0,w1,w5],[w17,w4,w30,w3,w0,w9,w1,w5],[w17,w4,w7,w3,w44,w0,w1],[w17,w4,w7,w3,w0,w9,w1],[w17,w4,w3,w95,w0,w1,w5],[w17,w4,w3,w239,w0,w1,w5],[w17,w4,w3,w0,w31,w9,w1,w5],[w17,w4,w3,w0,w27,w1,w5],[w17,w4,w3,w0,w34,w9,w1],[w220,w2,w81,w4,w3,w0,w1],[w220,w2,w4,w3,w0,w1],[w445,w2,w4,w3,w0,w1,w5],[w279,w2,w4,w3,w0,w1,w5],[w446,w2,w4,w3,w0,w1,w5],[w447,w2,w4,w3,w0,w1,w5],[w122,w33,w4,w3,w0,w1,w5],[w122,w2,w4,w3,w10,w0,w1,w5],[w122,w4,w3,w80,w0,w1,w5],[w122,w4,w3,w0,w9,w1,w5],[w448,w2,w4,w3,w0,w1,w5],[w449,w2,w4,w3,w10,w0,w1,w5],[w450,w2,w4,w3,w0,w1,w5],[w451,w2,w4,w7,w3,w0,w1],[w165,w2,w4,w3,w10,w0,w1,w5],[w165,w4,w3,w0,w9,w1,w5],[w33,w2,w4,w20,w0,w11,w1,w5],[w33,w2,w4,w7,w3,w0,w50,w1],[w33,w2,w4,w7,w0,w11,w1],[w33,w2,w4,w3,w62,w0,w1],[w33,w2,w4,w3,w169,w0,w1,w5],[w33,w2,w4,w3,w128,w0,w1],[w33,w2,w4,w3,w0,w19,w5],[w33,w2,w4,w3,w0,w69,w1],[w33,w2,w56,w3,w0,w1,w5],[w33,w4,w7,w3,w44,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 754) (nx := stop_x_6) (decHints stop_P 6736 [0xdf116f6b83f80df8,0x4f91df34f40f1ea1,0x836b38b08c107b00,0xdf77f14cb0b2a0df,0x8b0773df40f10a1,0xf12b1df3b2df336b,0x2df318b40f102a1d,0xf4e1cb5b2df3382b,0x4b2df34f71df6b40,0xf175f1440b2a0df,0x445aa506b082df04,0x5a1df7b86b8b82e1,0x98f40f6b41412b2b,0xb2b2b40f84f0e16b,0xb2b2e16d16b410b0,0x6f414191f4141002,0x10b0b9c9c6b41140,0xa1dfcb81131cb98f,0x9cdf2dfcb16f488e,0x1cb1b9f198f1009c,0xcb6b6bcb18ccb1cb,0x973df07b011cb44,0x3c07b002b1e0b1e,0xe00b0453df337b3e,0xb002b1df07b8c1,0xb009c002b0e00e0b,0x1b720021a1df1e07,0x1001e172273e171b,0x73e151b1b520023e,0x3b3b53e1001e1722,0x522500200220025,0xc4e09cf0ff0f061e,0x206212121000c0,0x92e01180e6116606,0x126f5aa51e010662,0x1aa1e073373e1ccf,0x881e19d1e126f0e,0x1716b2e150b0b51e,0x6b4e1aa1e073373e,0x121681672889d1e1,0x610e6bc0c6622612,0x14c1606011868861,0x151b1b52002126f1,0xe1661e01e172273e,0xe08bf62e02211861,0xc110880011660060,0xb62200a73df06219,0x3c22500200261b1,0x1e60bc008bf6062e,0x150b0b53e0bc61e0,0x1e083383e1716b2e,0xe16b0e1cb2e10b0b,0x2df319dc29889bf1,0x4abf01979bb1df5f,0x4940b410019c004,0xf334110030411001,0xf1f2e0442e03f2d,0x22699983df992b4,0xe32b00d3df222b0e,0xdf2ba8f1d3df02b0,0xbc1f0c1df552bfb1,0x5c1e2babf90904b4,0xc9c0e2bbc2b1e08c,0x1040fb6bec1df18,0x110010450b0b510,0xe0fc1df3b0833810,0x409c0e03b3b06b4,0x8c1df4c1df09c08c,0x1dfeb2b11e0bbf00,0xb8f42b40402b2b0d,0x4c8f4040443b44eb,0xb08c8c049c4d8f00,0x48c104410eb3b3be,0x9c1df9c9c9b1df00,0x8c0e8fdc1df8c3b0,0xb8f2b048c2e08c3b,0x3b44eb04409c09c0,0xcc1df403beb3beb,0x3c1df404cbf0487f,0xf3d1df12049c4dbf,0x151b1b510019c0f8,0x100172271221100,0x7e0f8f0e04d1dfac,0xe40e97c990e4747,0xb41b545454494b49,0xb448f0df4843b441,0x15ab154cc3b440b0,0x510100e15a42dfab,0x81318d1df140e1,0xfa571ab1eb151101,0xdfeb5a1e5757552d,0xa1540aeb0a0e5052,0xe5455a5a8338551a,0x35505501e5ababa0,0x3550e00e5b52df55,0x303032e06e500e50,0x13e30304bf02b030,0xe1b80df262df3133,0x6d1df140e151a100,0x71312b1011003131,0x32b72b7b72df2b2b,0x2b15aa534002b2b3,0x35d1df3e3001daf,0xf67792df71b2b304,0xf1317250bcc6982d,0x95b1b1b892e282eb,0xdf622811b11b185b,0x5b220b382e368292,0xbf38831881a5b0e2,0x2dfa5757573e533f,0x5050e05492df3568,0x505a0e00e3eb3a2e,0x44ebf1aa13535a5a,0x2df1d4f2e3fbf3aa,0x4f892df11f111f6d,0xe15a10110010011d,0x111f1141813140f1,0x114c14114414a400,0x11441109f1e12100,0x114c141144149400,0x31e136f1e120e100,0x100118ca2df31331,0x140e18315a100100,0x30fcf831131319bf,0x11fcf4c2df073030,0xdf00e1010e01cfa0,0x302b0e05a0305d1,0xe530e030e0daf040,0x1157c2df5757aba0,0x515480df0a0cda5a,0xfaabaeb55a5a50e1,0x887338338a44fd1d,0xf9c2df817871d2df,0xe30300e30e8bc2d,0x83812e1df18385a5,0x747440e3441e3433,0x34030332cfeb3004,0x4bbf1436f41a5454,0x52e394f34003c1df,0x575755de2df45a0e,0x14540e52b0405aa5,0x48b44338ab455a14,0x3747343744ee2df4,0x5ebeb2b0401e2b11,0x33811440f4141a54,0xdf0e413a40b41e04,0x4c1413a2df0e4713,0x1130e109f11003e1,0x41814422940e2433,0x8141222f2df34331,0xb73df0403394f34,0xf1411e413940b41e,0xe136f11003e1513d,0x53df53bc73df1130,0xbcc6633df1b2b652,0xf5e1df03050cf250,0x1e2d73df2ec26e1d,0xc1b1b0ea01b01b0a,0xcd43df622323dfae,0x22ae1df0b3a2e36e,0x30aec00e2be1df5b,0x337e1df3aa5e1dfa,0xdf3c5a3c53053c30,0xc5753df2b50e3423,0x301cf000e50e02b3,0x3303303302cf300,0x1df3a2ba6e1df0aa,0x301a1df02b01e37e,0x622883df992b2e30,0x9be3df92b2b64b4b,0xb1e30206c3df2b2b,0xdf552b0cffc3df02,0xf32b0e202b2b2be1,0x32b1e22b0022332c,0x5032e031e053b3b5,0xb00752df2b2bbb0,0xb32e0bb0031e03b0,0x80018306b82b83b,0xf11f40315f1df303,0xdf8311388d90df11,0x134e1a8a81e08fe1,0x13e0fe1df80f1df8,0xe0be11ea5e11e05e,0xf81317130e158a51,0x83e0110a2df8ea2d,0x3113f1df11311833,0x180e383380e13311,0x8133bb7b84481418,0x84fb336b81818181,0x80f1df3180bab6b4,0x2df448300e73df31,0x3804c1df16f1dfaa,0x38118134386b441,0x888b858a508182df,0x81a2df6b84fe2df4,0x4f1df118778774f8,0xb811818188e0dfbb,0x5f1df0882f1df886,0xe031e0b1e0083df0,0xe07b2b2b7b03032,0xb0b00306f1df000b,0x2e04f1df0030e030,0x350b0b5100137b3,0x16b446b17030110,0x3b32e08f1df3b010,0x7f1df032a1df1e0,0x10e350b0b5033030,0xe313311441177371,0xb33141df3cf33443,0x2e141741b7200236,0x1001e13140e17447,0x41b5200211443e14,0xe13140e172271e15,0x1001002e171e1001,0xe141417164154100,0x775465042b011641,0xc1ff1df4202df411,0x4cf50502df60144,0x15cf0302df0604,0x6461561656565451,0x3b514c4c0e164114,0x52250220200252b,0x2e00c0a1e0302b0e,0x1314a40b43e02b2b,0xe0443e100111e41e,0x7145e13141540b51,0x2e141e1001173371,0xb60e4224121210e4,0x5200211464461412,0x140e172271e1541b,0x2b211441e1001e13,0xa1b1ba2200183df0,0x302b0e062250220,0x661e0aa00d02ba2e,0x186e18150b0b53e0,0x180e100116b33817,0x1b510016b882e181,0x112217227122154,0x1e00d0e019feb010,0x2211221541b52492,0xb2b1140e34112211,0xea676aa66b83e42,0xdf6d70df0d70df6,0x601e6d70df66088,0x1e6a6880df1e6066,0x11664ca6129f6b1f,0x1e61e1be006fe1a6,0x61df6b1f63e16a6a,0xf00ea6a63c6a7e11,0xdf6060212df6d70d,0x6112df6d70df6d70,0x1f2e6d70df012df6,0x6666fa60d02df6b,0x66f02dfe02df2e60,0x12df00a08fe0a66a,0x6aa1e64e08cf2e03,0xaf6b1f610e0106aa,0x90bcc1b9825b7e04,0x6b91b688b882df70,0xdf1b221b41b2cc0b,0x1f861d1d641ffa0,0x1b61b2262992866b,0x30b66a68630f621b,0x641ffe0df41f60b3,0x866da0df1e61d61d,0x7b641f7b687b41f6,0x66177121b1b22992,0xd613311b1b62261b,0xe601f6b68661d61,0xb1b24b2283df6b68,0x12df1db12df1b221,0x9cf7b01fb2f641fa,0x69383df962e7f61d,0x1b1b61b22630f622,0x6f0b330b66a6ec62,0x61d61d0e641f41f5,0x2df667b41f673f0e,0x641f7b6712df6661,0xb1b0e26920f9627b,0x1b62261b66055021,0x1d61d0e61d03301b,0x1f7b6812df1e61d,0xe30b0b37b61d0e6,0x1e0ba2e0b0e30b0b,0xdf3b33b0b30b0b3,0x3b33b3a38383b319,0x190df2e0b0e30e0b,0x322df810e8181e0b,0x30b80b0e38a8a7b8,0x3e3030ab830330b3,0xb0bab00e3030333b,0x422df818810b2e30,0xe18338833830b6b8,0xe033e01e13e006f,0xe13e31e0b6b0b1e1,0xa4e0b3e30b0b2e37,0xb3b3922df3b31e0b,0xdf3b3a3a30b3b0b3,0xea0a1e33b3b3b22,0xe0b7b83f722df7b0,0xe31ea1e0b522df2,0xdfbcf300b330ba0b,0x3c22df0b33030e22,0xa01e33b33d22df1e,0xb7b45f822df7b0a,0x33a0b2e30b622df3,0xb08fe0f7f337ba,0xb4e032e0f22df3e,0x37e04e30b31e0b6b,0x629f86c0c21b4b1e,0x52992132df230df6,0x1661b221b1771522,0xdf6b866880c6c133,0xc732df1b4b23b890,0xd02df532df632df6,0xf2332df232df2d66,0x224b226c95b9890d,0x30661b221b05506c,0xd0e6c832df0c0c03,0x7b7b662d432df6c3,0x3b0e0ba0b360e0b,0xe63b6603a0df63b,0xb0ba0b060b00b00b,0xdfa610b3a0df0b60,0xf62d60b0b1166b32,0xe13e004fe1a6132d,0xd67e15e0b1e17e01,0xba0e0b360b08f62,0xb6060142df63b00b,0x2df66042df63b0b3,0x6e32dfa600b63bf3,0x232df62d60b0b006,0x32df0b0b60b0ba0b,0x6fe0a60b0bc32dfd,0x442df242df4e00b0,0x7e0b4e0342df3e0,0x1b7200218f62d67e,0x1001e182263e171b,0x20f06267d0df5e,0xdf2263e061b1b522,0xe0542df0662e0723,0x267d0df1e0111e60,0xe164461e17227200,0xdf211742df1e1003,0x20a22522005b05c0,0x42dfa4e064b4b602,0x842df1e0aa080f09,0x5512212552299200,0x3e5eb65613311221,0x140e15101016b686,0x818b1582df516b,0xe17d5116b151101,0x6b0e10b1105b42df,0x6b1e16b1551e06b1,0x4fe16bab11eb0e1,0x15e51e15e01e13e0,0x11e5299286bab87e,0x53d1331551221177,0x13e004fe16b8660e,0x150e15e51e15e01e,0x8221b5b2bb6eb65e,0x65d0df0b4d65b1b5,0xb6867750e75542b6,0x5565b6562e545566,0xf5a551aa1540aeb0,0x5455a5a8aeb8970d,0xf42df6beb5a5aa2e,0x5b61b5665b1b5b15,0xb0e51b8201bdb066,0xdb51b828221beb6d,0x551b8db82db1b63b,0x7544b4bdb6af42df,0xdb4e5bddbbd88557,0x5052dfbd5bd5b0f5,0xb0e0b80b380b65b5,0x8813e0b3b8803b03,0xb0bab6b88abab881,0xe13e004fe186b880,0xb85e15e0b1e15e01,0xe5db4b4b8ab6baba,0x5454554b444b44b1,0x52df5544152dffb4,0xb4cc40b464a4fb42,0x8087d0991b925221,0xe57756b44818a15,0xa5580e5a55a87d5a,0x756775562b6585a5,0xe56599566b0e650e,0x42e0b3e30b0b5560,0xb05fe30b440b0b4,0xa4352df441e30b44,0x5b441b464b4b7e34,0x52dfa4e44b2424b4,0x430b0b44228b1e43,0x171b1b72002aa433,0xdf1e1003e167761e,0x1b5a575299211452,0x3311221577512217,0x2dfa5a5a5540e5a1,0x52b052b252205555,0x4cf5053e00e5050,0x56550e0390df4b1e,0x5502202b2b92925e,0xf2b0c1e503300220,0xe0ab4e0a02b570d,0xf06fe03535ab5ab5,0xab1e37e052e0d52d,0xe30303b53b5abab3,0xb50bb3bb0952df00,0xb1e3e2fbb50bb05b,0x3b2b03b00b2b1e32,0xb02b02b8e03b52b5,0xbb002b2e052b2e02,0xae500e503c552b33,0x8b050502b02b2e0,0x58c55a1df02b0bb,0x2b8b2bbb0e0bb08b,0x54e0501e5c52df5,0x3c51e316fe05e50e,0xe52522b2b92925e5,0xcbc0c03305502202,0x5e50e054e050bc0,0x2b9c2bbbde0507fe,0x3b4b4b3b2e00b0,0x3e310fe01e30e03b,0xc3b53b500c0a1e0,0xf1e02021e020200e,0xe04b4b525200a52d,0xb4b553b4b7e54b55,0x5652df4b92924b24,0x1e5b52dfad520205,0x33002204bad4b0c,0x520c8b92927e58b5,0x20255c52df8b1e52,0xa8b0c0330554b4b0,0xdb3b54b5db4b02b0,0xf0e02020e02020e0,0x225004b0c1e0d52d,0xe05001e52e054e05,0xb8b4bbb12fe01e50,0xe04a0df2e01b3e04,0x4a0df92c9db94b90,0xbf52df11fe066f00,0x4b92e01b8e04b2c4,0xfe03b003b93b93b9,0x4b490df4b062df0f,0x951771241b2995e0,0x91190e3918955922,0x2e3b4b557e0883e,0x4bb0f4b162df12fe,0x60d72df4b0097e0,0x1611601004b0113e,0x4b111e011282df4b,0x2151b1b5444b0e16,0x40e9133112216912,0x1b529422b62b2b49,0x331122166122151b,0x62b2b68662b62b61,0xb140e151a1012b68,0x818b18cb80df16,0x18bb80df112b1011,0xb01b80df362df0e,0x2b11e08c2b12b1e1,0xb133112b0e12b1e1,0xf83812b11782b412,0x982b612b1170562d,0xdf12b662df866172,0xf662df86692c0762,0x22797796922992d7,0x977997f762df3329,0x1330e10e3562df22,0xb81e1a0b0b85e01e,0x4fe1381138112b82,0xe0b1e15e01e13e00,0xb1b5991e37e11e31,0x1331891221177151,0xf9c66bc2889982e9,0x7151b1b52992a62d,0xcbc133166122117,0x27726b86688662b8,0x181221177151b1b5,0x9c2b442b2b133161,0x1361bc9c1e2b4b4b,0x2df16160b0b65e01,0x61a62df69c64e1c6,0xe17e01e13e006fe1,0x5e1c62df0e15e0b1,0xe7915115442b62b6,0x1e91331822969190,0x12112992b62b2b66,0x2e91331896449177,0x7096692b9288993b,0x296b962cc72df8b0,0x4b322332280e910e,0x1186b150b0b53838,0x36b0e38331180e78,0x911e280e9336b80e,0x330e0300938332,0x4b1001330330e011,0x30010014b0b0b3b0,0xb724b21e04b2e01e,0xb02b702bd62df4b4,0xb2b6b0010012baa6,0xd62df002b1e02b6,0x3985b2925002b2e,0xd929250385b594b5,0x1d991b1b0e903891,0x90b93b0b69a98989,0xdf3b65c3b3b5c62e,0xc2df02b15aa50272,0x2b2e3001000e1003,0xe0272df4e0e72df3,0x440030e0172df2b2,0x10e06b2b056b2b5,0x2b6b2b2b86b2b80,0xbe62df02b2b6b404,0x2e016b2b15aa5442,0x402b6b2b2b86b2b8,0xdf6b2b002b6b0040,0x150b0b5042b072,0xe040e01e30010011,0xb0b504082b20213,0x6001000e10070615,0xb1e062e040e0862b,0x62df294b4b120262,0x1100150b0b50420e,0x42e04b6b4b800100,0x9544892b920211e0,0xb969892b92b77959,0xb62b2b4940e92b92,0x100709150b0b5042,0x40e0892b9001000e,0x4b94b91b50e061e0,0x51b1b50464b2985b,0xb6001000e1007061,0x3b04061e040e0862,0x10010010014b0b0b,0x24b2335e040e01e3,0x5b21b5bf62df0e4b,0x2024b9294b5b4b2,0x44b0072df294b4b,0x100100100150b0b5,0x4b7e040e04b6b4b8,0x114b80011a4b046b,0x3e0172df0e024200,0xb600100161b1b504,0x63e040e010014b64,0x4b600100161b1b60,0x273e060e010014b6,0x92b009770e9102,0x1041002b2b662029,0x11bb90010911b1b1,0xb221b2e065e040e0,0xe90b0b6991b1b911,0x3b69699696992920,0x72dff8f46413b6eb,0x106b0e102b10b0b2,0x363df6b0011040e,0x5d1df006b0302b1e,0x311e02b43b2b0040,0x272df44b8f46b443,0x11221104199004,0x91e02021e04112b9,0x11291e211040e19,0x2c72df0e921e042e,0x31e236b33292213e,0x84e33e04413e0993,0xc0b0b4b2e303030e,0x83834b033014b810,0x1e13e004fe134b3,0x37e11e31e0b1e15e,0x92122151b1b5091e,0x90e0100100290e7,0x1b91b559441e0990,0x20290e792122151b,0x49652df1e9133102,0xb5c2b2b5c2b4b949,0x29211210011e5054,0x2992e040010014b2,0x290e592177121b1b,0x88993b2e913314b9,0x1b1b9220e940e21b,0xb0b4b99450f4944,0x6295b225c3b993b9,0x4111b411941994b9,0x44372df1e4a4e41b,0xb4229421e9440b0b,0x3e41b41b1e400121,0x99440b44472df43b,0xb92112177151b1b5,0x12b2885c89913314,0x151b1b5042b94b22,0x10014b2292112100,0x150b0b5044e0400,0x801101100702b110,0x2b002b0e041e0833,0x2204299094b22902,0x44fb474774001207,0xdf6404572df041e0,0x872df34385cf972,0x48188b158a58b808,0x2dfbb8b0087786b4,0x89c8bb80808b77,0xb0b500e8672df88,0x2e06446100110015,0x24290080e083b008,0x151b1b50892964,0xb0082e0644610011,0x24477558b8080083,0xb82820c8b8b82727,0xb500e8672df8b883,0x16b448100150b0,0xdc1e083b0082e01,0x4dc610013b1b1b3b,0x490df6dc4490df,0x10b31e0dc0e01001,0xb30036b11032e103,0x72df030872df1e03,0xe0303007]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w33,w4,w3,w95,w0,w1,w5],[w181,w2,w4,w3,w0,w1,w5],[w222,w2,w4,w3,w0,w1,w5],[w102,w2,w4,w7,w0,w1],[w102,w2,w4,w3,w10,w0,w1,w5],[w457,w2,w4,w3,w0,w1,w5],[w2,w461,w4,w3,w0,w1,w5],[w2,w144,w4,w3,w10,w0,w1,w5],[w2,w464,w4,w3,w0,w1,w5],[w2,w81,w4,w30,w3,w0,w5],[w2,w81,w4,w7,w3,w0,w1],[w2,w81,w4,w3,w10,w0,w5],[w2,w36,w4,w7,w3,w0,w1],[w2,w36,w4,w3,w0,w37,w1],[w2,w466,w4,w3,w0,w1,w5],[w2,w467,w4,w3,w0,w1,w5],[w2,w123,w4,w7,w3,w0,w1],[w2,w123,w4,w0,w11,w1,w5],[w2,w224,w4,w7,w3,w0,w1],[w2,w468,w4,w3,w0,w1,w5],[w2,w469,w4,w3,w0,w1,w5],[w2,w184,w4,w3,w10,w0,w1,w5],[w2,w68,w4,w3,w10,w0,w1,w5],[w2,w115,w4,w7,w3,w0,w1],[w2,w226,w4,w3,w0,w1,w5],[w2,w167,w4,w7,w3,w0,w1],[w2,w167,w4,w3,w10,w0,w5],[w2,w472,w4,w7,w3,w0,w1],[w2,w91,w4,w7,w3,w0,w1],[w2,w474,w4,w3,w0,w1,w5],[w2,w285,w4,w3,w0,w1,w5],[w2,w475,w4,w3,w0,w1],[w2,w476,w4,w3,w10,w0,w1,w5],[w2,w477,w4,w3,w0,w1],[w2,w227,w4,w3,w10,w0,w1,w5],[w2,w185,w4,w7,w0,w1],[w2,w185,w4,w3,w10,w0,w1,w5],[w2,w228,w3,w0,w18,w1,w5],[w2,w104,w3,w0,w29,w1,w5],[w2,w4,w146,w304,w3,w0,w1,w5],[w2,w4,w146,w7,w3,w0,w1],[w2,w4,w146,w3,w10,w0,w5],[w2,w4,w229,w7,w3,w0,w1],[w2,w4,w487,w7,w3,w0,w1],[w2,w4,w40,w7,w0,w1],[w2,w4,w40,w3,w10,w0,w1,w5],[w2,w4,w75,w3,w0,w1,w5],[w2,w4,w188,w3,w0,w1,w5],[w2,w4,w98,w8,w3,w0,w5],[w2,w4,w98,w3,w0,w1,w5],[w2,w4,w13,w7,w3,w0,w1],[w2,w4,w13,w3,w49,w0,w1,w5],[w2,w4,w13,w3,w0,w11,w1,w5],[w2,w4,w13,w49,w0,w1,w5],[w2,w4,w53,w3,w0,w1,w5],[w2,w4,w63,w3,w0,w1,w5],[w2,w4,w8,w7,w3,w0],[w2,w4,w8,w7,w3,w0,w1],[w2,w4,w8,w3,w119,w0,w5],[w2,w4,w8,w3,w10,w0,w5],[w2,w4,w8,w3,w0,w24,w1,w5],[w2,w4,w8,w3,w0,w24,w5],[w2,w4,w8,w3,w0,w11,w5],[w2,w4,w6,w7,w0,w11,w1],[w2,w4,w6,w3,w64,w0,w1,w5],[w2,w4,w6,w3,w0,w18,w1,w5],[w2,w4,w6,w3,w0,w19,w1,w5],[w2,w4,w304,w3,w0,w1,w5],[w2,w4,w503,w3,w0,w1,w5],[w2,w4,w504,w3,w0,w1,w5],[w2,w4,w190,w3,w0,w27,w1,w5],[w2,w4,w190,w0,w97,w1,w5],[w2,w4,w79,w7,w3,w0,w1,w45],[w2,w4,w79,w7,w0,w11,w1],[w2,w4,w79,w3,w0,w50,w1],[w2,w4,w79,w3,w0,w1,w65],[w2,w4,w20,w3,w10,w9,w1,w5],[w2,w4,w20,w3,w10,w45,w5],[w2,w4,w20,w3,w0,w31,w1,w5],[w2,w4,w20,w3,w0,w27,w1,w5],[w2,w4,w20,w0,w11,w1,w15,w5],[w2,w4,w20,w11,w1,w45,w5],[w2,w4,w92,w3,w0,w1],[w2,w4,w168,w0,w11,w1,w5],[w2,w4,w116,w7,w3,w0,w1],[w2,w4,w117,w3,w10,w1,w5],[w2,w4,w117,w3,w57,w1,w5],[w2,w4,w307,w3,w0,w1],[w2,w4,w192,w3,w10,w0,w1,w5],[w2,w4,w192,w3,w0,w27,w1,w5],[w2,w4,w125,w3,w0,w9,w1],[w2,w4,w125,w3,w0,w1],[w2,w4,w93,w3,w10,w0,w1,w5],[w2,w4,w93,w3,w0,w31,w1,w5],[w2,w4,w93,w0,w11,w1,w5],[w2,w4,w93,w0,w171,w1,w5],[w2,w4,w193,w3,w0,w1,w5],[w2,w4,w194,w3,w10,w0,w1,w5],[w2,w4,w194,w0,w11,w1,w5],[w2,w4,w509,w3,w0,w1,w5],[w2,w4,w311,w0,w9,w1,w5],[w2,w4,w195,w7,w0,w11,w1],[w2,w4,w30,w7,w10,w0,w1],[w2,w4,w30,w7,w0,w9,w1],[w2,w4,w30,w7,w0,w38,w1],[w2,w4,w30,w7,w0,w50,w1],[w2,w4,w30,w7,w0,w65],[w2,w4,w232,w7,w0,w1],[w2,w4,w233,w7,w0,w1],[w2,w4,w312,w7,w0,w1],[w2,w4,w234,w7,w0,w1],[w2,w4,w234,w0,w11,w1,w5],[w2,w4,w7,w3,w511,w0,w1],[w2,w4,w7,w3,w94,w0,w1],[w2,w4,w7,w3,w28,w0,w1],[w2,w4,w7,w3,w523,w0,w1],[w2,w4,w7,w3,w44,w10,w0,w1],[w2,w4,w7,w3,w126,w0,w1],[w2,w4,w7,w3,w537,w0,w1],[w2,w4,w7,w3,w10,w0,w27,w1],[w2,w4,w7,w3,w10,w0,w9,w1],[w2,w4,w7,w3,w10,w0,w65],[w2,w4,w7,w3,w10,w0,w45],[w2,w4,w7,w3,w332,w0,w1],[w2,w4,w7,w3,w546,w0,w1],[w2,w4,w7,w3,w151,w0,w1],[w2,w4,w7,w3,w333,w0,w1],[w2,w4,w7,w3,w547,w0,w1],[w2,w4,w7,w3,w0,w550,w1],[w2,w4,w7,w3,w0,w241,w1],[w2,w4,w7,w3,w0,w29,w1],[w2,w4,w7,w3,w0,w199],[w2,w4,w7,w3,w0,w199,w1],[w2,w4,w7,w3,w0,w106,w1],[w2,w4,w7,w3,w0,w559,w1],[w2,w4,w7,w3,w0,w563,w1],[w2,w4,w7,w3,w0,w170,w1],[w2,w4,w7,w3,w0,w31,w9,w1],[w2,w4,w7,w3,w0,w31,w1],[w2,w4,w7,w3,w0,w27,w1],[w2,w4,w7,w3,w0,w133,w1],[w2,w4,w7,w3,w0,w567,w1],[w2,w4,w7,w3,w0,w155,w1],[w2,w4,w7,w3,w0,w570,w1],[w2,w4,w7,w3,w0,w38,w1],[w2,w4,w7,w3,w0,w50,w1,w15],[w2,w4,w7,w3,w0,w50,w1,w65],[w2,w4,w7,w3,w0,w354,w1],[w2,w4,w7,w3,w0,w247],[w2,w4,w7,w44,w0,w11,w1],[w2,w4,w7,w118,w0,w11,w1],[w2,w4,w7,w10,w0,w97,w1],[w2,w4,w7,w10,w0,w11,w1],[w2,w4,w7,w0,w29,w1],[w2,w4,w7,w0,w18,w1],[w2,w4,w7,w0,w9,w11,w1],[w2,w4,w7,w0,w57,w11,w1],[w2,w4,w7,w0,w19,w1],[w2,w4,w7,w0,w38,w1],[w2,w4,w7,w0,w11,w1,w15],[w2,w4,w7,w0,w11,w1,w134],[w2,w4,w7,w0,w11,w1,w65],[w2,w4,w7,w0,w11,w1,w45],[w2,w4,w3,w82,w10,w0,w1],[w2,w4,w3,w82,w0,w9,w1],[w2,w4,w3,w82,w0,w572,w1],[w2,w4,w3,w235,w0,w9,w1,w5],[w2,w4,w3,w315,w0,w9,w1],[w2,w4,w3,w64,w197,w0,w1,w5],[w2,w4,w3,w64,w10,w0,w5],[w2,w4,w3,w64,w0,w9,w1,w5],[w2,w4,w3,w64,w0,w57,w1,w5],[w2,w4,w3,w64,w0,w134,w5],[w2,w4,w3,w236,w0,w1,w5],[w2,w4,w3,w515,w0,w1,w5],[w2,w4,w3,w517,w0,w1,w5],[w2,w4,w3,w28,w0,w1],[w2,w4,w3,w196,w0,w37,w1],[w2,w4,w3,w62,w10,w0,w1],[w2,w4,w3,w62,w0,w9,w1],[w2,w4,w3,w62,w0,w1,w15],[w2,w4,w3,w62,w0,w1,w581],[w2,w4,w3,w62,w0,w1,w45],[w2,w4,w3,w318,w10,w0,w1],[w2,w4,w3,w321,w0,w1,w5],[w2,w4,w3,w322,w10,w0,w1,w5],[w2,w4,w3,w323,w0,w1],[w2,w4,w3,w95,w10,w0,w1,w5],[w2,w4,w3,w324,w0,w1,w5],[w2,w4,w3,w149,w0,w57,w1,w5],[w2,w4,w3,w83,w10,w0,w1],[w2,w4,w3,w83,w0,w577,w1],[w2,w4,w3,w44,w0,w50,w1],[w2,w4,w3,w197,w0,w1,w5],[w2,w4,w3,w533,w0,w1,w5],[w2,w4,w3,w169,w10,w1,w5],[w2,w4,w3,w535,w0,w1,w5],[w2,w4,w3,w536,w0,w1,w5],[w2,w4,w3,w127,w331,w0,w1,w5],[w2,w4,w3,w127,w10,w0,w5],[w2,w4,w3,w127,w0,w9,w1,w5],[w2,w4,w3,w127,w0,w355,w1,w5],[w2,w4,w3,w128,w10,w0,w1],[w2,w4,w3,w128,w0,w9,w1],[w2,w4,w3,w118,w0,w50,w1],[w2,w4,w3,w540,w0,w1,w5],[w2,w4,w3,w331,w0,w1,w5],[w2,w4,w3,w10,w0,w37,w1],[w2,w4,w3,w10,w0,w18,w1,w5],[w2,w4,w3,w10,w0,w337,w1,w5],[w2,w4,w3,w10,w0,w170,w1,w5],[w2,w4,w3,w10,w0,w34,w9,w1],[w2,w4,w3,w10,w0,w34,w1],[w2,w4,w3,w10,w0,w154,w1,w5],[w2,w4,w3,w10,w0,w349,w1],[w2,w4,w3,w10,w0,w38,w1,w5],[w2,w4,w3,w10,w0,w69,w1],[w2,w4,w3,w10,w18,w1,w5],[w2,w4,w3,w10,w38,w1,w5],[w2,w4,w3,w151,w0,w569,w1,w5],[w2,w4,w3,w151,w0,w11,w1,w5],[w2,w4,w3,w0,w334,w241,w1],[w2,w4,w3,w0,w334,w1],[w2,w4,w3,w0,w37,w9,w1],[w2,w4,w3,w0,w37,w11,w1],[w2,w4,w3,w0,w551,w1,w5],[w2,w4,w3,w0,w552,w1,w5],[w2,w4,w3,w0,w29,w18,w1,w5],[w2,w4,w3,w0,w29,w9,w1,w5],[w2,w4,w3,w0,w29,w152,w1,w5],[w2,w4,w3,w0,w29,w1,w5],[w2,w4,w3,w0,w29,w45,w5],[w2,w4,w3,w0,w200,w1,w5],[w2,w4,w3,w0,w335,w1],[w2,w4,w3,w0,w336,w1,w5],[w2,w4,w3,w0,w558,w1,w5],[w2,w4,w3,w0,w243,w170,w1,w5],[w2,w4,w3,w0,w243,w1,w5],[w2,w4,w3,w0,w337,w1,w5],[w2,w4,w3,w0,w562,w1,w5],[w2,w4,w3,w0,w31,w34,w9,w1],[w2,w4,w3,w0,w31,w34,w1],[w2,w4,w3,w0,w31,w57,w1,w5],[w2,w4,w3,w0,w31,w346,w1,w5],[w2,w4,w3,w0,w27,w97,w1,w5],[w2,w4,w3,w0,w27,w11,w1,w5],[w2,w4,w3,w0,w34,w11,w1],[w2,w4,w3,w0,w34,w171,w1],[w2,w4,w3,w0,w9,w131,w1],[w2,w4,w3,w0,w9,w132,w1,w5],[w2,w4,w3,w0,w9,w132,w5],[w2,w4,w3,w0,w9,w202,w1],[w2,w4,w3,w0,w9,w133,w1,w5],[w2,w4,w3,w0,w9,w343,w1,w5],[w2,w4,w3,w0,w9,w343,w5],[w2,w4,w3,w0,w9,w345,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 754) (nx := stop_x_6) (decHints stop_P 7302 [0xd60e911220e199,0x2021e0972df99110,0x1e151b1b52002002,0xf1e18a1e03e12772,0x1b554b294211a72d,0x12772122151b1b4b,0xb44b40e4b1331122,0xad2b2bb72dfad0e2,0xa72df5e1700fe14b,0x15ea1e15e03e13e0,0x8b15b62b6b2b6b5e,0x24924b6b0c72df21,0xb27721771560e165,0x664b64b613316224,0x94b4b72724b62b2b,0x114b774b151b1b59,0x114b0e34b1992442,0x8b84b4b888b0e899,0x4b20925b609f52df,0xb949494a0df1e944,0x97291771590e0954,0x2b6913319224b277,0x90e782280e24b62b,0x8862299118318778,0x303033e72df38336,0x50b0b50e3363df0e,0x1188503dfbb2df81,0x3838033017787118,0x33e72df382b8380e,0x4b33e211e260e238,0x3df340e322388699,0x43663df33e63df46,0xb2df150b0b50e343,0x301772b7112b12bc,0x40e32b2b0e300303,0x43433f63df563df3,0x41ab0b0b4b0e3fb3,0x2b30031331033014,0x652b67627672332b,0xe611677615560e1b,0x7672881160e36180,0xe1b6594492b6742,0x8226991167761556,0x13e02b2b1160e361,0x16d12b150b0b5001,0xe183383e1712b2e,0xe64b4b6772b0e12b,0x4b11c62df1663e10,0xb0b50010113e04b,0x383e1716b3e12b15,0x19c112b0e10b0b83,0xe02026d1df1e16b1,0xe182263e151b1b52,0x82787211861e1661,0x80e1b8598892b2b7,0x1996226118778155,0xc6bc0e8991180e38,0xaf712265b692b960,0x3b06b00712260961,0x773df6b6e0973df,0x118c08c01050b0b5,0x2b0083381001100,0x7d1df00082df09c,0xe0992e0a73df909,0x281221100151b1b5,0x50e00e17e0100192,0x17134e1313150b0b,0x181e13818112b448,0x41811e280e23832e,0x81998384b03df481,0x113e011220e3881,0x17136e13150b0b50,0x1130e130b116b448,0x83df3b0803832e18,0xb0b5300e73df3e00,0x6b17030110100150,0x82df030010016b44,0x51b1b52e02023001,0x1e13180e162261e1,0x3df904011661e199,0x1b1b50090041e018,0x11221922612215,0x15e03e13e01e1001,0xb6b4e15115e506fe,0x91b52262966bb6be,0x6fe15e01e13e01e1,0xdb6bdb6b5e15e0b0,0x1e191b36b522626,0xf5e17be15e01e13e,0xb50b50b53e1452d,0x16eb6beb6b5e10b5,0x3df54b6b51b6618b,0x42e59444b44b558a,0xc1e5382dffb6e51b,0x4d4fb45b40c4fb40,0xf6e11ea5a51a5e04,0xe14455b55b11482d,0x5b1b3b5c92898fd7,0x50b53b8803b03b0b,0xb803df0b811e0b4,0x338517787118110b,0x86b1e8a880e0b558,0x121b1b661b3b65b6,0xb0b661e86225b1b2,0xb110b50b5013e00,0x83e1716b3e16b10b,0x1b0df0e16b0e1833,0x55e08d1df1e16b11,0x6e1810b0b110b50b,0x81182e16b4481718,0x5e07e13e06b882e1,0x10b50b50b50b59e1,0x1742df5e1cd2df5e,0x83df28f7bd0f7b5e,0x7b61613df151b204,0x572a27ebeb52525a,0x4461221a5a55a552,0xa0e51331122a21a6,0xdf52525655682df,0xe525726271d0dfcf,0x2814411771655660,0xb6920c61e5133162,0x25b6926298892625,0x66392df86680e686,0x80b0b60e360b66a8,0x56256520c61e80e6,0x61160e7612652625,0xb66881160e36180e,0xb0b53b056b503b0,0x2b500b053b3b6b3b,0xdf0b2b0b0ba0e0b0,0xb903df0b6b10b1a0,0xb11a0e76b0e10b0,0x6ba0b0ba0b83380b,0x64b1b2b6a5ebf1ea,0x1b60f6ba6a21f1a7,0x174b1b4b605cc0ba,0x60f6cc0ba6b614ca,0x6650e660f5645656,0xb0df1e62b0e6570f,0x86b6f0e61a666b68,0x6b32dfa6660f6b66,0x52526c6ca660f6ba,0xb2b24b526c25dbdb,0x7713d2d6c6c4b4b2,0x18226c2661b221b1,0x7b7b662da82df133,0x2a27dbdba552525a,0x751a5a554b1e5257,0x3182281b111b160e,0x355d82dfa0e56513,0x90df3b33b0b30b0b,0x30b0b30b0b383b30,0xe30e0b3b33b3a38,0x2df3e0b090df8e0b,0x8981df88a80e0b09,0x1e0b0e37b8e82df8,0x5850338aaf82df8a,0x5030533b3e30b530,0xb2e30b0bab0b0b03,0x110b0ba03df0b810,0x30b6b44817787118,0x833a38a80b330b0e,0x2a0e8bba8338fbf3,0xabb1b21b28a88929,0xf86aa0dfa0e8a8e8,0xb33830b0b86f51d,0x961b93e260e25b22,0xb481b61b0e61b5b6,0x3223868868364481,0xb230f4b380dfdb1e,0x88422dffb64850f1,0xf59f59f30f1b221b,0xf929250f50f380d,0x59f21e30f59f50f3,0xe68681b30f1b21b2,0x87b322df9a0df7b0,0x89a0dfe82df8a8a8,0xe8bba0b330bbdbd8,0xb89abb66889292a0,0xe6868e81b81b91b5,0xb0b88a88f82dfa80,0xbaa2e50500b33830,0x5a505a0e06d7d7b7,0xa446b1aa1a5a2e5a,0xdf8a57757d82df5a,0xf005a851f8baaf82,0xb51b5f0f2955592d,0xcb81b781df1b8661,0xf1b51b5bd4b29db5,0xdf1b44c82df4982d,0x57d295492df2c292,0x81be6f1b8551b51b,0x982e9fd99592df8b,0x91b21b293b99893b,0x921b1b9922617719,0x7c505c3b13311b2,0xe01e50e0990e050e,0x19228122110011,0x90050e0fd53e051,0x612210e52520091e,0x10011202110944,0x6a13df0c62bbc926,0x8686b644802df83e,0x1447cffb0b3d0df8,0x1100100d4f1a92df,0xf16b0e1aa15a10e0,0xe141818b1702dfd4,0x92df0e1c92dfd4f0,0x10e0d4f992df6ba,0xdf4140e140b10b1e,0x41140e141e141602,0x1e10b0010e06b46b,0x1c92df11f180e1cb,0x46b6b11f1e111f1e,0x642b66b0d4226114,0x6b6464460e4221e4,0xf412192617424121,0xd92df46302df2c3d,0x644db4004b44b4b7,0x6b4644110e4fb2e4,0x5e15e05e13e0116b,0xf92dfae12e0b440b,0x10e046b4809f5e1,0x2df114170e14a140,0x14c141148841e1f9,0xb08b2df0752df7b1,0x6b7b0b50b5c0f6b6,0x88116b0e76b11331,0x11f6b6b11f6b1331,0x2df86b1a2df6b86b,0x62b60c688d90df0a,0x8767674224721276,0x540e542b566b6448,0x13e046b485577645,0x2e0b440b5e15e05e,0xdf712146b4806fe1,0x1979923c3df15a2,0x43b4042e04c3df3b,0x101048c40e00b4,0x4570df46a2df004,0xb440b5e15e05e13e,0x6f5e17a2dfae12e0,0x1436b712146b46b3,0xa2df4271214570df,0xe010e0570df41436,0xf114170e14914111,0xf11390df41e17a2d,0x3df904c141148a2d,0xf1df40490042e05c,0x4c040049a2df5e0b,0x2422b2b6c3dfeb2b,0x1b545570df2b42b9,0x3114122172271221,0x71514570df441334,0x7155150010e01542,0x80df5bd0df41e151,0x1575792425a15112,0x5133112217557122,0x42e07c9055a5a0e,0xdf4e01011b449004,0x4011047f0df4ba2,0x41e15a11001001cc,0x8181818b1df816b1,0x5a50e303033881e1,0xdf8718178710e388,0x2df130e8cc2dfac2,0xac082e38338381fa,0xdf0272df2e07c3df,0xf2df40e0a5a5272,0x8f01010130010100,0x1001001e31e0cbfc,0x7e1a5a5aa1aa13e0,0x37887e14126f126f,0x1a5a51a1e010e073,0xf0e142e16d40e141,0x3e083381e106f106,0x1ea0e1a3e15e05e1,0x3e02e33e137e11e3,0x11e31ea5e15e05e1,0x3e01e37e175e175e,0x11e31ea5e15e05e1,0xe35e175e1ae2df5e,0xb55e15e05e13e01,0x1be2df5e135350b5,0x5e13e01e35e175e,0xf5e11e3a44a5e15e,0x10e01e35e175e1cc,0x1223e14171a41422,0xbab30301e30e140e,0x336b6b1e30b50b56,0x6b336b6b71317371,0xf0bb453df1331811,0x50b5a90df880ab2d,0xf85b2df18cb87b0b,0x10e82b2df481df2d,0x6f1e8c9f87871718,0xf553df6b0e813314,0x2df2b7f2df2b852d,0xbb862df0cb2df046,0x50b5c42dfbb9f2df,0xf44b92df440ecb0b,0x7171e4f18cbcb816,0xdf641df2c2df735f,0x81181331ed1dfda2,0xb503b01011e06b6b,0x2b012b02b0e00b50,0x801102b002b01017,0xf31403df6b07b833,0xb3b0b800c2df01fc,0xb15150e3b03b03b0,0xb51a0b0b3d0df0b0,0xb703df6b0b50b156,0x176b710b6c0df0b0,0xdf0ea6c2df6ba71a,0x5af6b83380b0bfd1,0x15153b8803b03b0b,0xb50b1585181e0bab,0x40e8a871710b0b80,0x8d2df837b0b0b6b4,0x85f04dbf6b7b02af,0xb6b8181336bab3e3,0xe36b6b16b16b1386,0xe46b46b6e34336b1,0x34caf36b1e354f1,0x2e1787e10b50b53e,0x3e00e37731130e18,0xb2e176b9e10b50b5,0xe30305e31131e16,0x716b16b1330b50b5,0x2e36b6b716b176b,0xe0b50b530302e30,0x76b710e0b10b11e3,0x3552e30ea6ba71a1,0x6b0b50b50e30302e,0xb716b6b816b133ab,0x112e36b6b716b176,0x54510b1e010e00e3,0x42e14143e142e10b,0x5453e03e31132e17,0x1742e1418c45e10b,0x1003770e31132e,0x8a0b50b518813e01,0x1781e180e18186e1,0xe01144737381180e,0xb440b5e15e05e13,0x1df5e14d2dfae12e,0xb50b57e046b480e,0xf83e1784e187e12e,0xb1146b4843430e1d,0x4545eb42b04040e2,0x17a1df44fb0b40b5,0x714144fe2df44313,0xe481e4ea2df7471,0xb5450b43e0134311,0x1142e1742e146e10,0x10b5450b45e04338,0x381142e1742e146e,0x10b545144e010043,0x381141e1742e144e,0x4d8f6a2df8c3df43,0xb50b50e303033433,0x88381fb2df10e380,0x394f3433717195f,0xe39c3df7b3344303,0x33836b3562df36b0,0xf10c2df1330b50b5,0x7171a7f9d2dfcb1d,0xb03b0b30030300e3,0xb50b50bab2b8803,0x171a80e0b10b181e,0x884583585388a887,0x580eb2df0bb7b0e4,0x86b816b186b0b50b,0x31388718178716b8,0x403df952df7b1e41,0x56b7b6b00c2df06b,0x1e86b6b8b6b0b50b,0xdf716b176b716b6b,0x411813132e1dffa2,0x146e10b5450b45e0,0x4338481142e1742e,0x5a414413e0100100,0x41e140e148e10b54,0x3374811414140e17,0x336b4108b0ac3df7,0x6b46b40e18b1cb14,0xe0bc3df3b04336b3,0x48c40e00b5454040,0x3e04338004001010,0x4e10b115e04e1011,0xb1df5e11e30b440b,0x2e35e1ce2df3e10,0xb00e1010e0cc3dfa,0xe05a0772df0fcf06,0x6b04008bfcf002b0,0x2df11808b0fcf070,0x1f0a031fa5afcf5c,0xb55a0e5a50e15153,0x46c2df6baa7d5aa7,0x8ba85775ae51df4a,0xdf8bb7b58c2df118,0x6b6b8857b582b8d2,0x8441886b886b86b8,0x2df0bb7b8848846b,0x86b816b185a5809d,0x86b44c5f886b886b,0xbb0653dfa0884884,0xec2df01001a52df,0xc0080fc2df0f62df,0xa8abbabb1aa1800f,0xd2df1a8bbaa88bb,0xdffc13813fc16bf1,0xdc2df81f1df812d2,0x8fc3d2dffc878fc7,0x53df492df50e1d5f,0x4c2df2bb52df52b7,0xbad44ad2b262df2b,0x5ad2bfc2b2b442b2,0x2df45a42df57c2df,0x382df5052dfeb5de,0xdf5fc5152dfeb54,0xdf4ee2df4892dfa6,0x434892dfda1df9a1,0xffcfcca2df39f1df,0xc2df9c2df0e7c90d,0x2dfdc2df38f4fc4b,0xdc3df7b2b14fc41d,0x5450e42b40402b2b,0xc1df147a2df4100a,0x8b41e048ccc1df48,0xa4ad2df48b481074,0x41554540e52b0405,0x817757b4540e5aa1,0x592df55bd2df48b4,0xf8bc52df58b953df,0x2df8b362df8b5c2d,0xbfd2df8072df8bad,0x2df88b0e2df8b888,0xf5b42df58c2df567,0x585bb5f42df5bd2d,0x580df992df855bb5,0xe2dfdd2df884f14f,0xb1e2df8b874f88b8,0xccfed2df82f1df88,0xf88b2e2df8b8188b,0xfeb0a53dfa00e76a,0xf2df401001d52d,0x8b02b040172df2b,0x4ebaa4a4eb1aa18b,0x1df11411aebaeba4,0xb18c3b1df16d41ca,0xfac2df0e13f1df18,0xed2df64f48b4cc2d,0xbec3df7d8b748b47,0x5a57d8b0e80808b8,0x7f1df18b110fcba,0xe2df8b10f46b46b0,0x76e2df8b10f8b8b0,0xa0bb8b5a0078b78b,0xaa1a15a8580e5bb0,0x7e2dfa55bb4a46b5,0xb08b01e8b5575757,0x8fc92dfa5a57d7d8,0xe8181cbd40dfcb9,0xbd40df46b40e6b11,0xbd40df8b8b1e2df8,0xb1178b78b78e2df8,0x45eb42b0402b42b2,0x4a92df352df4a545,0x2e480e43cf1414cb,0x717ccf1e42e2df8b,0xb50e30303346b74,0x87181787133830b5,0x41e343383816b13,0x5454044e0fc3df3b,0x101010e0101000b,0x32f2df3400ab1df4,0xb54510b1e010e02e,0x3df4338114148e10,0x3f2dfbc80221020d,0x4042e01d3df3b09c,0x400101041e00b545,0x49c48008c4010101,0x60c62b728982d3df,0x872127887667662b,0x22003d3df6b1e622,0x42864cb6f2dfcb80,0xe562b9956cb86cb,0x6b660b0b1e577656,0x2bcbc4d3dff0fbc6,0xb51b5cbcb2b2b929,0x1cb10f7171f0fcb1,0x2925613317227122,0x211e571716557579,0x2b2baa1331722712,0x71711b5452b49242,0x41331711712211e4,0xf692df2b6b6b4cb4,0x42be52dfbb2bb53d,0x62df2b8f2df2b2b4,0x4bb82bcb82b442b9,0x42dfbbaf2dfbbbb4,0xe4f8bbbb8eb44bbd,0xf4407f41cb43e4f1,0xb2df84c41df4913d,0x44b92df3e1df4840,0x4bf2df88cbcb816f,0xb2b0402b2b453fcb,0x14804ffb4e40b44a,0x4411813343114133,0x50b560ef2df0bb68,0x686671617671330b,0xf604680e40e616b1,0xb5454042e05d3d,0x101010e01010040e,0xb04cb489c4008c40,0x3b3b8084e06d3df3,0x10010f0e00b50b5,0x464601017cb0101,0x10b50b510b1e012e,0xcb17cb5e1d40df0e,0x2b2b1146468180e1,0x54545eb42b0402b4,0xbd71711e4330b40b,0xc6461e4848c1414,0x330b50b560ff2df0,0x40e616b171617671,0xb51b50101004680e,0x12003c2df0e01011,0x9061e01001722721,0x7e13e072201a13df,0xe12e0b440b5e15e0,0x646b46bce1b13df5,0xdf99436b72201490,0x4592b0e4940e99d3,0x7242770e421211b5,0x245c133431140220,0x681df040645372df,0xb50b5303080e3284,0xb16b871817871330,0x110041e343383816,0x4110b54510b1e010,0xf0b04338114145e1,0xb0e02b01e100ad3d,0x12b0e100b872df02,0x2b1e02b0012b100,0x9bd3df9933112b1e,0x991b51b595c9982e,0x77902205c10f7171,0x592920c613317292,0x4466887617671151,0x661b1b2b6bb61331,0x422470e278876767,0xdb92422b2b0b0b0e,0x72271e4717115154,0xb844133431144226,0x2b42b92422b662b7,0x71e471711515493b,0xb133431144228722,0xb65b65b72898fd43,0x767887667661b1b2,0xb57c0b0b0e644874,0x8481df448381df41,0x86481b530fab0b5b,0x1b51b560dc0ab667,0x16b1667161767133,0x2e07c604680e40e6,0x10104001b545404,0x4ab4800cc4010101,0xb6b1e1003b0b3b0b,0x7b0e10beb0b56b50,0xf6b0bebaa17b1aa1,0x10b556b50b0b703d,0x94944997c99abab1,0x171050592b92b0e4,0x1442287242772e47,0xb99fd9943b133431,0x293b998993b0e93,0x65c3b7171993b902,0x3313317292779944,0x1830bab0b80e3030,0xe3413311e30e8414,0x448b9c2df65b8341,0x302e37b422c4212,0xdf6b41410b90b93,0xe34133133a2f6be8,0xbb7b8b2416b6b341,0x710b50b580113df0,0xe4186b16b0e83371,0x242cac2df86b4880,0x50b580213df0bb7b,0x6b16b8338871710b,0xb0c2c86b4880e418,0x80c252df0c80c1e4,0xd0e8bc2dffc0e877,0xc8b8fb4224fc8449,0xdf8b8118a88b88b0,0x62211443af0e8cc2,0x36b2c6b636b16b7,0x3e31338e10b44a3e,0x11e01e11e01e13e0,0xe11e31e10b440b1e,0xd3df3b01e13e302f,0xb443b40e042e0c,0x10101332e01011e,0x10e02e3c03df3433,0x1140e10b44a141e0,0x3e1841140e1f92df,0x643343d03df844c4,0x711b51b56692920c,0x13311e472728871,0x80c1b51b50e02020,0x8478278723e02121,0x2dfa0c0010010048,0xf81dd3df142478dc,0xdf4c12c82742ec2d,0xe012fc2df090ed3,0xe18a1b51b50e0202,0xe1447272111d2df5,0xb411a4a44004b4b5,0x51df4422443d2dff,0x1011e04c46b6b4a,0x1c1c1b51b50b0f0e,0x5d2df0021211bf0,0x3e01001122172720,0xb1e11e01e11e01e1,0xfe11e0b1e10b440,0x92920c61e146b480,0x4242887171252566,0x587d92925613312e,0x54412121e571713e,0x20c8b4427b813315,0x8b871711b51b5929,0xb2b13311e4121288,0x11b51b58b2b72722,0x812122b2b8b2b717,0xa402021e01331411,0x422811489e11b545,0x303340e3fd3df1e1,0x4141390b90b90e30,0x4303034363f6a2df,0x4472df2fb3341331,0x2df472df285b2426,0x3df3013df285b8ba,0xf75a2df92662df0e,0xdf3113df12728d2d,0x29d2df92762df1e3,0x3e010e03213df920,0xe10b44914572df4,0xb41140e17a2df114,0x433313df4c43e18,0x2e00b449572df40e,0x433413df4c41e04,0x49004042e02e3df9,0x13030115e01010b4,0x13e3df2e3e03df34,0xf904c142c4872428,0x9449004042e04e3d,0x85e0db1df4010101,0xf9014c04011042c4,0xb449004042e05e3d,0xdf13030115e01010,0x2441b5b7c4ad4f03,0x1b0c7cab0b5b8524,0x99cc0b450f485242,0x94494b490e40e97c,0x5e41b41b444d0df4,0x440b0b4450f4843b,0x4042e07c904cc3b,0x30115e01011b4490,0x4b70df4013df130]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:=[[w2,w4,w3,w0,w9,w19,w1,w5],[w2,w4,w3,w0,w9,w69,w1],[w2,w4,w3,w0,w9,w205,w1,w5],[w2,w4,w3,w0,w9,w353,w1],[w2,w4,w3,w0,w131,w1],[w2,w4,w3,w0,w132,w1,w5],[w2,w4,w3,w0,w132,w5],[w2,w4,w3,w0,w152,w1,w5],[w2,w4,w3,w0,w339,w1,w5],[w2,w4,w3,w0,w340,w1,w5],[w2,w4,w3,w0,w202,w1],[w2,w4,w3,w0,w133,w344,w1,w5],[w2,w4,w3,w0,w57,w19,w1,w5],[w2,w4,w3,w0,w566,w1,w5],[w2,w4,w3,w0,w153,w1,w5],[w2,w4,w3,w0,w344,w1,w5],[w2,w4,w3,w0,w24,w1,w5],[w2,w4,w3,w0,w19,w38,w1,w5],[w2,w4,w3,w0,w19,w156,w1,w5],[w2,w4,w3,w0,w19,w15,w5],[w2,w4,w3,w0,w19,w45,w5],[w2,w4,w3,w0,w154,w1,w5],[w2,w4,w3,w0,w246,w1,w5],[w2,w4,w3,w0,w348,w1,w5],[w2,w4,w3,w0,w38,w1,w5],[w2,w4,w3,w0,w350,w1,w5],[w2,w4,w3,w0,w351,w1,w5],[w2,w4,w3,w0,w69,w1,w15],[w2,w4,w3,w0,w69,w1,w45],[w2,w4,w3,w0,w69,w1,w582],[w2,w4,w3,w0,w156,w1,w5],[w2,w4,w3,w0,w576,w1,w5],[w2,w4,w3,w0,w352,w1,w5],[w2,w4,w3,w0,w355,w1,w5],[w2,w4,w3,w18,w57,w1,w5],[w2,w4,w3,w9,w38,w1,w5],[w2,w4,w95,w0,w11,w1,w5],[w2,w289,w7,w3,w0,w1],[w2,w290,w3,w0,w9,w1,w5],[w2,w186,w7,w3,w0,w1],[w2,w56,w7,w3,w0,w1],[w2,w56,w3,w10,w0,w1,w5],[w2,w56,w3,w0,w29,w1,w5],[w2,w56,w3,w0,w9,w1,w5],[w2,w56,w3,w0,w1,w172,w5],[w2,w56,w3,w0,w1,w15,w5],[w2,w56,w3,w0,w1,w45,w5],[w2,w486,w3,w10,w0,w1,w5],[w2,w40,w6,w7,w0,w1],[w2,w40,w6,w3,w10,w0,w1,w5],[w2,w75,w6,w3,w0,w1,w5],[w2,w188,w6,w3,w0,w1,w5],[w2,w98,w8,w6,w3,w0,w1,w5],[w2,w98,w8,w6,w3,w0,w5],[w2,w98,w6,w3,w0,w1,w5],[w2,w13,w8,w3,w0,w1,w5],[w2,w13,w8,w3,w0,w5],[w2,w13,w6,w7,w3,w0,w1],[w2,w13,w6,w3,w49,w0,w1,w5],[w2,w13,w6,w3,w0,w11,w1,w5],[w2,w13,w6,w49,w0,w1,w5],[w2,w53,w6,w3,w0,w1,w5],[w2,w85,w3,w0,w1,w5],[w2,w63,w6,w3,w0,w1,w5],[w2,w8,w6,w7,w3,w0],[w2,w8,w6,w7,w3,w0,w1],[w2,w8,w6,w3,w119,w0,w1,w5],[w2,w8,w6,w3,w119,w0,w5],[w2,w8,w6,w3,w10,w0,w5],[w2,w8,w6,w3,w0,w24,w1,w5],[w2,w8,w6,w3,w0,w24,w5],[w2,w8,w6,w3,w0,w11,w1,w5],[w2,w8,w6,w3,w0,w11,w5],[w2,w6,w20,w0,w11,w1,w5],[w2,w6,w117,w3,w0,w1,w5],[w2,w6,w30,w7,w0,w1],[w2,w6,w7,w3,w10,w0,w1],[w2,w6,w7,w3,w0,w50,w1],[w2,w6,w7,w0,w11,w1],[w2,w6,w3,w82,w0,w1],[w2,w6,w3,w64,w0,w1,w5],[w2,w6,w3,w62,w0,w1],[w2,w6,w3,w238,w0,w1],[w2,w6,w3,w10,w0,w97,w1,w5],[w2,w6,w3,w10,w0,w11,w1,w5],[w2,w6,w3,w0,w37,w1],[w2,w6,w3,w0,w29,w1,w5],[w2,w6,w3,w0,w18,w1,w5],[w2,w6,w3,w0,w336,w1,w5],[w2,w6,w3,w0,w153,w1,w5],[w2,w6,w3,w0,w24,w1,w5],[w2,w6,w3,w0,w19,w1,w5],[w2,w6,w3,w0,w38,w1,w5],[w2,w6,w3,w0,w69,w1],[w2,w6,w49,w0,w1,w5],[w283,w4,w7,w3,w0,w1],[w284,w4,w3,w0,w1,w5],[w183,w4,w7,w3,w0,w1],[w144,w4,w3,w0,w9,w1,w5],[w144,w4,w3,w0,w1,w15,w5],[w36,w4,w6,w3,w0,w1,w5],[w36,w4,w3,w80,w0,w1,w5],[w36,w4,w3,w0,w9,w1,w5],[w36,w6,w3,w0,w1,w5],[w184,w4,w3,w10,w0,w1,w5],[w68,w4,w6,w3,w0,w1,w5],[w68,w4,w3,w0,w1,w15,w5],[w68,w6,w3,w0,w1,w5],[w124,w4,w6,w3,w0,w1,w5],[w124,w4,w3,w0,w9,w1,w5],[w124,w6,w3,w0,w1,w5],[w4,w13,w3,w0,w9,w1,w5],[w4,w6,w7,w3,w0,w9,w1],[w4,w6,w3,w0,w31,w9,w1,w5],[w4,w6,w3,w0,w27,w1,w5],[w4,w6,w3,w0,w34,w9,w1],[w40,w6,w3,w0,w9,w1,w5],[w40,w6,w3,w0,w1,w15,w5],[w13,w42,w6,w3,w0,w1,w5],[w13,w6,w3,w0,w9,w1,w5],[w13,w6,w3,w0,w1,w15,w5],[w13,w6,w3,w9,w1,w5],[w42,w6,w3,w0,w9,w1,w5],[w8,w23,w6,w3,w0,w1,w5],[w8,w23,w6,w3,w0,w5],[w8,w6,w3,w0,w9,w1,w5],[w8,w6,w3,w0,w9,w5],[w8,w6,w3,w0,w15,w5],[w6,w20,w3,w0,w9,w1,w5],[w6,w20,w3,w0,w1,w15,w5],[w6,w93,w3,w0,w9,w1,w5],[w6,w30,w3,w0,w9,w1,w5],[w6,w7,w3,w44,w0,w1],[w6,w7,w3,w0,w9,w1],[w6,w7,w3,w0,w1,w15],[w6,w3,w95,w0,w1,w5],[w6,w3,w239,w0,w1,w5],[w6,w3,w10,w0,w27,w1,w5],[w6,w3,w10,w0,w9,w1,w5],[w6,w3,w0,w31,w9,w1,w5],[w6,w3,w0,w27,w1,w5],[w6,w3,w0,w34,w9,w1],[w6,w3,w0,w9,w11,w1,w5],[w6,w3,w0,w9,w171,w1,w5],[w6,w3,w0,w11,w1,w15,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 754) (nx := stop_x_6) (decHints stop_P 5422 [0xad2df78a2df6e3df,0x8b313df44120240,0x5004042e07e3df3b,0x8b44e0101000b54,0xe3df48b481303011,0x3df44120279a2df8,0x42e09e3df908b41,0x115e01010b545004,0x1e13e048b4813030,0x440b1e11e01e11e0,0x1e300fe11e31e10b,0xb51b52e0202001e1,0x2c4842429e189a91,0x5e15e01e13e07e14,0xc4802fe189a9a449,0x90e0ae3df905e142,0x21991b51b50090e0,0x120211042421e021,0xdb4924240e4b1001,0x2121441b41b54545,0xfb44b03df82e4fb4,0xfbfb133112421144,0x94b4940e9be3df99,0x4212411b41b54545,0x2421144fb1e4fb42,0x1e13e0133431141,0xb440b1e11e01e11e,0x46b00fe11e0b1e10,0xb1b29898fd1e146b,0x815b45b464bd2df5,0x5255924244b54b8b,0x1e52121551b45252,0xe0133112214fb48,0x40e11b7471402021,0xf41e1cd2df1143e1,0x913141e142286d0d,0x9981e93b93b99fd9,0x71991b21b23b993b,0x21b1b942425c3b71,0x924240e4b1331429,0x41b2424230f4db44,0x44fb4482e471710e,0x7b7b133142421b1b,0xde3df742418ed2df,0x7d8b78b2fd2df898,0xb8b88228b8bee3df,0xdf8b10f77553b3b8,0xb8b4b4b448b8b0e2,0x45db44b44b44b4b8,0x42e2dffb4770e455,0xb6b49d4fb0e42824,0xb56692923e8b4fb6,0xdf6b9d7171661b51,0xb8b4412126b8b3e2,0x2921e8b133171178,0x1b51b57d10f8b8b9,0xb10f717110fd92df,0x2712128b8b6e2df8,0xc8b92925a133172,0x17155a581e575755,0x271212557e2dfa57,0x402021e0aa133172,0x81e1ccf5e11b545a,0x210e03e17227114,0x140e11b545141102,0x2273e1ae2df1143e,0x1402020013141e17,0x1e1be2df5e11b747,0xfe3df3b03e17227,0xb50b53b3b8082e,0x10146b46b01011e,0xb44b0404b44b4b0e,0x133440b40b54545d,0xb1e4844fb7471714,0x10e046bfb1416b6,0xfb7e10b50b510b1e,0x180e146b40e6b317,0xb98b990f3df99118,0x11b51b595c980e98,0x2702020e5c10f717,0x5db4020200133172,0x2700484e01011b54,0x1f3df90e0100172,0x1011b545004040e,0x4011072275e0401,0xb4492424b44b4b13,0x10e41b2424230f4d,0x27744fb4482e4717,0x4b54b7b7b1331724,0xe2dffb5774540e54,0x4fb48645775755d,0x420240e02f3dfdb,0xf2df0041101a40,0x2e01411048121120,0x4040e011003f3df6,0x4072e0411972df0,0x390df40e10b13df1,0x5e15e05e13e04011,0x1c13dfae11e31e0b,0x4042e07c902e35e,0x13df4e01011b4490,0xcc0401104490df4d,0x40b5e15e05e13e01,0x5e1f13dfae12e0b4,0xe13e046b46b4e1df,0x5510b5e15e00e103,0x5e1470dfae12e0b4,0x62df647b47b470df,0x11e61b61b560dc00,0xc14466ef0df7b515,0xa1b55e046b0f416c,0x4611023df5e1aa1b,0x42e07c605e14456,0xf4e01011b453b004,0xc0401104b0f4123d,0xb51b0ea3e010e01c,0x3b07e14656447e11,0x1b3b00dc0dc2e0fd,0x46460e01011b3b,0xb44b04040e4b1001,0x1b41b45e13df4dbd,0xb1e4b0f0e4515144,0xc61cc417b7b464f,0x76761b51b562bdc6,0xb66b0b4466887a68,0x3df5e00b3e046840,0xb2e0683df2e058,0x842df5e0853df5e,0x7bd0f7b5e07e0b3e,0xf53df00783df7af,0x2923c27b131df1b6,0x550e80f883df2e5,0x22a20a64b4b6022,0x3df80fa2ba550330,0x9262aa423df5ea32,0x1d0dfa83df662e52,0x23df01b1b0055055,0xdf2e65503306226,0xdf25b0ea66a82f98,0xb9b0dfc83df6cd83,0xdf0b33da053dfdd4,0xdf6926c7b2d6a23,0x9b0dfb83df9262b6,0xec66e3f663d1e60c,0xe360b66aa66153df,0xe6923df66c0b0b60,0xb0df7b667b9b0df0,0xc0e60c52625b6929,0xe600653c560666c6,0xd7b660060e3606c0,0x5b6c5bf83df5b662,0xdf0e6c76f193df6c,0xc3b6c6c3b6c6c393,0x3df4b0e26c6c13f6,0x626c61b1be02df43,0x2bd32df2d332df22,0x1b9cf4b4b233df2b,0xa6b0b622df2d0b1b,0xdd23df5e1dfa6c0e,0xcccc0e0b48f66c62,0xdf093df13f13f60b,0x13f3b5b613f3bb60,0x3fa13f13f3b293df,0x493df13f13f6a3b1,0xb3b3b0b13f613f3b,0xdf671f262b23df60,0xbf02dfa6533dfe23,0x2df0b6f4fcc0b0e1,0x3df6aeaff23dfac3,0x612df671f333df03,0x522df0bccf4fcc0b,0x23df0b6aa133dfa6,0xb0b6cc0e0bf4faac,0x3b503b000f7b3b00,0xb3b693df7b3b0e0b,0xb7b00b2b3b593df3,0x57b0e00b0bc53df0,0xdf337b0b0b00a53c,0xb0b0b88fa2e0b432,0xbc23dfd23df0b0b2,0xdf1ea7ba0b0ba0e0,0xf0a56793df2b56e1,0x6e23df4b1b2b6a21,0xf05cc0ba1b60f7ba,0xb1b4b608ba05a93d,0xf6cc0ba7b6133df4,0xf560f62b7a3df660,0xdf66c93df660f660,0x6f0e60a0e660fb93,0x6660f7b66532df6b,0x33df2e62b6e32dfa,0xf7ba666b66533df4,0x890df52926c2a660,0x4b0e6cd93df3d6c5,0xc2661b221b05504b,0xb4b2b2b03306c226,0x2d6c6c733df6c3d4,0x7b7b662d833df3d,0xf93df2e0e93dfbe,0x2ea4b4ba0e0a6e,0xc33df4e02bf5e0a,0x4bab0df4bd33df2e,0xa3dfa3c0e52927e0,0xfc0dfaa3dffc0df9,0xb001b0653c53c055,0x330032df22f33df1,0xf043dfa4b4b65560,0x43dfaa6a62ea143d,0x3b3b3ba3df3b3aa2,0xb0b30b0b30b3b0b,0xb3b31b3df3b3a3a3,0xe0b943df0b0b0e33,0x43df7bab81df1ea0,0xbc23dfae0b7b17f5,0x43dfaa1e0b0e31e0,0x3000fca3df300ea6,0x1e32b3df30b0b350,0x3df00e33b333b3df,0xa000b0bd53df0ba4,0x2b2b7b03c578f500,0xbd23df1e0b30b7b,0x3df0b330b330b2e3,0xb7e1df3a33a3aa74,0xdf5b3df2b58af337,0xcdecacdacd05ae90,0xdfda3df30b1b221b,0x3df9292aecabbe90,0xeaec0eacde90df4b,0x3df1b21b20ea21f0,0xaa0df2eaececaaf2,0xc30b0ba6061dfec6,0x622622ea3df0b33e,0x61b60e261e27b3df,0x30e6b43df1b63d1b,0xe61be3f0e61b67b,0xc3df1e32237b6aec,0xdfdb3df2eb3df4b1,0xdfb4f64ba23df780,0xdf50f1b2233df822,0xdf1b221b471dfb43,0xf30f59f780dffa3,0x92780df50fab3df5,0x780df2fb3dfcb3df,0x3f6923df30f50f92,0x722df9a0df7b0e69,0xf333df033df30f7b,0xb21b2343df230f30,0xa91dff43df1b30f1,0x9a0df543dfecaeca,0x50b330bbdbd93f3d,0xf4b050a0df0c3df0,0x222df55f33df812d,0x43df8b1b043df08b,0x3df30bec22e43df7,0x3dfaecabb0a0df0b,0xeca8b92920a0dfbb,0xe33df712dff43dfa,0xf66a21f122dfecec,0xa1b143dfecaa133d,0x3dfaa0e6a6a1ba1b,0xb33ec30b0b2ea64,0xe060e03f3df0050,0x4b0503e60602c3df,0x4b0e064b1e0502df,0x6692629d3df69255,0x1e61b61b62b0d62b,0x5503300220550220,0xbe0a002b62b62b2b,0x2e0a4e032e07c3df,0xa53df5e01e3a31ea,0x37bab2e37e032e0,0xe37b30309c3df7b3,0xe37b0b7b0b0e7b0,0x3c7b507b37b07b0,0x1e32b1e37b7b507b,0x2b00ad3df000b02b,0x3df1e0bc3df2b0e0,0x2b2e04e0b000b0ac,0x2e03c2b2e02b02b0,0xf000e52b337b002b,0xdc3df2b006d0cc3d,0x3df8b02b0502b6d0,0x2ba7b0aa08b6d0ec,0x3dfa3c55243df3ca,0xb0a61f8ba643df74,0xdf08b03c8c3c7b02,0x3c2b7b2b7b0e04f1,0xe05003c58b5953df,0xe0b8e032e0fc3df7,0x51e306fe01e30b31,0xbc2bd3df2d3df925,0xc2bbc2bbc3d3df92,0xf1b881df1b623dfb,0x3c3c0e5252bc843d,0x7b7b660330550220,0xdf2e05d3df7e0500,0x7e0b2e00b4e06d3,0x5002b62b6de03c6e,0x8d3df2e07d3df9e0,0xb6b0b1e010e011e0,0x2b7b2b7b04fe07e0,0xf37b07b562b0e3df,0xb0037b2c7b01e3d,0xb4e036e0cd3df3e0,0xfe01e30b31e01e0,0x20dd3dfa2e03e30,0xc00202ae3dfed3df,0x2020aa1ba1ba0e02,0xb524b200653df1e0,0x4b921e4b555e04b4,0xdf4b2c924b2be3df,0x33df4ba33df4b633,0xd43df1b4b1b4b1bb,0x53dfad2b2020552c,0x4bad4b2c552b2b7,0xb6920e60c0330022,0x62620e6dddd92625,0x1b21b203f7b50506,0x4b00a003304b0e6,0xa4ba060ce3df0202,0x63e060e0aa1b51b,0x6d0df4b1e0853df0,0x304b1e04b22e53df,0x20f4b921e4bdb4b0,0xe4b30f4b50f924b2,0xf30f4b1b21b24b20,0x4b2b2b50502b4b30,0x4b4bb4f4b650f64b,0xb7b03301b2621b1b,0xe3df928b6e3df557,0xf8b8b928b20f3dfd,0xf1bf33df8b8bee3d,0xe52528be43df1bf6,0x28b8b953df8b3c0,0x8b8b0330554b4b02,0x4b02002f3df4b0a0,0xaa4b08b02021f3df,0xe020200aa1b4b1b,0x8b004b8b1e0a53df,0x7e3df3e055e0522,0xe01e0b4e0fe3df8e,0x7b4b7b02fe03e0b1,0xb62b552b0e51e04b,0xf2b660f2b4f3df2,0xfa60f60f2b5f3df6,0xf70f2e6553ca2b21,0xc66a6a670f70f670,0xc53ca53c53c5aa53,0xaa62b62b62b653c3,0x5e05e13e0a21f21f,0x3dfae11e31e0b5e1,0xe01e13e02e35e106,0x2fe189a9a4495e15,0x5e13e05e142c480,0xae12e0b440b5e15e,0x46b8e1df5e1163df,0x1212020e07c9046b,0x2c45e04101490021,0x192e0fd904c0400,0xe0441e0119900911,0x3e254559550e9593,0x31e2dc94b9dc92b9,0x463df330e291e41e,0xe422941411914193,0x63df340e20e40e30,0x494002213e299337,0x3df340e24332230e,0x4b94b50e95b93386,0x92b9a63df1e39e29,0x2d63df294b9b63df,0x1e22b4b4b2b1e31e,0x21e31e21e3e63df3,0x76656592b960c61e,0xb64466887a5f6876,0x70e5995546846b66,0x5650550e01e25775,0xe967579056065656,0x80e9556500d1fbc1,0xf10f1e9009779799,0x1e0965c10f9779e9,0x2029605500e595b9,0xf002b90922b292b0,0x3df969603c55473d,0x90933fbc9673df57,0x505e41df03c5007b,0x2b62b603c003c050,0x5995505c5c0062b0,0x5501e2db9577570e,0x7705301e2dc52b50,0xe9553522000e2944,0x7749400477470e40,0xe2400220e342274,0xe595b903b73df04,0x2f2bbe3df92b1e2,0x73df055003303e29,0x301e2d73df292b9c,0x3003c01e2505003,0xb626262e203301e2,0x990e66b6db4b2e62,0x3b6eb6b06603b3b6,0xb2b003b3b0e0db6b,0x52beb53b2b2b7b02,0xb6b1e3b33eb3b52b,0x3b330e3b55eb53b3,0xbac7b7bdc1dfeb0e,0x20c290c69693300e,0x595995696969690e,0x5969483df1e31e29,0x1e237b330e299559,0x3b03b94b9092b0e0,0x3b3399870df2e909,0xe9870df9900996b9,0xe02b01e33e0eb3b1,0x220642df090604b0,0xe7c0e091e0942df,0xf00a8f060e07c7c5,0x6f080f80f3e0583d,0x2df0ce3df0e01c06,0xe080f22080f22054,0x1df0e050e1c0e091,0x8f80f00683df00b9,0xf566ecf6623b6006,0x699212dfac657a3d,0x664d4d66732df65b,0x67c69676f142df3b,0x69669291df66c6c9,0x666b66093dff83df,0x2b60663b652f7bac,0x699312df0664f3df,0xe360832df2263b3b,0xf0e692b6242df060,0xdf393df64b0e6912,0xaca93df666b66493,0x1df66c63b652f7b6,0x2f7b6c6c3b67b667,0xdf5db93df0fd81f5,0x998cf0012df5d5f3,0x932df0e20e6c226c,0x2df0e32d0a32df6c,0xfd90bffd342df0f3,0x6f6cfd0e6cfd981f,0x3df1c1c2d2d6c6c7,0x2f61e3baaf6c2d59,0xc6c93df793df67c1,0xdf66c60e3b112dfa,0x2df3b652f7b06632,0x2e97c97c442df004,0x93b93b97c7c97c7c,0xf6c6cacfb1df99ac,0x52f5c5c693df3b0c,0x3df3b96c9893df3b,0xb5c5c3b952f5c999,0x92297c6902b90993,0xb903309221a3df0e,0x5957c99d3f4b0e92,0x6b993a3df2a3df99,0x93b5c4a3df595ac9,0x3b995b95a3df3b3b,0xc3e294d4d996a3df,0xf1c3dfd83df1c551,0x3bcf2e329b12dfc3,0x247feb3df22e22df,0x1c92e2fd193df93e,0x3df3ca3dfae1df22,0xc5e2323771df22ea,0xb83df1cfafda3df1,0x9f33b56f37ffa3df,0xf91c0e2922df3b34,0xfb3df9e83df9091d,0xc91c9333b957f55f,0xbfd9fd9293dffd91,0x1df1c0b3df1c9333,0x3b49f33ba3df3bc9,0xb602b2b0223b333b,0xf9eb3df1a3df64b4,0xacff12dfd12df920,0x22df0c22df1e3029,0xdf5b7c7c393df7cf,0x2ac92e27c5b5b2a3,0x262232b3dfbe1df2,0xf93e26b3df3358f2,0x3dfac1e232339b3d,0xfab3df6ace81df4b,0xf9fb3df90a3df689,0x349f33be12dfc12d,0x7c697c97cb22df3b,0xf7c97c97c69493df,0x7c95b99b60df3a3d,0xac6acbb3df69333b,0x331b3df3b0c1df99,0xe3b333b60e23b49f,0xc0e2949f338b3df0,0x3df1cf81df5b3df1,0x2a12dfb3fdb3dfc8,0x1c91cd22df2e323b,0x1e31e2fd29fd9fd9,0x31e23bf1c0c3df1c,0xd71df2e21e33b3df,0x651e6006901e21e3,0x2b2208c2b060e06,0xd2b002b63e062e,0xe053e1c001c902b,0xf0d00e2000d220bc,0xd0e02c3df2e019,0xc2b002b92e02b2b0,0x220e0acac2bac2ba,0x4c3df002b2202b06,0x5c3df9004b030e0,0xb1e0ea0df1e02b0e,0xac0ac9002b0e00d2,0xdf4b000e2ac55bac,0xf3df9008bf6002f3,0x204d1df3d1df001,0x7c3df0e00e2abf2e,0xb1e0203022002200,0x33e0b052e00b2e00,0x2e0ad3df5e00b0b3,0x1cf5e0cc3df6e03,0x37b0e032e0bc3df0,0x583df003b3b0e5f3,0xb693df7b0f5f2b2b,0xf4a3df3ba9f2b2,0xb3df2b3df3b52b2b,0xb02b03303b43f331,0xf0bc3df2b4c3df07,0x8f0d1dffc1dfec1d,0xc3df2b06f1df030e,0xdf02b02b02bb7f0d,0x37b0e02cf2b037c3,0x3b02b1e38c3df2b3,0x1df1c3b683df003b,0x33b99f3b593df059,0x353300f2e33b3df,0x302b1df0ac3df033,0xf5d08f1df3033030,0x3303305df9f0ec3d,0xa4e0e71df8e30330,0xaa9aa9a69a6052e0,0x202ce03f3df7e09,0xe02b62b64e02020e,0xe01e2a29a9a0500f,0x3df7e03e21e01e21,0xe01e21e03e20e01f,0x3df620e696961e21,0xe3262e237b6b5f0e,0x22e696962262e21,0x262e237bc7f6602b,0xf37b223362e20330,0xdf91a3df67f893d,0x26b3df0c5a3df938,0x238c3df2b22b02b0,0x20330290e2334b4e,0x783df233fd3df90e,0x995b996969691df9,0xf61e31e27b3df295,0x93c3df6251df1e3d,0x39c3df31e2bb1df9,0xe21e33e21e37e21e,0x4b9993df7b02b901,0xa3df903b909031df,0xdf9b3df9870df996,0x2b04b09d6f338b3,0x90e069f004c3df,0xb2e039b002b0302b,0x3df5c0300e34b337,0x54ba93df6691e3fd,0xfbb3df94b99a3df5,0x7b2b664b4b606092,0x8b4b1e02b2bdc3df,0xdf4b4b8b4b029200,0x37e3df04b4b226e3,0xdf903e955990334b,0x2b2b5c2b92b905c3,0x3df6d5c0e98b96e0,0x33939e3df099228e,0x5d9aa3dfa70df5d0,0x2c3df0558b0c3df9,0xec3df8b5d5dbc5d0,0xdf8b5d4b4b008b8b,0x8b228b8b228b2ee3,0xe0338b3fe3df05d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 913 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w55,w2,w4,w3,w0,w5],[w55,w2,w6,w3,w0,w5],[w207,w2,w4,w7,w3,w0,w1],[w249,w2,w4,w7,w3,w0,w1],[w58,w14,w2,w4,w3,w0,w1,w5],[w58,w12,w2,w4,w3,w0,w5],[w58,w26,w2,w4,w3,w0,w1,w5],[w58,w2,w4,w20,w3,w0,w1,w5],[w58,w2,w4,w7,w3,w0,w1],[w58,w2,w4,w3,w0,w11,w1,w5],[w109,w12,w2,w4,w3,w0,w1,w5],[w362,w12,w2,w4,w3,w0,w1,w5],[w135,w2,w4,w3,w0,w9,w1,w5],[w135,w2,w4,w3,w0,w1,w5],[w87,w12,w2,w4,w3,w0,w1,w5],[w87,w2,w4,w3,w0,w9,w1,w5],[w87,w2,w4,w3,w0,w1,w5],[w71,w2,w4,w3,w0,w1,w5],[w71,w2,w6,w3,w0,w1,w5],[w120,w12,w2,w4,w3,w0,w1,w5],[w120,w2,w4,w3,w0,w1,w5],[w157,w2,w4,w7,w3,w0,w1],[w14,w12,w2,w4,w3,w0,w1,w5],[w14,w26,w2,w4,w0,w1,w5],[w14,w47,w2,w4,w0,w1,w5],[w14,w25,w2,w3,w0,w1,w5],[w14,w48,w2,w4,w0,w1,w5],[w14,w17,w2,w4,w3,w0,w1,w5],[w14,w33,w2,w4,w3,w0,w1,w5],[w14,w2,w104,w3,w0,w1,w5],[w14,w2,w4,w20,w0,w1,w5],[w14,w2,w4,w7,w3,w0,w1],[w14,w2,w4,w7,w0,w1],[w14,w2,w4,w3,w10,w0,w1,w5],[w14,w2,w4,w3,w0,w29,w1,w5],[w14,w2,w4,w3,w0,w9,w1,w5],[w14,w2,w4,w3,w0,w1,w172,w5],[w14,w2,w4,w3,w0,w1,w15,w5],[w14,w2,w4,w3,w0,w1,w45,w5],[w14,w2,w4,w80,w0,w1,w5],[w14,w2,w4,w96,w0,w1,w5],[w14,w2,w56,w3,w0,w1,w5],[w14,w2,w6,w3,w0,w1,w5],[w66,w2,w4,w3,w10,w0,w1,w5],[w66,w2,w4,w3,w0,w1,w5],[w210,w2,w4,w3,w0,w1,w5],[w175,w2,w4,w3,w0,w1,w5],[w12,w26,w2,w4,w3,w0,w1,w5],[w12,w16,w2,w4,w3,w0,w1,w5],[w12,w47,w2,w4,w3,w0,w1,w5],[w12,w51,w2,w4,w3,w0,w1,w5],[w12,w25,w2,w3,w0,w1,w5],[w12,w48,w2,w4,w3,w0,w1,w5],[w12,w17,w2,w4,w3,w0,w1,w5],[w12,w2,w36,w4,w3,w0,w1,w5],[w12,w2,w4,w483,w3,w0,w1,w5],[w12,w2,w4,w6,w3,w0,w1,w5],[w12,w2,w4,w20,w3,w0,w1,w5],[w12,w2,w4,w168,w3,w0,w1,w5],[w12,w2,w4,w30,w3,w0,w1,w5],[w12,w2,w4,w7,w3,w0,w1],[w12,w2,w4,w3,w196,w0,w1,w5],[w12,w2,w4,w3,w80,w0,w1,w5],[w12,w2,w4,w3,w96,w0,w1,w5],[w12,w2,w4,w3,w10,w0,w1,w5],[w12,w2,w4,w3,w10,w0,w5],[w12,w2,w4,w3,w0,w37,w1],[w12,w2,w4,w3,w0,w9,w1,w5],[w12,w2,w4,w3,w0,w57,w1,w5],[w12,w2,w4,w3,w0,w11,w1,w5],[w12,w2,w6,w3,w0,w1,w5],[w67,w2,w4,w3,w0,w1,w5],[w254,w2,w4,w3,w0,w1,w5],[w373,w2,w4,w3,w0,w1,w5],[w257,w17,w2,w4,w3,w0,w1,w5],[w77,w2,w6,w3,w0,w1,w5],[w215,w2,w4,w3,w10,w0,w1,w5],[w26,w51,w2,w4,w3,w0,w1,w5],[w26,w90,w2,w4,w3,w0,w1,w5],[w26,w25,w2,w3,w0,w1,w5],[w26,w17,w2,w4,w3,w0,w1,w5],[w26,w33,w2,w4,w3,w0,w1,w5],[w26,w2,w4,w6,w3,w0,w1,w5],[w26,w2,w4,w3,w10,w0,w1,w5],[w26,w2,w4,w3,w0,w9,w1,w5],[w26,w2,w4,w3,w0,w57,w1,w5],[w26,w2,w4,w3,w0,w1,w15,w5],[w26,w2,w4,w3,w0,w1,w134,w5],[w26,w2,w4,w3,w0,w1,w45,w5],[w26,w2,w6,w3,w0,w1,w5],[w22,w2,w4,w7,w3,w0,w1],[w61,w2,w4,w30,w3,w0,w1,w5],[w61,w2,w4,w3,w0,w1,w5],[w84,w2,w4,w3,w0,w9,w1,w5],[w16,w51,w2,w4,w3,w0,w1,w5],[w16,w25,w2,w3,w0,w1,w5],[w16,w17,w2,w4,w3,w0,w1,w5],[w16,w2,w4,w6,w3,w0,w1,w5],[w16,w2,w4,w7,w0,w1],[w16,w2,w4,w3,w10,w0,w1,w5],[w16,w2,w4,w3,w0,w9,w1,w5],[w16,w2,w4,w3,w0,w57,w1,w5],[w16,w2,w6,w3,w0,w1,w5],[w43,w2,w4,w7,w3,w0,w1],[w100,w2,w4,w20,w3,w0,w1,w5],[w100,w2,w4,w3,w0,w1,w5],[w218,w17,w2,w4,w3,w0,w1,w5],[w111,w2,w4,w7,w3,w0,w1],[w47,w17,w2,w4,w3,w0,w1,w5],[w47,w33,w2,w4,w3,w0,w1,w5],[w47,w2,w4,w7,w3,w0,w1],[w47,w2,w4,w3,w10,w0,w1,w5],[w47,w2,w4,w3,w0,w9,w1,w5],[w47,w2,w4,w0,w11,w1,w5],[w433,w2,w4,w3,w10,w0,w1,w5],[w51,w17,w2,w4,w3,w0,w1,w5],[w51,w33,w2,w4,w3,w0,w1,w5],[w51,w2,w4,w7,w3,w0,w1],[w51,w2,w4,w3,w80,w0,w1,w5],[w51,w2,w4,w3,w10,w0,w1,w5],[w51,w2,w4,w3,w0,w9,w1,w5],[w51,w2,w4,w3,w0,w11,w1,w5],[w272,w2,w4,w3,w0,w9,w1,w5],[w90,w17,w2,w4,w3,w0,w1,w5],[w90,w33,w2,w4,w3,w0,w5],[w90,w2,w4,w7,w3,w0,w1],[w90,w2,w4,w3,w80,w0,w1,w5],[w90,w2,w4,w3,w0,w9,w1,w5],[w90,w2,w4,w3,w0,w11,w1,w5],[w163,w2,w3,w0,w1,w5],[w25,w2,w20,w3,w0,w1,w5],[w25,w2,w30,w3,w0,w1,w5],[w25,w2,w7,w3,w0,w1],[w25,w2,w3,w10,w0,w1,w5],[w25,w2,w3,w0,w11,w1,w5],[w142,w17,w2,w4,w3,w0,w1,w5],[w142,w2,w4,w3,w0,w1,w5],[w437,w2,w4,w3,w0,w1,w5],[w113,w2,w4,w7,w3,w0,w1],[w48,w2,w123,w4,w3,w0,w1,w5],[w48,w2,w167,w4,w3,w0,w1,w5],[w48,w2,w4,w7,w3,w0,w1],[w48,w2,w4,w3,w10,w0,w1,w5],[w48,w2,w4,w3,w0,w170,w1,w5],[w48,w2,w4,w0,w11,w1,w5],[w180,w2,w4,w3,w0,w1,w5],[w114,w17,w2,w4,w3,w0,w1,w5],[w114,w2,w4,w3,w10,w0,w1,w5],[w114,w2,w4,w3,w0,w1,w5],[w17,w102,w2,w4,w3,w0,w1,w5],[w17,w2,w81,w4,w3,w0,w1,w5],[w17,w2,w4,w230,w3,w0,w1,w5],[w17,w2,w4,w20,w3,w0,w1,w5],[w17,w2,w4,w30,w3,w0,w1,w5],[w17,w2,w4,w7,w3,w0,w1],[w17,w2,w4,w3,w148,w0,w1,w5],[w17,w2,w4,w3,w96,w0,w1,w5],[w17,w2,w4,w3,w10,w0,w1,w5],[w17,w2,w4,w3,w0,w57,w1,w5],[w17,w2,w4,w3,w0,w11,w1,w5],[w17,w4,w3,w0,w9,w1,w5],[w122,w2,w4,w3,w0,w1,w5],[w165,w2,w4,w3,w0,w1,w5],[w33,w2,w4,w20,w3,w0,w1,w5],[w33,w2,w4,w7,w3,w0,w1],[w33,w2,w4,w3,w96,w0,w1,w5],[w33,w2,w4,w3,w0,w57,w1,w5],[w33,w2,w4,w3,w0,w11,w1,w5],[w102,w2,w4,w3,w0,w1,w5],[w2,w144,w4,w3,w0,w1,w5],[w2,w81,w4,w3,w0,w1,w5],[w2,w36,w4,w3,w0,w1,w5],[w2,w123,w4,w3,w0,w1,w5],[w2,w68,w4,w3,w0,w1,w5],[w2,w167,w4,w3,w0,w1,w5],[w2,w124,w4,w3,w0,w1,w5],[w2,w287,w4,w3,w0,w1,w5],[w2,w227,w4,w3,w0,w1,w5],[w2,w185,w4,w3,w0,w1,w5],[w2,w4,w146,w3,w0,w1,w5],[w2,w4,w187,w3,w0,w1,w5],[w2,w4,w292,w3,w0,w1,w5],[w2,w4,w40,w3,w0,w1,w5],[w2,w4,w13,w3,w0,w1,w5],[w2,w4,w8,w3,w0,w1,w5],[w2,w4,w8,w3,w0,w5],[w2,w4,w6,w7,w3,w0,w1],[w2,w4,w6,w3,w10,w0,w1,w5],[w2,w4,w6,w3,w0,w11,w1,w5],[w2,w4,w190,w3,w10,w0,w1,w5],[w2,w4,w190,w3,w0,w1,w5],[w2,w4,w79,w7,w3,w0,w1],[w2,w4,w20,w7,w3,w0,w1],[w2,w4,w20,w3,w10,w0,w1,w5],[w2,w4,w20,w3,w0,w9,w1,w5],[w2,w4,w20,w3,w0,w1,w15,w5],[w2,w4,w20,w3,w0,w1,w579,w5],[w2,w4,w20,w3,w0,w1,w45,w5],[w2,w4,w20,w0,w11,w1,w5],[w2,w4,w168,w3,w0,w1,w5],[w2,w4,w117,w3,w0,w1,w5],[w2,w4,w93,w3,w0,w9,w1,w5],[w2,w4,w93,w3,w0,w1,w5],[w2,w4,w194,w3,w0,w1,w5],[w2,w4,w195,w7,w3,w0,w1],[w2,w4,w30,w7,w3,w0,w1],[w2,w4,w30,w7,w0,w1],[w2,w4,w30,w3,w10,w0,w1,w5],[w2,w4,w30,w3,w0,w9,w1,w5],[w2,w4,w30,w3,w0,w38,w1,w5],[w2,w4,w232,w3,w0,w1,w5],[w2,w4,w233,w3,w0,w1,w5],[w2,w4,w312,w3,w0,w1,w5],[w2,w4,w234,w3,w0,w1,w5],[w2,w4,w7,w3,w44,w0,w1],[w2,w4,w7,w3,w118,w0,w1],[w2,w4,w7,w3,w10,w0,w1],[w2,w4,w7,w3,w0,w9,w1],[w2,w4,w7,w3,w0,w57,w1],[w2,w4,w7,w3,w0,w50,w1],[w2,w4,w7,w3,w0,w1,w15],[w2,w4,w7,w3,w0,w1,w134],[w2,w4,w7,w3,w0,w1,w65],[w2,w4,w7,w3,w0,w1,w45],[w2,w4,w7,w0,w11,w1],[w2,w4,w3,w82,w0,w1],[w2,w4,w3,w64,w0,w1,w5],[w2,w4,w3,w62,w0,w1],[w2,w4,w3,w525,w0,w1,w5],[w2,w4,w3,w95,w0,w1,w5],[w2,w4,w3,w149,w0,w1,w5],[w2,w4,w3,w239,w0,w1,w5],[w2,w4,w3,w83,w0,w1],[w2,w4,w3,w80,w10,w0,w1,w5],[w2,w4,w3,w80,w0,w57,w1,w5],[w2,w4,w3,w169,w0,w1,w5],[w2,w4,w3,w127,w0,w1,w5],[w2,w4,w3,w128,w0,w1],[w2,w4,w3,w96,w10,w0,w1,w5],[w2,w4,w3,w96,w0,w9,w1,w5],[w2,w4,w3,w10,w0,w27,w1,w5],[w2,w4,w3,w10,w0,w9,w1,w5],[w2,w4,w3,w10,w0,w341,w1,w5],[w2,w4,w3,w10,w0,w57,w1,w5],[w2,w4,w3,w10,w0,w97,w1,w5],[w2,w4,w3,w10,w0,w11,w1,w5],[w2,w4,w3,w10,w0,w45,w5],[w2,w4,w3,w332,w0,w1,w5],[w2,w4,w3,w151,w0,w1,w5],[w2,w4,w3,w333,w0,w1,w5],[w2,w4,w3,w548,w0,w1,w5],[w2,w4,w3,w0,w241,w1,w5],[w2,w4,w3,w0,w37,w1],[w2,w4,w3,w0,w29,w1,w5],[w2,w4,w3,w0,w18,w1,w5],[w2,w4,w3,w0,w560,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 913) (nx := stop_x_7) (decHints stop_P 18113 [0x61fa3e35e1b16fe2,0x1b5e25e382f3c1fa,0x1b4e243f3e21bbe2,0x1f351fa33fa3e35e,0x1e1364df01e15e3d,0x1e1924df0b1e19b0,0x3df0e186f3e100f5,0x3e0311083df0e148,0x4e10b115e04e1011,0x3e1d6f5e11e31e0b,0xe12e35e192f113,0x8e150e10b0e100e1,0xdf0e1583df0e186f,0x15e05e13e0711f73,0xe17ce13535a5a55e,0x81df641df2c1e376,0xc17715aa502c2c07,0xc2c214c4c14405f2,0xbb0f673f6f6f5b22,0xb2c222c8b9d665b5,0xfb0f663e2c6b336,0xce6f6b53f69d9d6b,0xf22fcfc2c442c6bf,0x80dfbe26d1df091d,0x1e45b4641e232e26,0x5b00fe2e1f2e30e2,0xe41e35b645b46644,0x56f662727e325f31,0x1566506bc0776112,0x144664f1df160e76,0xe68b2e626bc2166b,0x60e36663fcb60e21,0x69d2e6bcbc669f6b,0x60d06b68446cb6b,0xe162727761125665,0x66b144661160e760,0xc4e60d6620d20d61,0x3607f0d40e240e62,0x11f6b66f1f69d6b3,0x5302e3036b60d446,0x3473df31350e30b3,0xdf1337377331310e,0xb6b07fe362f33f63,0xb0eab6b1eab6baba,0x35f2e31e6b4e3ab6,0x36be6f53fa2f9d6b,0x5aa508b8b0325f8e,0x4914df9d8b881771,0xb28b23e8b14c4c14,0x69d65b65b7d7d668,0xba2f6b9d0e69df1f,0x20e8b84489d2c6b8,0xb338b302f6b9d8b2,0x45b4db4244b21446,0x40e344a8f84abf1e,0xdb54b44b40c1dffb,0x480e483f44774454,0xb45ffb44ce0dffb4,0xfb882e4b2ffb44b4,0xdf0e45b4244b2544,0x45b445a1df0e43c1,0xfab40e344cb1df5b,0x1b1b444b44b4db1d,0xab44645b3e45b5b4,0xb4e45b4b0b0b44ab,0xdf900664df005b85,0xed40e020f900a24,0x3dfdf3df00e20074,0x90ff3df0e030e0ef,0x19449004042e0a3f,0xc493f5e017f40010,0xe100e14c04011042,0xed2e15b51e11b1b1,0x4df904df1e1221e1,0xe0e04df2e132e1a0,0xa9a4497e15e01e13,0xe142c427f02fe1a9,0x21e45b4db4240e27,0xdf342e39b1df240e,0x4dc40e2d3f242bb1,0x47f342e324221e49,0x64df24230e243422,0x30243e204409494a,0xe299f92cf3df041e,0x2232e49449324242,0x381f341e257f2433,0x91b41b9542d3f22e,0x257f1e2147474145,0xe2804df112f4e313,0x1e2dc449dc44904f,0x1e355f31e21e41e3,0x545b6241e21e31e2,0xcf1b24221b1b5426,0x41b1b4147474145e,0x614ee3df62426e3f,0x44bc4f2e1b10b343,0xdd4bc4f64c4f46a4,0x441b0b4b3b0bdd4b,0x48e1b41b4ecf1b1b,0xa414f0b4a4a4a44a,0x640b0b46464d80df,0xc4f4b0bcccc0b0b4,0x265b5becf4b8d622,0xc4b3c604b1bd2f1b,0x4b2604f4b0e1b063,0xb34b3600bc54df62,0xa4b2b4b1bc4f1b00,0x4f4b34f65fc4f4b6,0x4f4b22fdd4bc4f6c,0xf2e1b0b4b3b0bddc,0xba6a4b4ba6ce1bd2,0xd80dfaa24f0b2ba2,0xb64b0b0b4b64b60b,0x4b427440bcccc0e0,0x1dfdb442244dc1df,0x84bbf1e45b5b444c,0x8b1dffb40e3449bf,0x487f44db4a4044b0,0x1444c4c4180e4114,0x882e4b9ffb44b4b1,0x221e1464df01e1fb,0x2e15b51e11b1b1e1,0x32e1ae3df11c14df,0xe01e13e0de3df2e1,0xfce18aa8a44a5e15,0xdf0be142c482e191,0xdf0b1e19b01e1564,0xdf3e100f51e1b24,0x893df31e132f1108,0x3e0783df883df1e1,0x4e10b115e04e1011,0xe197f6e12e0b440b,0x46b46b44f5e1c9f3,0x44b2747121227141,0xe45b5b44b8fdb442,0xb0fb3349bf840e23,0x41140e74154a5044,0xb11444c4c4105f0e,0xe4dbdb44b44b44b4,0xfb4fb2c2e485ffb3,0x1252df7351df7fb,0xe7a7f51e41df6101,0x701e1d9f1c41df10,0xe10e7a77077e51df,0x8af1710e7111e70,0x9f0604054f50b7f6,0x5656545100195f0e,0xe16411464615616,0x7115ce15b2e14c4c,0x161df4e172e107e1,0x56565651e1be07e1,0x1e07e1db6db63e16,0x205b51e05a2df3b,0x52e0221e02a2df0e,0xa6e0d92df02020e0,0x5db54b50e042f0e0,0x9fe066f00b0f52c,0xbd7f2e00af4e054f,0x28e121e17e04b2c4,0x1a1108e121175e12,0x3e1be07e1d51df7e,0x4b1af1e12ea4b4ba,0x2002ed4b07e14b2c,0xe072f900dd2df600,0x41e08d2df2204b0,0xf00170601105a4b5,0x42e010014b2c4ba5,0x60e0bc0df4b060e0,0x4ba51df00b5f00,0xce2df90121220101,0x900203df3b002002,0x2c1e0822080e05b,0x2c42ca5f10015aa5,0x2c2e01001000e2c4,0xe0b90df2c0c5f00,0x100e11e03af0095f,0xb0e152e11ba1100e,0x13e05e1a23df0e15,0x50e1a3e15e00e101,0xa7f6e1a11a5a5a54,0x61df2e1f51df4e1,0xe1711205fe14b0f4,0x3e15e00e10113e05,0x73e16a6a64460e1a,0x100e10ae146467e1,0xf51e1c24df0b1e,0x683df0e130e17ae1,0xe15e0110104e13e0,0xe1a5a5a545117174,0xaf70e170e171177e,0x71dfa10101453f44,0x71319b11f51dfa17,0x3dff7f128f91f10e,0xaf970df0e5fa0d9,0x5af0b5f008f01001,0xdfa970df1aa13af0,0xa970dfa970dfa970,0xf1c7ff9f16af18f1,0xd5fe7f251df1961d,0x227fb03df285fe6f,0x61df6d24df658f5b,0xd3df171df665b5b0,0x336b8220e8914df9,0x1af471dfd7f68f6b,0xa51df38fa5f048f0,0x867171bbbba5a566,0xc6b05fe7f6b4af68,0x4f2c414c4c1442c2,0x11010105f05f42c6,0xe1a23dfa11e24dfa,0xe04e12c0e122c180,0xe10ea5a51a3e010,0xc705f11f7f5e1d9f,0x664df0027e14472,0xf900f24df3b00220,0x10174012140e020,0xfdb2e08e3df22022,0x5db404004044e0aa,0x7401010140e0a54,0x7af00438f1e008f0,0x10114c04011042c4,0x15b5b11034dfa112,0xe3df2c12c3e18b0e,0x5aa1a3e010e01e1a,0x8f5e1c41df0e1a5a,0x27e172c705f44112,0xf3b002200764df00,0x208b0e05b900134d,0xf2c01212201012c2,0xc4e0baf1c2e0ce3d,0xa51c1c0b0f002c02,0xaf0e0101e9f0e0a5,0x11e042c4e61df005,0x34dfdb44244b2100,0x2c40e23e45b5b442,0x47121227141be3df,0x44b4b44b4bfb3347,0x42f45db4db44b040,0x747171411e4a4a54,0xe464f2c0e4d5ffb4,0x14c41fbfb42c4fb1,0x174e01001201021,0xe14e00e1010212,0xa5450e070010015e,0x11e072e01001a5a5,0x71df110e0371df10,0x11000e1001142c44,0x7a75b5a51a651010,0x2f50a601e1a1a11e,0xf060402af707704,0x442f51e1001c5f0b,0x79af715616565a65,0x6110e7671df1715e,0x1e1aa0e16411464,0x70df2e15ba1100e1,0x24df0e1034df0e14,0x5e00e10113e05e1e,0x7e12ea44a0e1a3e1,0x2e1771df4e1e41df,0x2e0207e14f6f458f,0x44dfa1e01b1b1e02,0x4df02020e03c2e02,0xf2e0aaf5e0a7e0a5,0xa4b4baa0e0a6e0ba,0xe0e5f4e0b7f7e05e,0xf827e04b2c4b68f2,0x82788665b665b2b3,0x1df8336b8228205f,0x6680daf0caf8bb68,0xe71df6881618bba8,0xc0e8281df6b0e866,0xe8481df184c1882,0xe11b0e120e100e1,0xe120e120e173e15,0xe10113e05e1ae3df,0xa81ea0e1a3e15e00,0x1df2e1f71df6e18a,0x2c82e1381df0e108,0xe02010e0205e182c,0x20105b51e01b1b1,0x3df02020e0700102,0x4550afe012e0106e,0xfe0881df52c5db55,0x7e040e2c4981df04,0x5526c3f4c03df624,0x2e717542f5141e1b,0x3df62426eaf40e71,0xe1b510b3436145e,0xb63b443b61e742f5,0xb4b3b0bfaf4bb0f4,0x1e1b51b442f51e70,0x6de71b51b51b51b5,0x40b0b78f464e81df,0xdf440bcccc0b0b46,0x17715465042b0b52,0x1df1448c4c4160e4,0x2e45b4bb4242b26f,0x6fec0df40e344822,0x47746b886e42b2b1,0x51e2774114752df4,0x132df140e741545b,0x2a32df141e312422,0xabf0e4225b45b41e,0x1df342e3245bf0e4,0x433f5f340e2422ca,0xb55455bb114230e2,0x151b1b50dcdc011b,0xe4dab1665b5b177,0x5b5b4423dbb211bb,0x33ab5b225bbb44eb,0xab5b45b45b5b3dab,0xab5b65b6abbbdbdb,0x5b543bdcdc3b1e5b,0xe5ba55a51b1b41b,0xb0bdb0e4dab0b66,0x5bdb44eb4423ddb2,0x5b3dab33ab5b220e,0xeb6b0e5b45b45b44,0x5b5b6b5b5b65b6ab,0xb52b04b5e252e5b5,0xe303274f1e202b54,0x5b25b2c92df01bf4,0xb2bde25b2e31e25e,0xe3691df31e22b4b4,0x1e2321e32e274f21,0xf2b48b2df2b2b114,0x2b15aa51e2112b67,0x1e3122b22112b0e7,0x225b3d2b5b24112b,0x40e21e31e22b442b,0xb0e32b224b4b30e2,0xb2b096695e230e22,0x2df04b1e30262204,0x442b5b3d4b5b247d,0x2b2240e21e33e24b,0x41e20e30e2632b4b,0xb4b94bdc91e2d3f2,0x34b2e324b222b4b2,0x1dfec1df242113df,0xb3d5b31e242422fc,0xb1e35e22b444b5b4,0xbdcdc3b230e24b32,0x50e5b1b1b45b5b43,0xab0b660e5badbbba,0x23d25b3d0b0bdb1e,0xb44dbab0e5b3e4db,0x3ab5b225b5b225bb,0xbab5b65b6abbbab3,0x1e2864df2ec1df25,0xb1b4b1b1b3d5b55b,0x1b3de3f3d45b55b1,0xdf3dc91df1b1b41b,0xf1e3026220550a33,0xb25b5b1e20b0f91d,0x5b3d5b2b5b2e2db5,0x91df1e31e23d5b4b,0x3d3d44b91df3d44a,0x2634bf1e32e23bf2,0xf445465042b0230e,0x4c4160e417713b3d,0x42b2422b2b11444c,0x2282e4bbeb445b2b,0xdf0d7e433be0df4,0xb4a4042b06b6b499,0xe483f0e4114744b,0x22b2b11444c4c418,0x4dbbb445b2b42b24,0xf7b0df442284221e,0xb1e480e433433a1d,0x990df880e47b0dff,0x477811455b5b51e2,0x8221180e780e1877,0x21e5b5e21181e312,0x91df84bbf488225b,0xf3840e21e3240bf2,0xdf2b03230e283306,0x40bbb540355f4013,0xa1df7a1df145ab0b,0xf71f44b3df673dfe,0x4653df13a1df1a1d,0x477b2f47491f1b9f,0xf4bf362f84f80e31,0xf36bf3691dfab3db,0xb1e32b3432b3432b,0x4ab591dfab9a1dfa,0xe38338eb44abbb4,0x44833888f440a1df,0xf43306f8485f47bf,0x2b4325f0e384f8f5,0x77487f4454bb52b4,0x4e4fcb4480e410e4,0x2b42b2b5b3dfe4f4,0xe4bb445b4db2b242,0x284224e4ffb1e481,0x43343da1dfe4f442,0x2964df242e4f881e,0x40140e74154a51e,0x3124220047747740,0xb445b4242e20141e,0xf22e40e34224422b,0x42e398f342e20b1d,0x1b1b45042b0230e2,0x774eaf4417715544,0x4160e48c3df44774,0x2425b2b0b1444d4d,0xb1df8e45b0e45b2b,0xab44225b478f0e42,0xb85b1e433433b1df,0xe21e85b665b1e25,0xe5b7e23d3df382e3,0xe238422848486222,0x244b223233e21e30,0xdf344e21e45b464,0x5b2d8f6226f6b368,0x42628bf22b24274f,0x6443e6445b323262,0x84f6b2e48466335b,0x80df60e24680df33,0x34336680df6b336,0xab40347f4113df4b,0xdf414abab0b40bdb,0x26f85e31445f45b3,0xcc1dff91df33d3df,0x4b3432b3431bfab3,0xbb44ab1e3b4f3fb3,0x70dfabfbabdb44ab,0x1df2a1df1e48338f,0xb43384141dffb43a,0x83e1f0e326f8334f,0xdf242890f334b1df,0x20440943b41e2a64,0x23e3df041e3024be,0xb324242e20d1dfdb,0x30e242234e4db445,0x1df342e29b1df243,0x1b454b44b423e3ab,0x45b0e45545b5441b,0x44642421b4424255,0x425b4b0b0b444d4d,0xb5b9e45b0e45b4b2,0xab42242cb1df5b45,0x54a5044b05bab433,0x10e4753df140e741,0x4c41842427742721,0xb44b4b4e3df1446d,0x4db445bdb44b2424,0xa8f8484e47bffb4e,0x343fb1dffb442242,0xdf2fc1df0e2fb843,0xb1b3d04f4b3e2b64,0x4b144df8c1df1b4,0x8f1e202b3c4b3c2b,0x4df0cc1df4e3032d,0xe20d1df3e25b2295,0xb4bcbf3d2b2bc8fa,0xb1e31e29c1df23d4,0xe3dbf31e22b4b4b2,0x9e2321e32e2d8f21,0x741455b1b41b5b54,0xe212e3138e21474,0xb445b305fe2f8f5b,0x1e41e31e25b445b5,0x1e33e21e3e8f31e2,0x451b1b41b1b549e2,0x12e3138e21474741,0x1b41b1b441b04fe2,0xa44a41e31e21b1b4,0x3e21e33d1df31e24,0xb41b5b559e2323e3,0x32215e212e717551,0x4551e708fe212e31,0xe23e735351e25b55,0x1001e23e33e23e71,0x90e04b2e9fd2df99,0x3d2df2d2df90e29,0x995444d2df090e39,0x92b900fbf0977905,0x2b66404099092b08,0xe0205b5aa20e02b,0x5aa3c5aa3c51b1b5,0x3533aa00aa252a3c,0x3c000e5654df0a0,0x2b180df00cf2b0a0,0x80df0ae1df960df0,0x1b01b53e0960df1,0x1b1b07e1b6e1df1b,0xba050503c505a00,0x8e1df0b0a007e1df,0xaa00aa02b960df2b,0x266c64df913df620,0x865b0e6334df0e62,0xa3df86953df66166,0xc6bb3df6b60e366d,0x76656562bbe1df60,0x6446688e71df6876,0x5b6575746846b66b,0xe53b5dc511b1757,0xf55b560e55b0e51b,0xb0b554da55382d,0x1df160e7515406eb,0xe5616a186eb6551f,0xeb5560e56560e541,0x1b1b57575b657576,0x850e25564e525dc2,0xb0b553355d82df,0xf160e7515606f0f,0xf0f5616a1556446f,0x5e5a85562e565658,0x50e00e520558c520,0x35500a92df52520e,0x3c55b92df050553,0xb2e0500e505e5055,0x553e0bb0bc02b02,0xbb050050505054f0,0xbbc009c2b02bbc2b,0x621012202267970b,0xb696692269fd2df9,0xe360ec2df226004,0x761566544fc2df06,0x862b6000f1df160e,0x606040402b6162b1,0x2272287970060e2b,0x983b929925b2df98,0xf080e38082280088,0x617715665cb8df2d,0x80bbbc184c100644,0x9528895f0808bb80,0xb555b552255d64df,0xb1b57575b551b551,0x50055333df657571,0xb0553350443df22,0xe08cf0f662e5050,0x6056065656565055,0x66446177572f1df1,0x616c1fcb663f1df8,0x26a13df25560501a,0x16122722676782e6,0x366da3df860e21e6,0xdf0bb66b3df6b60e,0xf6176716565607f1,0x144668868667f71d,0x43b424924684166b,0x40ea3df2242e0449,0x4cf62b7b3df040e3,0x5456b2b4640402b6,0xbc40044717140406,0x448f1df144cb4800,0x544e54b52b518c4c,0xa55fa3df55b539f4,0x52b040560b0b554d,0x1e5717140e54540e,0x910f21a414cb4864,0x93b3b922bc9e64df,0xcb7cb22cb008b10f,0x3dfcb10f22722cb7,0xb3df010f0e3cb01b,0x80bcbc5cff0fbc8,0xf06565f0f0ecb0e8,0x175f1dfcb1e9f010,0x1004646cb10f7cb7,0x51b0e525dc214c4c,0xc50e25560e55b0e,0x652272257570b3df,0x60b0b5533552b3df,0x6560e5bb060bbcb5,0x464655717160e565,0xeb4242b21a61aa55,0xb3df44cb222e45b4,0x2bab3dfcb40e3443,0x545eb42b0402b42b,0x71711e4fe1df4654,0x6b6b464cb1e480e4,0x4df8c3c2b2014c41,0x1b63c5223c03c5f6,0xe03c3c5734df61b5,0x454df3c2523c3c50,0xdf03c035333c7b00,0xc04cf2b2e00e5554,0x2e0bc8c05cfbc068,0x3cf1e603c559f1df,0xa60651fbc6bf1df,0xc05050b7f003c50e,0x62b02b62b603c003,0xdf202df0e09cbc00,0xe0b56b0009f6bb13,0xf1132f7cf6b57b1,0x9b1a4f176b7719f4,0x6b3602df1cf6b0e1,0xdf0b0573df402df3,0x8c1002df3b0d02,0x6b0502df0100118c,0x10b0b16cf0702df0,0xdf0b7b0b6b1a0b1,0x8c8c10b2a0df0b2a,0x2df197f117cf6b11,0x11ff1dfd6f129f80,0x6bc7ff9f1119f40f,0x1df40f140f302df1,0x288f6b902df6bef,0x14df1812df5aa520,0x1001e172273e1c,0x12df2e1aa1a61001,0xdf1e1cb4e19d1e18,0x12df201e18811312,0xb6562046f6c13df2,0x2e17679d11561b61,0x36b1179cf262cb76,0xff0f0b12df601136,0xdf712df01001012d,0xbc0cb0112df60a12,0xfa66a661a611001,0x6119d0e1a616cb6f,0xe0df118cf19d1cb1,0x291df6cb612df617,0x14c4c0e166b110bf,0xe0220e4943b42492,0x40e340aa3df22410,0xb2bacfeb2bba3df0,0x498c2b42b4040942,0x17f40747044eb545,0x81e08cfb1e4e12df,0xc9c44f12df044bc4,0x5757192dfa575708,0xe55b553b5dc51b1b,0x655782dfdb2e51b0,0xb554da555b5182df,0x551771542aeb20b0,0x541e5a13315b225b,0x2dfa55b0e5a55b0e,0xe58e25e55b5b5592,0x2492df0e5e92df0,0x92df050553355002,0x1e22e500e502529,0xe2025050de2500e5,0x1e250500bcf3502,0x3df4b2b7971e2033,0xe28a2df92b74b760,0x2064b4b62296691,0xaa524dc2df02b1e3,0x40e213313e217715,0x33c22df32b0e2022,0xb551e2074df25200,0x7575b551b551b555,0x2233dfa57571b1b5,0x533502065543df52,0x2e2eb52551e20b05,0x105301e2a5a50550,0x2df2aa44d22df177,0xf350e2013312e2e2,0x93df7737e755f22d,0x2dff22df586f2e7e,0xdf3432df3bcf53f3,0x3c22df3732df3b22,0xf5822df5532df51e,0xfab535922df5832d,0xf1df44f932df032d,0x632dfa6f33332dfe,0x225b665b1e2f5f33,0x161787ae3df88767,0xf688dd3df4d3df86,0x7a3df382e328953d,0x78715b25b55b55e2,0xdf381e287081df81,0xe21331242233632,0xb41e2174df242324,0x4df447471e422943,0x3020463df44747d0,0x42dfeb28a3df041e,0xf41a545324242e20,0xf340e2074717232d,0x32df24002233732d,0x511e3c32df142e2b,0x55b0e51b0e54b52b,0xa53df455624df41e,0x63df457571b45757,0xa0b0b554da555b57,0x71714540e52b2425,0x41e5832dfa55b0e5,0x3c0e213314225b5b,0x51ba3c53e2274df2,0xb3c50e2634df3c1b,0xe44df2b3c5b54df2,0xdf03c0351e300202,0xe2042df3e2522354,0xf2a2bad32df0550a,0x2505003301e2e32d,0x300f32df33c02e20,0xdf001e203301e230,0xfd1df8023df342,0x31310e35ab1e0b58,0xdf1cf81177a6f873,0x42df71f8983df842,0x42df0b00e1853df4,0x11001142df3b0c,0x30242df0942df01,0xbab180b110b0b13,0x2df13310b3380bab,0x13113311ff1df1a4,0xf118251df1b42df8,0xa6f8113542df642d,0x51e0835f33742df8,0xe174471e1214546,0x4411001001e14c14,0x43e145e140e141e1,0x4f4223df2b201e14,0x1150c1b41ba54209,0xe174242474112424,0x2df13433cc0df4c2,0x852dfa0b53df145,0x2b0401001352df0c,0x40c14411001800d0,0x141411aa180ca8a4,0xdf11552df141141,0x407f0d4652df81cc,0x95991184c0e14c41,0xf69092b0991e2df9,0x2df8c2df90e299a0,0x1b1b997c9903309c,0x969a9162df972f99,0x90b93b0b062df91d,0x65c3b6969969662e,0xe10b1100e100e13b,0xdf0e1a83df0e14d3,0xf23df0e130e1e23,0x52e15e02e101e13e,0x10b50b50b50b52e1,0xf2e1ab2e1c72df2e,0xab6b822df5e1b72d,0x101560101591df6b,0x22000e2df002590,0x7c2df2206060e06,0x706151b1b5061e,0xe01001bb65b60011,0x1012e060e091e060,0xbb002590121220,0x220bb0bb0e05b022,0x151b1b505b1e05b,0xe01001006dceb610,0xbb005b5b091e05b0,0xe171100e100e10e0,0xe050e150e150e15b,0x178e15e00e103e13,0xbab7b75e17ae15e5,0x1615b0e626bb2bba,0x5b222e6565161565,0xb1e60dc05b66b336,0x165b1b5651b61b55,0xe6ab7b667161767,0x2002665b6164d15b,0x1540101eb040e040,0xc62e0eb2205dc010,0x51b5091e06062e07,0xbbb4e01010db001b,0x114d0dc0110dc5b5,0x1570f10e7070f150,0xe170f1515175755,0x7060db055070f505,0x71e51001bb07d070,0xb62e155111e51e75,0x1e711e7167b1db6d,0x626423df214c4c11,0xf5b65b665668680e,0xbdc65b66b336d23d,0x68865b661b61b663,0xb66b0b5b65b6688,0x21b2261b91b665b6,0x22691e2df9625952,0xc2df22699062b066,0x560e1b653b603306,0x82df65b0e6a5565b,0x63b663b60b63b0b0,0xf663b672f69692b6,0xb661d630df3bbc0d,0x3b221b223b1b91b3,0x805b3b29924a2df9,0x5b03305b225b9908,0x5a51b1b3b1b5b50e,0x1d6dcdc1ddbdc6a5,0x5b3b0b3b3b0b5b3b,0x5b93b95b3b0e5b3b,0x5b5bab3b3b5b3b2e,0x1e0b00e0b3b0b00b,0x75770b510b12e0b1,0xe0b0e5723df10b0b,0xe0b5c23df0b30b30,0x5e3ba55a1e0b3b50,0xa50b550b0b50b0b5,0xf500f550b0b0e5,0xdf5a5e0ba1e0b50b,0x922df5a5aa5aa282,0x2992ebab6babab6b,0x75001b01a0e75154,0x33182285500a7757,0xb551b3e5a0e5a5a1,0xa5a0e5a5a0e54555,0xb5482df5db5655a5,0xdeb54da550b0b555,0xdf680e626623df21,0x5221b2261b61b823,0xd23df5b60e21e656,0xb663bdc65b66b336,0x1e61b5b651b61b55,0x66ab6b5a5665b65b,0x65b60b66b0b5b65b,0x4404427c969220e,0xdb223ba0fdc3b99,0x3b63b3b67c63b033,0x1b54949443b3b0e6,0xb0e3bdb1b5b451b4,0xb3b3beb3b5a5adbe,0x5b5b582df3b3b1dd,0x4d3bdc3b0b0b3bdc,0x5770f16540adb00b,0x18adb842f5a55177,0xf55dc553ba55a1aa,0x55b551b2e540e570,0x282dfa2e5a65a5a5,0x5b5682df7ddb5a55,0x922954da550b0b55,0x9223b04404427c0e,0x7c9903309223b50e,0x1b91e493b1e960e9,0x9a3b93b920f491b4,0xdf3b3b93beb3beb9,0x3b990b0b991d9b82,0x61b5b661b91b0bcc,0xe6062b03e25b961b,0x61b5b56260330291,0x21e33e2a55651b1b,0xe33b0e29661e260e,0xe5b4e25b0e256e21,0x4fe23ce251e21e35,0xb5b95b5b95b95b90,0x8b90df8b90df1e33,0x30b0b3b0b06e33b3,0x510b12e0b10b0e30,0xe0bab0e0b10b757,0xb33b530b0b1e5ab,0xb333b33b3a5530b3,0x50b0b50b0b53b333,0x533550b0b50bab2e,0xdf5a0b332e0b1e35,0x338ab535a85aac82,0x1b0180e7513e28,0xdf448005b775775,0x225252e21331250b,0x553522a52e25a2e5,0x50b351e25881df56,0x443b04404e235335,0x5b45b1b3b1b380df,0x330295bdc5b1b41b,0xf30e26262e27c620,0x3b1b51b5bdc53b20,0x32233b5a5a0e291b,0x7d023e30b33b1e23,0x51b7d44817715808,0x1555b55b7757751b,0x587ddc252a55a18a,0xe5851b1e55b55a0e,0x85a55c82dfa2e560,0x2a8533550b0b5522,0xade21e31e25e1b3e,0xf31e2fe1dfaf82df,0x2321e31e21e3e82d,0xb53e0503b1e0a01e,0x66f0039f50d5eb52,0xe0505fe020e021e0,0x2df7e0352df02020,0x2b0d2b292dfbe039,0xe0505b0e025b27e0,0x1e25b55b50e05b1,0x2df0e009fe20e030,0x9e0202012df0e00a,0xe22e0592df1e03e2,0x9b00f9b1e2021e01,0x5055000f0500f3b0,0x9b6e03b5353b53b,0x792df033030309b,0xf50142df030002df,0x5592df050af0892d,0x91df33692dfbcf50,0xb50e5b52e5b25b26,0x6fe25b2e31e23e5,0x92df50c0bb5bb00c,0x92df31e2bbd7fbb2,0x2e303274f1e21e36,0xc551e21e374f3e20,0x500e50ee500e503,0x55204b04b0ed0050,0xdf3e0bb08b0ed520,0x6d5050502e500392,0xbbb0e050500892df,0x92df508b4b04b8b4,0x51a2df050552525f,0x7900bb8b0e0331e,0x8c60e090905e2df0,0xdf02e9091e02b220,0x12b92b90011006a2,0x112e060090e0100,0xe18c2e150e11b0e1,0x3e05e1123df0e120,0x96969695e15e01e1,0x62b6ae17a2df3e16,0x150e11b0e129e12b,0x1713df0e13f3df3e,0xe15e21e13e25e121,0x28e127e11e2a9a95,0x150e10b0e107e11e,0xdf0e1b83df0e133e,0xf13df0e130e1613,0xb5e15e02e102e13e,0x1ba2df2e10b332e0,0xdf5e1aa2df2e132e,0xd2b1012bf336bb22,0x12b1e12b2e1a161e,0x10110e02021e12b,0xb3e1712b15aa5110,0x2e1312b1ca2df222,0xa122123e12b0e12b,0xe120e12b12b0e1a1,0x5aa5112212113e24,0x130e11e2b1e12121,0x2b4e12112b291e13,0xe150e10b0e101e12,0xe1413df0e1c83dfb,0x8e13e0d13df0e130,0xa5a50e173e15e010,0xa2df75e17ae1a535,0x1225b665b282b33d,0xf12f3df5d3df2b16,0xd3df6213df62b1b3,0xe13df22b2e2627f6,0xf1b2df1e280e21e3,0xdf71a5a532e22b2d,0xf0b2df71caf17fa2,0x2b220e3da2df221a,0xa1a1012b0e213312,0x2b12b18c2b12b5e1,0x10202001011001e1,0xe174b2e14b1a5a51,0x12b22ea2df4e12b1,0x1570f170fa17701e,0x7513df2b14b7a2df,0xd0e16d12b12b178c,0x4b04b0ed50eda06,0x100118b08b072072,0x5a1a5a51e7a54b51,0xb14b8b4b0b2df1e1,0xe717172727714c4,0x223b50e714c4c0e1,0x101e710201001b1b,0x2bc3f93b2bbb2df9,0xb2b2922bcb2df93b,0x1e1b0103932b103,0x90900707003b51b,0x77000b0e00b0909,0xb51b1b51b790df50,0x2af0770051b01b51,0xdb2df07007070707,0xb3b003b2b02bcd2b,0x1e98e2df290e203,0x9290330290e2092b,0xdf293e2eb2df982e,0xe36b2290e21e3fb2,0xdf263e28682e6260,0x21c2df61e21e3f03,0x262238688669690e,0x5921c2df260e21e3,0x18797819591b91b9,0x212e3132fb2df1e2,0x31e26969696904fe,0xc2df31e26a5f861e,0x4b1e21e31e21e30,0x104ba4b0f0df04b7,0x4beb2df00fbf0901,0xf600200210014b2c,0x4b20072f900ed2d,0x4b6e04c2df2202,0x4b1e05c2df006006,0x2b4b062df4b0c1e2,0xe2fb2df29224b84b,0x96691e24b4e21e31,0xb1e30291e204b2b0,0x632b22b293c2df04,0xb972f997c9920e32,0x9694b94b950e91b1,0x92990b94b0b4b94b,0x962096060e961e92,0x4b62b2b033062292,0x2709202110566504,0x62b60011007060e1,0x5e2df0020010012b,0xe0660961e0400202,0xb61e062e02b22060,0x1105aa522e2df002,0xe1046f09cb3df04b,0x1d03df22b4e21000,0xf2e26e2df01e2100,0x4b00220960222e2d,0x20112df600cd2df,0x2e0ac2df0e00e21e,0xb2b56b9b4e2df9b2,0x73df2b1052b0b3b0,0xc2df2b101009f6b7,0x3df15c2df072b77b,0xb1e30c2df6b0e070,0x9b9b09b9b0e03df2,0xf9b4e09b03e2df00,0xb3b030309b004e2d,0x3b2b2b6b02b2b003,0x2b03303b33de0df,0x2df2b0242df0306b,0x3ac2df02bb5f0cc,0x5442b336bc22df2b,0x96a2df095162df4b,0x4b8b4b80010e077,0x9292994b4b08b4b,0xb2b6699696966404,0xf204b22b2bbc2df6,0x1d2df04b4b220d2d,0x61b556440e0334b3,0xf69a160e76151b1b,0x3df66779776bb2d,0x2b6162b1865b6009,0x660e090940409292,0x5d2df1e62b2b6699,0xe033636d2df06622,0xfe2803df682e6260,0x61e21e3f03df2601,0x69692262e28e2df,0x62236ba51df6602b,0xb56443361e203302,0xe64b55651b1b61b5,0xb64b0b4b65b6c4f1,0x969929244b464b60,0x4b990e2b0604b1e6,0x3306229d2df4b66,0x677a2df165a4b544,0x4b14b8b4b82e0177,0x6929240401e4b14c,0xf6b2b0e606069696,0x8b4b002b2bcc2d,0xd2df04b4b22ad2df,0x997c97c990334b3b,0x39b94b2294e24b44,0x449644964499b9b3,0xe2df5e4633962299,0x49b334e2df9b4222,0xf9b4339b642260e2,0x9b33ccf9b4227e2d,0xe1b223b1e1b23234,0x4b2914b7974b1923,0x24bfe2df924b595b,0xb3934b10b3b4b29,0xb2f2df94b3b5e1b1,0x3b4b3f2df94b93b4,0xb0f2df94b93b4b9,0x72f2e1b0b0b4b90b,0xba2ba2b4b4ba9e1b,0xdf0b630dfaa3b0b2,0x3b4b0b4b50f4b1f2,0x9550e70b3b3b0b0b,0x29101e710551b91b,0x4b4f2df92010ed4b,0x934b10a03df4b292,0x70700ed50ed90103,0x90909ed09f2df900,0x54b507706d0e0ed0,0x7005dc0dc5dc5dc,0xdf707006d7070707,0x5c4b04b8b4b8f2,0x2110566500d05c5c,0xd61000e1294f0920,0x1001000d60d40d40,0xd00202403df00200,0xb90df0d093b0e00,0xaf2df2e0822080e,0x310530b0e351e33e,0x73731010fd1df0e,0x3355f0e30c2df31,0x30303df00330331e,0x3b030033003033e0,0x33bab3bab088003b,0xcf0bf2df03303b2e,0x3af0cf2df8030306,0xb1b55b5b3e303308,0x272cb2df89177151,0x83b1006446282779,0x95b05b092925b3b1,0x8995b5b3b5b0e090,0xb8faf8ef2df88c5f,0x3383ff2df085b225,0x6a55a51b1b55b5b0,0x3b950f6dc450f4dc,0x23b21b49242fe2df,0x5b3b0b3b3b0b5b4b,0x4b0f2df3b92923b2,0x5b3b5b3b95b90e5b,0xe5b99ab3b80805b,0x158a58b803305b22,0x24f2df898b448177,0xb184c10028277927,0xb8808092928b8bb8,0xaf2df08bb3b989b,0x880088cf2df8b1e8,0x3df0882282003df,0xe120e100e1033831,0x173e15b51e11b1b1,0x1503df0e120e120e,0xe15e00e10113e05e,0x6e12ea4b4ba0e1a3,0x2e1703df4e10f1df,0xe0ae14b2c4b803df,0x100112a2df4a0df4,0x764df2e0664df001,0x1b1b1e011e010e0,0x20112020115b51e,0xe2df02020e020e07,0x94b91000e11e011c,0x10101011001a9a9a,0x4bb03df010110010,0xe21000e100114b2c,0xc1b4b1b0c54b0ef,0xdf6e21874b7814b5,0xf1ae2df4e3132fb2,0x4b4b0cbb880cbe2d,0xe31e25d0df2082df,0xe2d03df284b4b2b1,0xf03df21e3e03df31,0xe2d3f3e2321e31e2,0xdf3e2b64df864df0,0x93be2a64df2e2964,0x4b7914b591b91b95,0x92b912e313de2197,0x2b1e31e2dc94b9dc,0x3013df31e22b4b4b,0x72b201e21e31e21e,0x18c8c08c607620,0xbc0bc08c608c2b01,0x11561b61b6561001,0x1218c1767513df2b,0x2df262bc213df60e,0x6338c6b117b2df6b,0xa61ab2df19b2df13,0xa616bc61f0df1e61,0x51df11513df2b0e1,0x11413df12b12b16d,0xc1162b12b62b618c,0xd64df8c900e714c4,0x707008c58c0f64df,0xdf90fd2df9098c00,0x58c0e08c098c0e64,0x101e710551b91b95,0x13df2b1020298c2b,0x39105b2df922b298,0x5dc52b507701032b,0xdf077005dc0dc5dc,0xdf07007070707e51,0x5c2b02bbc2ba13,0x17e21221be205c5c,0x1150c1b81ba58122,0xf2b213df821212e2,0x19a2df2b67f8c04d,0xb2df13b2df13e32e,0xf0df2a2ba0c18814,0x2211818113311e22,0x313113d13df12211,0x20e13311e2e13df2,0xdf074df0e2722112,0x2174df2e273e2274,0x212551b91b9553be,0xd04df9313df2b12e,0x4e28a2df9031df2b,0x52b50770101e3101,0x3e2707005301e2dc,0x203301e270700370,0x111e01b50e00e11e,0xb2e00e2df2e01100,0x21e070020110011b,0xe050e0112020112,0x23df101502020e05,0x15e511e00e132e03,0x10101001500e1001,0xbb0b0dfebbb10110,0x9a3b8e1b10011001,0x1e2df93b93b3b93b,0xb0b3b90b0b93b93b,0x791a223b3e1b21b0,0x5923b295b3b1973b,0xb4a2df923b293b3b,0x33b3b39523df13b0,0xf2e1b20f1e1b10b3,0xb3b2e1b20f1b1b20,0xbebaebaebadba1e1,0x23df0b630dfaa3b0,0xb0b3b3b0bdb1ddb6,0x112100e10b3b3b0,0x1b5e15e00e10113e,0x15b0e173e171e11b,0x1b7e1092df0e120e,0x51b51b51b51e11b1,0x3df4e11f1df8e11b,0xbb0fdb823df2e172,0x23df285b2e1b5e1d,0xa4a2df823b743dfb,0x5b6c2df3bdb3ba88,0x1b0b3b3b0b1e5b3b,0x781802fe1b20e1b2,0xb25b25b5b55b1878,0x33abab10b0e1b1e5,0xa982df1882df0b38,0xa8c23df0b1e5b8a8,0xb3e5bd23df5b0bab,0xb0b5b5b0e0babab0,0x843df5205501b500,0xf060eb010015520,0x70e570e51001bb0f,0x51e155117e511e51,0x20e50e15b1517575,0x55335511e72df525,0xdf115511f72df151,0xb615115151515161,0xcccc0e166b11bb6e,0x943df5205501b501,0xc2df0eb010015520,0x52510015b005b007,0x15517e5155175257,0x114df0e51125250e,0x533552e1a72df0e5,0x5115151d72df1515,0xab11e5b151151511,0xe13e015b5b11ab,0x24e15e00e101e121,0x51b52e11b2e17121,0x214df9e11b51b51b,0xf0e120e1672df0e1,0xf4e12f1dfae1872d,0xf80f133df2e1033d,0xf2e1b5e1a91df80,0x23b5b76f5ba0f26a,0xa0f6a3ba0fa56a0f,0xf6a0f3b374dfa0f,0xb3b3b0b6c3b6c3ba,0x76f51b21b21b51b0,0x6f3e1b76f1e1b21b,0x1b6b2e1b76f0e1b7,0x77933df733df161e,0x1bd52df1c52dfa76,0x2df2626c533df60e,0x352f6b10bf62dfe6,0x372df1272df0b363,0xdfa6ca6aa833dfa6,0xb52faa633df0bd22,0x6b0b0bb91df66c60,0x5b7e20bcccc0e0b6,0x2e1bee25b03fe25b,0xe31b5e21b21e1b5b,0xf533df8187878181,0x2dfe3f8414df043d,0x4e31321b2462df26,0x28a8aa62df1962df,0x3d33df3e22df2e2a,0xe33bf2e2f33df21e,0xb21b1b0e230e2321,0x5b2b60dfa1f2a1f1,0xa1f2a1f2a2a1f25b,0xf2e1b0e20e1b3232,0x3dfa1b332e1bb60d,0x3df433dfa3e1dfe3,0xf30b362df131df14,0x243dfa862df0b349,0xf33c33df0b3f1dfa,0x5005000b330b0b49,0xb00b000e500f59b,0x9b9b0474df9b3e0,0xb50b0b2e039b0ab3,0xb00f500a50b51e00,0x300f50b0b00f50b0,0x101e0b100b0b353,0x770b575033df10b,0xb14f0e0b633df0b1,0xe3c33dfd33df1e0,0xb03300b0b82f30b,0x343df500b0300b0,0x337bf22df505a05a,0xdf622625b61e24bf,0x65b65b2e261e2674,0x61b5b651b61b5b65,0x133df1e31e21e61b,0x61b61b533df0e686,0x3df22e61b61b77f6,0x237b50501e32e2f3,0xe505060e20330262,0xe0ed7d9252dbdba3,0xa54b570f0553c550,0x1b555b551b555b55,0xf160e75105a0a5a5,0x33df5aa44833df70,0xdf8a1b51b775775b,0x1aa1861f8baa243,0xf0055343dfa1e506,0x33550b05522643d,0x43df062db3df20c6,0x612df6676687e60a,0xdf686b336652df86,0x6b180e6886161b43,0x12100e13e0668616,0x63e1511b4e15e03e,0xdf1156f6e16a681e,0x5e1860d604fe1752,0x2e103e10100e13e0,0xe0b7e1510b0e15e0,0x30e1a4f1196f3e15,0xe43df2e1952df0e1,0xd43df2e1f43df3e1,0xbc43df6b032df5e1,0x10100e13e00a1df6,0x57e1510b0e15e07e,0x71196f8e1a5a5a54,0x7ce1552df0e130e1,0x292df646b46b76e1,0x60353df062fb3df2,0x5f1e65652e6053df,0xe67671212271610,0x6b336652df840e24,0xdf6b0e6871617671,0xf0d4166b144665e0,0x484df606b646153d,0x440e04041e020200,0x8c4040e06545eb40,0x2e01010042e04220,0xd4253df004053df,0x4df1c014c0401104,0xd00d1e02020058,0xe065651c1c093b0e,0x212201010d220cb0,0x53df2e0a52df0d01,0x460070d010101004,0x12010010011e046,0xe140e1654514411e,0x7e142e1752df4143,0x2422b2b7e1474744,0xeb445b2b04042b2b,0x1e4a465439f45eb4,0x311fb52df0e4220d,0x4717144553df0e43,0x411f1e4153df0d0e,0x4df6014c416b6b46,0x824df01392df50d4,0x706004007a2df10,0x1af2df0453df07,0x65a4570f1570f411,0xf1e7156165651e7a,0xf14141252df7152d,0x60e1dc0df0e1dc0d,0x164114f1f6553df4,0x14c4c111e711e71,0xe101e12100e13e,0x4a1a3e1511b4e15e,0xe170e127e18aa8a4,0x3df0e1752df0e120,0xe1753df1e132e165,0x817b0df4e1132df5,0x56e44df657e140d4,0x6240c3df426492df,0x60d440d61e78a2df,0xb2b11f2b0d2b0d2b,0x451e71b6551b4556,0x6565182df65a53df,0x60e7172727176565,0x63416752df426241,0xf464953df6de7143,0xd90df464d90df65b,0x84dfeb06b11f0d6b,0x40e04043e0202006,0x4220e0a44eb4004,0xe0e53df00422074,0x101363df400403,0x63df1e0ea0df1e04,0xe014c04011040d41,0xe00e101e12100e13,0x44a1a3e1511b6e15,0x120e170e127e12ea,0x1f53df0e1052df0e,0xdf5e1263df1e132e,0x63df1ea0df4e1232,0x100e13e07e140d40,0x711b4e15e0103e12,0x1b51b5450e11b1e1,0x20e170e15b7e11b5,0x663df7e1f42df0e1,0x563df8e1280df2e1,0xe13e05e14280df4,0x510b0e15e07e1010,0x133e10b332e0b7e1,0x1c12df0e1393df0e,0x963df3e136e1a6f1,0x13e08338332df5e1,0x5e0110106e10100e,0x5117176e1510b0e1,0x1493dfbe18535a5a,0x70e17de17118cf0e,0xdfa08338771e1711,0x11001592dfab0f44,0xac2df0b63df0100,0xabaab1aa11aa1303,0xdf11319b11a33aba,0x12df91f12a3dfc63,0x302df1d63df10e73,0x2df642df1e63df31,0xb9e206f33a63df54,0xe25b5b55b565b65,0xdf86767181787161,0x612df688ed3dfbd3,0xe2718178711e328,0x31282233a63df388,0x784dfac22381e213,0x22e2df22e2df6e2,0xdf40022a5a5093b0,0x1a12df712df00724,0x2df0101424df4010,0x1011e020622df52,0xdf0e00e27e12df01,0x1101e2002200b63,0x200100100201303,0xf5e1a5a5aa1aa102,0x14156f812df1812d,0x81e1c63df1e18b8e,0xe13e23e17227118,0x4e15e20e121e1212,0x1e5b0e15b1e1511b,0xe156f0e177e11e2,0x2114f1dfae120e12,0xe11e22e1f63df3e1,0xe121e12120e13e27,0x5b1e1511b6e15e20,0x4df7e11e21e5b0e1,0xe120e1f02df0e1d1,0x3e12115f1dfae120,0xe25e11e22e1073df,0x4e15e23e12120e13,0x51b50e11b1e1711b,0xe1e14df9e11e21b,0xbe120e120e1e02df,0x11e22e1173df3e12,0x123e12120e13e27e,0x45b3e1511b4e15e2,0xe1c14df7e11e25b4,0x3df7e120e120e170,0xe1273df3e122e137,0x84df0b0e09e11e22,0xe1001e1001011e08,0x3df2e03e2df2e02,0x500b0e0100110013,0xb333b0b3b0b3b00,0x10014c3df012e01,0xdf01001100110013,0x432df01001001993,0xe009f0e0793df0e0,0x3873dffd1df0e030,0xb13b500b0b06bf3,0xb0b00100113b00,0xb03b03b03b03b0b0,0xf52e1551e1551513,0x50b00f50b0b50b00,0xdf0b10e5a0b10b0b,0xb1ab0b10b0b10d3,0x93df51751175110b,0xb532df515a15a1a,0xbb81df0e0b973df,0xb0b30b30ba73df0e,0xf7b39a1dfabab7b0,0x3df3692dfab3054d,0xf03da2df3836b387,0xc2df803f83dfb73d,0xb6b1e36b3c73df30,0xb7b587b88ab6bab7,0x86bab7b6b0b85ab0,0xb293df6b180e3833,0x73df381e6b1cf816,0x93df7818742df83d,0x78381df281df187b,0x88e7f4afc93df86b,0xe3632df833a63df,0xe3e73df390f84f8,0xdf474df9b9b084f8,0xb009b7e00e9b0984,0x4e2df9b9b4e2df9,0x4eb044003b3b0303,0xb0b3b540b45eb3b4,0x502df0403303b33e,0x3df4f53dfe53df10,0xdf222df122df1079,0x942df030422df322,0x7410408f0f93df40,0x2df403b63df07410,0x3df433c73df0e073,0xb555f41e3e83dfd8,0x2ba55a1e0b3b50e0,0x3b0b040b400b2b44,0xe50b50b53b2b3b2b,0xb50b52e0b5500f3,0x40b410b0b440ba0e,0x45a40a3df543e0b1,0x32df5a5aa7514751,0xdf0b40eab47b0e58,0xdf0b00b430b34093,0x3df01792df3b0154,0x401001ba2df104c,0xdf2b00793df4002b,0x1bf2df0593df07f2,0x1c72df10b0d3df0b,0x40b456b0b446b144,0x6d10beb0beb0b0b5,0x7cf6b11e43df116d,0xf1693df17cfa4f6b,0xf18f1132f411a42d,0x36d11732f741146a,0x932df414d63df174,0x193df6b46b46b0e1,0xdfab33071f436b34,0x3003036e00e30a84,0xab3b003b3b02e300,0x533b2e33bab3bab0,0x593df03300b350e3,0x1033103030702df0,0x3a3df10f0d42df3,0xf31033033010f5af,0xf2e373731073073d,0xe350e0e8f2e3183d,0x300e309e3553e350,0x50b50b2e50b50b53,0x1e0b1e30b0e35535,0x3df5a0b310e312e3,0xdf3133535335aa4a,0xdf2e373751375173,0x300e53d1df2e3283,0x3010013103013303,0xb133003300303030,0xbab1a0b1ab10bab0,0xb350e352e30bab0,0xf1693dff43df1331,0xf0e31131129f802d,0xf15a3dfd40df13a6,0x63df311d40df961d,0x311739b31133113e,0x83df2e3d73df3737,0x5fe30e14d1df2e33,0xab442eab3300e300,0xf352e3abab4ab4ab,0x3e82df30b350e300,0xe3902df44c43df0e,0xdf44e42df310e312,0x3df314e34d5f46a3,0xe73df37373137327,0xf343df51e390f3e3,0xdf6d892df56d254d,0x93df6daa2df6d993,0x3df6d1e7cc2df6df,0x5a93df5cf2df6d3a,0x82df50a3df5b72df,0xc82df54a3df51e72,0xf719fc9f32fd43df,0x92f5a3df963df7a4,0xfc93df796f7b42df,0x1a3df77bfa2f6a3d,0x2df50354df0b01e7,0x8a3df01001100199,0xb117713030dc2df0,0x710b5350b50b5150,0xf171171171711711,0xdfa6f1312cf19a3d,0x443df5ca1df337a3,0x1e7a92df5bc454df,0x82bc5c3dfca3df28,0xdfbcea3dfbc5b2df,0xdfcbcb2d0df8ec2,0x551e79ccbcbbc82d,0x5fa3df51b8551b0c,0xf850b3df0c5382df,0x717a80df5cb5d82d,0xf282cb1800fe710e,0xf383cb180e756f9c,0xfcbcbda3df81230d,0x80dfcbcbf80df863,0x80dfcb8cbf80df8f,0xb92df50554df0b0f,0xf07b3df010011001,0xdf2df08b3df0fc2d,0x50b50b5150b11771,0x1770e1711710b50b,0xa4f18c1717178af1,0xb3dfee1df19b3df1,0x28e016f69fab3df6,0x501b03fe01020e0,0x12e065656554550,0xde0770e020010202,0x102e1df02020e07,0xfaae040d60d4612e,0xe02e100111e0b84d,0x11403df2e05e2df2,0x501b0e01000e100,0xe1001a9a9a4490,0x1001824df0120112,0x2020e0101101010,0xdf10194f02020e07,0xd4fb3df1132e0eb3,0x1ee21000e1001140,0x3df500501b4e0be2,0x1e01e252482df51c,0x4e21e00e212e212,0x2ed1df0e0324df9e,0xb1df2e212e01020,0xe2c84dfa4e2021e0,0x6e2df2e22e122111,0xe01000e122113e2,0x11e2a9a900501b,0x22101012211220e1,0x4df1e01011001221,0x1e0115e246f0e042,0xb0122110011e211,0x1000e100119b509b,0xb1177130309b09b0,0x710b5350b50b5150,0x717371df17711711,0xf13136f13c3df171,0xe298f332c3df0e1d,0x5a565b65b1e28282,0x71df870817871228,0x807870600e38224,0x381e26981df86767,0x133124222e32c3df,0x2425a0e54b5a40e2,0x54544e52f2df4924,0x45455a5a5717140e,0x3df7570407570405,0x4da550b0b555b51c,0x51331422850f40e5,0xdf4261e739f50e1b,0x443b6bb2df6241d3,0xf2df2b280df2b63b,0xb4551e70b2b3b0be,0x51b1b51b4511b551,0x2e7171b51b51b51b,0xdf6ce79af4e79af1,0x3410bebf426246c3,0x1df4647c3df61436,0xccc0b0b4640b0b2b,0x281e75b50e1b50bc,0xdf823b2d3dfac3df,0xd2df3bcc3df3bcb2,0xb3b3b0b1e5b3b5b5,0x511b251b1b251e70,0xb51b1b51b1b51b5b,0x710e7171b51b51b1,0xfdc3df6c3df800fe,0x1df7d1dfeaf8524d,0x10b383ab10b0e78d,0xbab0b1e5bbc3df5b,0x1b00b0b5b5b0e0ba,0x1001100100f501b,0xf0ab06d2df0fc3df,0x1b5151b11771ff2d,0x11711711b51b51b5,0xcc171717671df177,0xabec3dfcc1ab1cc1,0x2df2625b63b1dfab,0x1b51e65b660dc0db,0x7a61767165b661b5,0x667676c3df668866,0x67c3df66767f81df,0xbc3df5b66e81df0e,0x363ec3df6b662262,0x465b4164d1440e63,0x404092422b67c62b,0x45440e04093b2b46,0x471711e41b41b545,0x7c3f447479c3df5e,0xc3df04422cc3df74,0xb1445b482e03343f,0x2d84df6214d3b440,0x1c2df62e21b2df0e,0x5bdc9dc930e26262,0xaf8f3dfa43df65b6,0x8b3f8c53dfbe1dfd,0x1e328bf2e23b73df,0xdf621e31e28bf4e2,0xb93b9326266e2e84,0x53df404065b65b3,0x3df827f8063df38f,0x43e20330242e23c7,0x8d3df37d3df1e233,0xc26263bdc65b62e3,0xe61b61b65b0e65b0,0x660c6abb665b65b1,0xb5b65665b66ab7b8,0xb665b662620b6ab0,0xbdc65b66336b6225,0x1b51b51f2df26264,0x7b866563df5a54e6,0x4d0b445b665b66ab,0xb6225b465b4660b6,0xa2df8bb754df6336,0x2df28282b8f3df8f,0x865b65b85bb5665f,0xe81e67678b43df6,0x41888b0e8b93df6b,0x5f2826e0df88b84,0xad3df6b882284884,0x2df8bb854df83383,0x2df282809f3df00b,0x7165b65b85a5668f,0xc93df6b80e686871,0xc144781df888b0e8,0x882284884805f184,0xafe283383cd3df6b,0xe33e26443e6445b0,0x4153df44481df461,0xe3e73df31e2464f4,0x36d1df25d1df1e21,0x17e21e32680df23e,0x615b611221de2122,0x11e21e61b6561b65,0x118117611780e133,0xe1311f73df121216,0x313e2111e3115e21,0x5b65b0efe2122113,0xe21e61b6561b6566,0x71df7fd3df161e31,0x6e61df0e3df6761d,0x38e21e3183df31e2,0x10fe21e33e212e31,0xe25e1b50e1b52e1b,0xba6761a7bb163e33,0x1e3283df31e26aab,0x23e33e212e3138e2,0xb6551b4551e712fe,0x1735351e26554551,0x5e23e71e25e710e7,0x23e33e212e313221,0x411221ee210e217e,0x541b455b5b445b14,0x1140e13311e21b5b,0xdf12121741174114,0x13313e21e1311583,0x32e3df11e3df15e2,0x54df0b011221e13e,0xdf01001c92df3b09,0x3010017d2df03e3,0xb10bab0bab1a0b13,0x4e3df10b33ab10b0,0x2f11653df16f1df1,0x1390f1a32df1311e,0xf13190f1e33d3df,0xd92df0c0a54dfa09,0x8d2df08e3df01001,0xf820b04df9e3df20,0x110018002c00ce2d,0xc1ba58a0ca0c188,0x11aa1a80caa81b85,0x1181128112811818,0x93df6b0df683df18,0x286b0df16b0df11d,0xdf2c87822c77e3df,0xe14c4c19bf82cbe3,0x4c84c4c0e13834c3,0xf54bb54df543df51,0xb2c442c4b1e7e92d,0xdf4b24d04df424b4,0xbfb4b2c4b2c4bde2,0xdb5624df451e7ad4,0xb45b923df55782df,0xc51ba82df1bdb551,0xe7a60df5fb5b0f52,0xc90df3e727172714,0x3df4d3df5e7e93df,0xc90dffbabf42c4dd,0xdf7e3dfc90df4fb4,0xb341fb1422c24ae3,0x1b502cfbfbfc143f,0x552060401001550,0x1bb07d0ee2df52,0x1e570e576e515511,0x11751151150e1551,0x461e151151515175,0x25fe3df511641146,0xccc0e130e5115525,28]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w2,w4,w3,w0,w170,w1,w5],[w2,w4,w3,w0,w31,w9,w1,w5],[w2,w4,w3,w0,w31,w1,w5],[w2,w4,w3,w0,w27,w1,w5],[w2,w4,w3,w0,w34,w9,w1],[w2,w4,w3,w0,w34,w1],[w2,w4,w3,w0,w9,w57,w1,w5],[w2,w4,w3,w0,w9,w346,w1,w5],[w2,w4,w3,w0,w9,w11,w1,w5],[w2,w4,w3,w0,w9,w171,w1,w5],[w2,w4,w3,w0,w133,w1,w5],[w2,w4,w3,w0,w57,w11,w1,w5],[w2,w4,w3,w0,w19,w1,w5],[w2,w4,w3,w0,w38,w1,w5],[w2,w4,w3,w0,w69,w1],[w2,w4,w3,w0,w11,w1,w15,w5],[w2,w4,w3,w0,w11,w1,w134,w5],[w2,w4,w3,w0,w11,w1,w45,w5],[w2,w4,w3,w0,w1,w580],[w2,w56,w3,w0,w1,w5],[w2,w40,w6,w3,w0,w1,w5],[w2,w13,w6,w3,w0,w1,w5],[w2,w8,w6,w3,w0,w1,w5],[w2,w8,w6,w3,w0,w5],[w2,w6,w20,w3,w0,w1,w5],[w2,w6,w30,w3,w0,w1,w5],[w2,w6,w7,w3,w0,w1],[w2,w6,w3,w10,w0,w1,w5],[w2,w6,w3,w0,w11,w1,w5],[w4,w6,w3,w0,w9,w1,w5],[w6,w3,w0,w9,w1,w5],[w6,w3,w0,w1,w15,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 913) (nx := stop_x_7) (decHints stop_P 2454 [0xd401001eddb0eda0,0x74b207420ed4b0e,0xb1440e100118b08b,0xb1ba541b45dba44d,0x141140e1aa1adbad,0x83df141417411741,0x3df0e16d16d116dc,0xf3df14c4148b46d,0x1167f428b241f3df,0xdf214c4c0e134c34,0x7e2df2e2f84df574,0x93b930e27e2df2e2,0xb82df0c7f3df0c3b,0x893f8163df404029,0xe23344e23d83df42,0xf57f241e20330240,0xfe23e35f3df34f3d,0xc6f3df0cbb880c0f,0x850c1b0c58582df0,0xdf1e31e24d0df21b,0x7818781887af8253,0xe3e83df3b32df2e2,0x57f21e39b1dfae21,0x74df4e23212e3132,0xe22b2df6e2094df6,0x8e21c2df228e2df2,0x959dc9dc9dc9dc93,0x3df1e31e21b9591b,0xf7f1df48f9f3df35,0x27d12df19791d53d,0xe39e21e3f83df31e,0xb901e212e3135e21,0xb99b0194df774df9,0x9b0ccf9009b3e09,0x30ccf9b92c2df0e,0x9093b03b44904403,0xb9870df40b4870df,0xe53df040403b3390,0x10bf3df410037f00,0xe034004030f12df4,0xb0301e34337d3df2,0xf41e35f3df4f3dff,0x10019b9b09b0b081,0xb1303010019b09b0,0xb870df0b870df1a0,0xb33870df10b0b10,0x3df18f1df1af3df1,0xc32df131189f11f5,0xb1df338d3df139b1,0xb4b67c64ba9f131a,0x2df4924242460e44,0x545b450e493b4b3f,0x405451e43b1b41b,0x1b4424243b50f5e4,0x445b46f3df554242,0x4df44d3b440b0b,0xe40e97c990330422,0x94494b3f2df49490,0x402e491b41b420f4,0xe4722df4404863df,0x47f3df50e43bc4f3,0x4cc3b440b0b4450f,0x42242204df104df4,0xdb4b03343304df04,0x40404b44b4b294df,0xb9f2df492424244b,0x3b449a545db4fb4,0x474717263df41404,0xb41e044f93dffb0e,0x8110202774242008,0xd4c44af3df1448b4,0x4df04422404df16,0x99394df99033435,0x594b9f2df4949404,0x70363df409449954,0xb4816e044fb0e474,0x6dfb44bf3df0448,0x3704df04422604df,0x3ba88a5b2e1b0334,0xdf289d2df3b004df,0xe2df823b314dff04,0xb3b3b0b1e5b3b5bf,0xe1b22e1b5b2e1b0,0x81878188a8a9e1b2,0x8093df0b1e5ba5b7,0xb5b22e5b25b0baba,0xbab0bcb1df4e5b55,0xb383ab10b0e1b0ba,0x554b0bab0e5b0b10,0x2e54b554b4b0404b,0x5a451b1e55b55454,0xe575717663df415,0x547d4541e50a3dfa,0x48b481147757755b,0xb555b5014df1a41,0xdf643df554da550b,0x8b1e7f92df58bf54,0xdf28ad2df8b404df,0xf2df828b224df614,0x3df88b714df8b84,0xf5014df51e71e8b0,0x51b8551b0c55682d,0x12e77d58b58550c5,0xa3df580df7e710e7,0xc14df514df282e71,0x88b814df8b81828b,0x80df8b8b580dfa8f,0x230df3838b180e75,0x80df8b88b580df81,0xa2dfdb0064dfa05,0xdf4b0724df401001,0xf4b20424df420cd2,0x4110018b08b06f2d,0x41b45dbaa4a4db14,0xe1aa1adbadb1ba5,0x4141741174114114,0x2a3df5b0df493df1,0xe15b0df15b0df11,0xbf48b4ed3dfbd3df,0x247514df114c411b,0xc1e134c34117428b,0xf50164df0b0114c4,0xf0504df010011a2d,0xf0f14df01001bd2d,0xb10b50b51771103d,0x17117110b50b5150,0x16d32f1717117117,0x1df02f024dfcd3df,0x7d8b79f1124df1fb,0x8092921e8b494df,0x93b97d10f8b8b0e8,0x453df0a5a57d8b3b,0x10f717110fcb10f0,0x3df008b8b3a3df8b,0x714df8b10f48b40e,0x14df8b10f8b228b2,0x10f78b7228b227a,0x4c10e0338b3f14df,0xbb8bdc252a55a14c,0x565a58586e5bb0a0,0xa554a3dfa571711e,0x4dfa55220c4a4bb5,0xb0b5757225227b1,0xb4b1aa1aa0e53355,0xb0404b2424b44b44,0x545db445bdb4db44,0x553df44f82df4a54,0x474717373df411e4,0xfb1e482e46a3dffb,0xe42242814df8b44,0xb4747121227c14df,0xfb48b43343024dff,0x210e213e214c41fb,0xb50b5177112216e,0x21221717115311e2,0x2113311e21711712,0x13a2df1b01b1b012,0xdd2df0f24df0100,0x11001203df0134df,0x111b1b15e1b11b1b,0x70df1470df1470df,0xf11c24df1470df14,0xf234dfd24df19e0d,0xcccc11cccc1b8f73,0xf5e01b1e020e0201,0xb6e0974df2e0874d,0x72df0e0d54df3e01,0x6e0972df02020e07,0x10e0107e1b2e01b,0x434df4e09f1df2e,0xc8f80f80f534df2e,0xda74df8da0f265e0,0xa0f1b5b62a0f23b8,0xa0fa0f6a3ba0fa1b,0x6a0f3bd74dfb74df,0xf3bc74df6c3ba0f,0xd2f1b0b3b3b0b6ca,0x3c044dfe34df061b,0xf0e52dfa3c6264df,0x6ca34df60e1bf52d,0xb172df072df262,0x472df0b363352fcc,0xb6e1df1e1b572df0,0xfb34df1e1bd2f2e1,0xa61e1b6b3e1bc34d,0x32dfa6ca6aaf34df,0x60b52faad34df0bd,0xe0b6cc0b0bcbf66c,0xdf74df1e20bcccc0,0xe2184df3e21b5e28,0xa6e2a1f0e2384df5,0xa3c4e1df3c644df0,0x944dfa34df834df0,0x562df04ff3fe54df,0xdf4e30321b2762df,0x4df2e1bd62df0c62,0xfa1e31b5e21e1bb3,0x2df2e2a23cfab44d,0x44df21e3544df3e3,0xe2321e39c1df2e28,0x1f2084dfa1f0e230,0x2a1f21ba1f1ba1fa,0x1fa1f2284dfa1f2a,0xdf744dfa0e23232a,0x2fa44df934dfa5e1,0xf0b349f30b662dfc,0xe1bc34df2e1bb62d,0xf1dfac44dfa1b332,0xb0b49f33444df0bb,0x4df0e020a000b330,0xe0484df5e02020b8,0x3e0a01b7e0584df2,0xe06aa6aa6a66a60a,0x852df02020e03c6,0x2b62b6be0d44df7e,0xc84df01e25b227e0,0x1b0e0ae2784df9e2,0x1e01e2a21ea3e0a0,0xdf0e0064df0e00e2,0xf1e03e29e0202b12,0x2021e01e22e0f44d,0x884df0000f9b9b1e,0x9b0984df9b3e09b0,0xb039b0a84df309b,0xe1dfa0b434df000b,0xdf0b24f0bd34df07,0xbd1f33444df544,0x30d02df0154df033,0xf0254df3c0c42df0,0xdf3c03f44df03ce5,0xb22dbf33054dff32,0xe2094dfd84df5e25,0xf6534dfae2e84df5,0xf61b6a34df668e1d,0xe2844df21e61b675,0x1df3c754df061e31,0x668f854df63c6068,0xf1e21e3054df31e2,0x3d8f3e202e3032d8,0xed003c000e51e21e,0x5204bed0294df4b0,0x494df8b0ed4b203c,0x70f053c52e08bed0,0x44df3ca4b4bf34df,0xfb44df1ba3c51b53,0xe0aa0a33f8bac44d,0x3c3c53c500d44df0,0x254df6d3c05050,0xb4b854df0e03c03c,0xf54df3c08b4b04b8,0x64df03c03c528b25,0x8b8b0e0333c8b351,0x620f97c620f90e20,0x7c620f97c620f97c,0x95b20f597c920f59,0x39b97c61e220f97c,0xdf7c69eb97c9b61e,0x20f5b97c97c69374,0xb97c220e7c95995b,0xeb6dbdb69b9339b9,0x74df9beb22aceb99,0x6db2260e29b9b334,0x1e2574df9b9b339b,0x32399b33774df9b9,0x4df7c0cf7c874df2,0xc34f65f7cd74dfb7,0xc5b20f7c8de74df7,0x43f22284df184df7,0x4df484df9b339b7c,0x4df684df4cfaaf29,0xf22784dfacfa3f39,0xb9b33984df9b042d,0xd1df22e84df0e29,0x2f84df9b9b339b9b,0x9b33194df9b99f1e,0x1dffd974df23239b,0xfd22ffdc74dffdae,0xe31e28d2e2384df2,0xcfbaf494df584df1,0x6e21e3a84df35e25,0x8e21e3f8f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 288 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w249,w2,w4,w3,w0,w1,w5],[w58,w2,w4,w3,w0,w1,w5],[w14,w2,w4,w3,w0,w1,w5],[w12,w2,w4,w3,w0,w1,w5],[w26,w2,w4,w3,w0,w1,w5],[w16,w2,w4,w3,w0,w1,w5],[w47,w2,w4,w3,w0,w1,w5],[w51,w2,w4,w3,w0,w1,w5],[w90,w2,w4,w3,w0,w1,w5],[w25,w2,w3,w0,w1,w5],[w48,w2,w4,w3,w0,w1,w5],[w17,w2,w4,w3,w0,w1,w5],[w33,w2,w4,w3,w0,w1,w5],[w2,w4,w6,w3,w0,w1,w5],[w2,w4,w20,w3,w0,w1,w5],[w2,w4,w30,w3,w0,w1,w5],[w2,w4,w7,w3,w0,w1],[w2,w4,w3,w80,w0,w1,w5],[w2,w4,w3,w96,w0,w1,w5],[w2,w4,w3,w10,w0,w1,w5],[w2,w4,w3,w0,w9,w1,w5],[w2,w4,w3,w0,w57,w1,w5],[w2,w4,w3,w0,w11,w1,w5],[w2,w4,w3,w0,w1,w15,w5],[w2,w4,w3,w0,w1,w134,w5],[w2,w4,w3,w0,w1,w173,w5],[w2,w4,w3,w0,w1,w45,w5],[w2,w6,w3,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 288) (nx := stop_x_8) (decHints stop_P 2330 [0x2211b2210e210e21,0x1ff1df22186f215b,0x2131210e2bf1df22,0x2216e210e213e231,0x13311e21e5b17711,0x1161f1271e217171,0x211220e13311e213,0xe270e25b0e21b8e,0xe233e262f226d1df,0xe31e27e5b04fe230,0x1e243fd1f53fd6f1,0xe3233f2e21e392f3,0xe1f1da1df0211e23,0x712df1b99fa5b120,0xfa3f18d5b93fa1b1,0x1247f02f10e7080d,0x1313196f16cfc3f2,0x171f42f0a9fa096f,0x7f055f079f1012f0,0xf71100127f057f01,0xfa42fa42f45f17d3,0x7a3f11aa1a42fa42,0x96f37f1717183f1e,0xfb3f96f196f1189f,0xe14c4c11b2fd1f81,0x5f16f22f2214c4c0,0xf1b34f5b5b22f1f3,0xdf02f69f5b5b1bf6,0xe2d8fb9f7e6f7141,0x90f90f62fc9f44f0,0x41df90f339b390f3,0xa7f77f2002df90f6,0xf224f2e2f2d2f5b2,0x7f5b3232e265f285,0x14f5b54f5b04f5b9,0xf75fab335b5b225b,0xc2f2291ff3fb2f95,0x4f90f90f3387f90f,0x3390f233f0e2c9f4,0x72790f23290f390f,0xb0e71b0e720e798f,0x72720e7080df2e75,0x4f1e79b31e76e1df,0xcd51df1af57e1dfa,0xca5f8c1e7351df58,0xd7f8ca51df8c0af8,0x5c7f5b5f51e71e8c,0xa4f58c5251df53af,0xfc5f2af7e783f3e7,0xfa4f8c8ca4ff3f43,0xb1df722a4f8c8ca4,0x25b0e71b0e722773,0x1df0e7202df0e70e,0x1e79b31e786f77cc,0x2d5f08f25e1dfa6f,0xf7f25af27272e7f5,0x5961df51e73232e2,0x3e7ab5355b2254af,0x2e718fa6f77270e2,0xa6f33a6fc2f2228f,0x1b14b1df0212323,0x2df51b15b1b10e72,0x251b18b1df51b130,0x131311b19b1df521,0x18d501b1b04c0df,0x5b048f0471df010,0xb0e71b11001171df,0x111b51b51b51b571,0x1745f19af70e151b,0xf14c0df118af1717,0x4d4d104f5b5b371d,0xb26f1b21b14d5b11,0xbf1b71b73e1b20e1,0xb21b20e1b5b1b1b8,0xdf1b31b30e1b9bf1,0xa3b68fa8d2e1b3c0,0x5b3b771df3bbaf3b,0xe1b0b3b3b0b58f5b,0xe1b8d1b8d4e1b8d1,0x7fad71dfa1e1b8d2,0xaae5f0b4af5b5bac,0x4f1e5baaf0b3c0df,0xb4d5b0b0b4d4d0b1,0x1b2e21b1b5b1b220,0x5b0e1b5b1b71b70e,0x1b1b5b1b1b5b0e1b,0xb1b21b1b25b1b1e3,0x2381df2a2281df25,0x81df225b22f71df,0xe23e1b5b2e1b3232,0x481dfa1b331b21b0,0xaf0b5b225b251dfa,0x30b5b225b0bab33c,0xb8d9b0b2320b30b3,0xd5b8d5b8d5b8d5b9,0xd9b39b39b5b225b8,0x2e29b29b29b29b28,0xdf71feaf681df323,0xf9be7f22781df351,0x2981df9b9b33881d,0x7023239b339bd2f2,0x2215ba1b11ba5b17,0xe1f1402df0bf78f1,0x22faf10b1dff81df,0x19b12b1df091df21,0x9b9b29b9b29b1313,0x1e29b29b27227021,0xa790df1770e12011,0x31a22790dfa790df,0x1221779f1f5f7113,0xf9b19b119b88f172,0x321133124f22291d,0x1df5b72f9b5bf9b1,0x5b72f1be61df1bb9,0xdf7f91df78fb81df,0xf0e2ca1df2bf7e41,0xfa91df1e21bf691d,0x29b9b1e39b9bea1d,0x29b29b29b9b29b9b,0x3232e29b225bf9b2,0x2f48f72f0a1df72f,0x2f771df72f2a1df7,0xdf9b339bf71df227,0xbf0af17f3a1dfc91,0xb9b334bf9bf7f223,0x39b9b65f221a1df9,0xe25b2e23239b9b3,0xf0e270e2faf0e21b,0x30e233e2f1f0e21b,0xdf5b9a1df5b09fe2,0x2e258f5b84f5b171,0x7bf7a1df1e3081df,0x1e36bf31e2d7f27f,0xb1b221b3e21e31e2,0xb29b21b9b1b8d1b9,0x229b9b2122df9b29,0xd1b0e2323229b25b,0xe1b8d0e1b8d0e1b8,0xe1b1e28d0e1b8d0,0x1bab1df0e1b1e39b,0xe1bbb1df0e1b71b7,0x1dfcb1df1e1ba2f0,0xb0e1bc1f21b0e2db,0xfa0c1dfa1b1b1e39,0xb33a8f0b08f22a1a,0x30b77f22fb1df0b9,0xf0c12dfa023230b3,0x1200cf021681df39,0x91df0c8f0100178f,0x110017a1df0cbf0c,0xf17711b15ba1ba5b,0x1a39fa39fa39fa39,0xbf10e796fa3f11aa,0x164f38f2128c1dfb,0x7080df13131080df,0xf1717177a3f1dbf7,0xfb8f1080df114c1d,0x4c4c1175fd6f9c1d,0x2d12dfa214c4c0e1,0x2be1df021781df5b,0x24d1df21201faf12,0x1ba5b112011e23bf,0x5ba5b17711b15b5b,0xf122113315b225ba,0x2f1112df5d1dfbb,0x6f10e7061dff51df,0x272717186f131318,0x11f8f86fe8f17721,0x1f223d1df86f186f,0xa8f9b11320e13319,0xb881df00f9be12df,0xf779be81df9bfbf9,0xdf9b4bf9b46f9b88,0xf09f00f6bf9b0e1,0xf00f8af7700f7af0,0x94f00fe5f00fed1d,0xf3c1df0e9bcaf00f,0xd1dfe51df73ffd1d,0xc1df6af82f2e1df0,0x8f789f37f4e1df74,0xf36f18f761f7f8fe,0x29b9b287f92f3e1d,0xb279b070227229b5,0xb007700202e29b29,0x8f5ee1df51b01e75,0xe20530281df2256,0xb7071e20712f0770,0xf0778e1df0707009,0x71e2ae1df077131d,0x9b370701cf9b707,0x3200330e2f222cf7,0xe722e78d50e1b52,0x3b3f1df3b591df72,0x9a1df5b5b3b0a1df,0x1b3e71b70b3b3b0b,0xb51b51b1b51b8d57,0x9e7d3f4e71b51b51,0xdf0e7e3f0e7fe1df,0xffd0df1e727270f1,0xf1df779b31e71f1d,0xb4d4d0b97f5b5b2,0xdffb1df20b4d5b0b,0x22cf2981df5b2f12,0x2df4f1df22291df,0x25f1df21bf74f227,0x1df5b3232e21a1df,0x1df5b5b371df5b2f,0xb1b671df5b5b1b6f,0xb225baaf5b7f1df5,0x1dfbbfabfab335b5,0xf7f9f031df67f78f,0x1df2afb3f9f1dfb8,0xf3336f62f28f223d,0xfc9f44f0e262f62,0x62f62f1e362f62f9,0x62fc9f44f0e23cf2,0xdf9b9b2232362f33,0x9b20e9b2222df122,0x9b5bf9b229b229b2,0xf9b3239b2e25bf9b,0xf471df20f3f1df20,0x5b20fbaf20f19f20,0xbe71df5b20f1b7cf,0xb339b381df2220f1,0x1dfa5f55f29fc8f9,0x25f7d02dfec1dfdc,0x224d1df7161dfe1f,0xe29b9b3346f9b5af,0x39b9b85f225f1df0,0x2602df502df9b9b3,0xb802df9bf1f07f1e,0xe9b39b0e3902df9,0xee1dfa8d2e1b2323,0xb2a1df3b19f3ba3b,0x3b5a1df1b20e1b21,0xb0b3b3b0b84f5b5b,0xaf02dface1b8d3e1,0xe1b71bfc1df1bb5f,0xdf0b961df5b5ba70,0x5b1b0b2c0dfaaed1,0xb54f1e5b7f1df1b,0x21be02df1b0b4d4d,0xb31b2c0df0e1b21b,0xf50b4d5b0b1b1b31,0x2e7eaf5edacf0c1d,0x73a1dfed29fedf5f,0x312dfed06f720e72,0x2e76ded6ded7bfed,0x7d71df5f02df59af,0x81df58cf51b2e75b,0xae7dbf7732f56d54,0xf796f3e74e1df32f,0x32f95f53f9cf9f1d,0x727012df732f6d6d,0x31e7212df32f1e72,0xe232f6d6d32f779b,0x5b309fe2322df5b0,0x31b2e25b25b2e25e,0x1df57f312dfcbf1e,0xf372e27d1df2e2a5,0x2e24cf2e21e30e1d,0xe230e235e21e3d9f,0x21b3e21b25e1b10f,0xdf2e23afa8cfa3e3,0xe21e394f372e28d1,0x21e3c41df2e25cf2,0x10fe230e232e231e,0xe25b2e25b55b51e7,0x73e2721e735351b2,0xf2e2ef1df2e23e72,0xe2612df36e21e3e9,0x2e27e5b0efe29b31,0xe3daf21b2e28d25b,0x2c5f81f9cf9c1df1,0x33e1df372e2ebf2e,0x3e3290f3e23cf21e,0x9b2230e232e231e2,0x2df9b29b29b28d9b,0xb2322df229b9b222,0xb7f1b812df323229,0x12df1b63f1b56f1b,0x39b1b51f22b12dfa,0xdfa9facfc12df1b3,0xf9bd5f22d12dfd51,0x2f12df9b9b33e12d,0x23239b339ba7f2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10:=[[w2,w4,w3,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 62 [0xb53f8d9b17fe1f9b,0x9b02f9be6f9ba2f9,0xe9b25f9b83f9bf6f,0x73f8d43f8d63f8d1,0xd92f8d45f8dd6f8d,0x2fb2f35fdcf9b9b8,0x33fc1f71f07fd1f8,0xdcfdcf9b9bf1fdcf,0xbdcf61f51f79f69f,0xdcf9b9bdcfdcf9b9]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1157141473184902826
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 37) (p2 := 45) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127438__k13

theorem PEqualNP.Outside.V_meta_127438__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157141473184902826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157141473184902826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127438__k13.upper, PEqualNP.Outside.V_meta_127438__k13.lower⟩
