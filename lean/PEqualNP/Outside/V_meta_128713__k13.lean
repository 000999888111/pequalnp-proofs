import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128713__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o d uz kz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM : Nat) (ka kb : Bool) (o d : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o d uz kz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  let o0 := Nat.lor oR kz
  let d0 := Nat.lor dR (Nat.land oR kz)
  let oA := Nat.lor o0 kaM
  let dA := Nat.lor d0 (Nat.land o0 kaM)
  let oAB := Nat.lor oA kbM
  let dAB := Nat.lor dA (Nat.land oA kbM)
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true true oAB dAB hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true false oA dA hs1 with
  | none => none
  | some hs2 =>
  let oB := Nat.lor o0 kbM
  let dB := Nat.lor d0 (Nat.land o0 kbM)
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false true oB dB hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false false o0 d0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o d a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o d kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o d uz kz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oM dM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM dM kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM ja jb oM dM hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM dM uz kz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  set d0 := Nat.lor dR (Nat.land oR kz)
  set oA := Nat.lor o0 kaM
  set dA := Nat.lor d0 (Nat.land o0 kaM)
  set oAB := Nat.lor oA kbM
  set dAB := Nat.lor dA (Nat.land oA kbM)
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true true oAB dAB hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM true false oA dA hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      set oB := Nat.lor o0 kbM
      set dB := Nat.lor d0 (Nat.land o0 kbM)
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM false true oB dB hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
            (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
          intro ex; rw [List.map_append, hfstR]
        cases ja <;> cases jb
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) hchk
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq hfit
              (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun _ => exCov_snoc hexR hvz)
              (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
              (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hchk
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h3
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
            exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
              (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ hh => Bool.noConfusion hh)
              (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h2
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
            exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
              (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ hh => Bool.noConfusion hh)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
        · cases hu : u
          · subst hu
            exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
              (fun hh => Bool.noConfusion hh) h1
          · subst hu
            obtain ⟨vz, hvz⟩ := hwz rfl
            let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
            let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
            let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
            exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq hfit
              (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
              (kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
              (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
              (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
              (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
              (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
              (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xfcfcfcfcfcfcfcfc,0xffffaaaaffffaaaa,0x3333333300000000,0xffccffccffccffcc,0xff00ff00000000,0xffffffffff00ff00,0xffffffffaaaaaaaa,0xffffffffcccccccc,0x5555000055550000,0xffaaffaaffaaffaa,0xcc00cc00cc00cc,0xffccffcc00000000,0x3030303030303030,0xff33ff33ff00ff00,0xcccccccc00000000,0xfc00fc00fc00fc],[0xff00ff0000000000,0xfcfcfcfc00000000,0xfffffffff0f0f0f0,0xfcfcfcfc,0xf0f0f0f00000000,0x33003300000000,0xffccffcccccccccc,0x5555555500000000,0x3333333333003300,0xff00ff00,0xff000000ff0000,0xfff0fff0fff0fff0,0xfafafafafafafafa,0xffffaaaaffaaaaaa,0xffaaffaa,0xfefefefeaaaaaaaa],[0xffffffffffccffcc,0xcccccccc,0xffffff00ffffff00,0xffaaffaaaaaaaaaa,0xfffffffffcfcfcfc,0xf0f0f0f0fcfcfcfc,0xff00ff00cc00cc,0xffccffcc,0xcfcfcfcfcccccccc,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xffaaffaa00000000,0xeeeeeeeeeeeeeeee,0xfffff0f0fffff0f0,0x5500550055005500,0x4444444444444444],[0x3333333330303030,0xff00ff00fc00fc,0x3300330033003300,0xfffcfffcfffcfffc,0x303030300000000,0xffffaaaaff00aa00,0xff00ff00aa00aa,0xffffffffffaaffaa,0xfff0fff0f0f0f0f0,0xccffccffcccccccc,0x5454545454545454,0x5555555554545454,0xfcfcfcfcf0f0f0f0,0xeeeeeeeeaaaaaaaa,0xcccccccccc00cc00,0xffeeffeeaaaaaaaa],[0xffccffccff00ff00,0xfffcfffcfcfcfcfc,0xf4f4f4f4f4f4f4f4,0xfc00fc00fc00fc00,0xff33ff3300000000,0xffff0000ff000000,0xffff0000ff00,0xfffcfffcf0f0f0f0,0xff55ff55ff00ff00,0xff00ff00f000f0,0x3333333322222222,0xaaffaaffaaaaaaaa,0xf0fcf0fcf0fcf0fc,0xff000000ff000000,0xcfcccfcccfcccfcc,0xccccccccffccffcc],[0xf0f0f0f0c0c0c0c,0xfafa0000fafa,0x3333333333223322,0xff00ffff00ff00,0xff0fff0fff00ff00,0xcccc0000cccc,0xf0c0f0c0f0c0f0c,0xffffffff54545454,0x30303030fcfcfcfc,0xfc00fcfcfcfcfc,0xafafafafaaaaaaaa,0xbbbbbbbbaaaaaaaa,0xabaaabaaabaaabaa,0xaaaaaaaaffaaffaa,0x3030000ffff0000,0xccffccff00000000],[0x3322332233223322,0x5555555555005500,0xff00ff00540054,0x3030202ffffaaaa,0xff00aaffffaaaa,0xffffffccffff0000,0xff00ff00fc00fc00,0x2020202aaaaaaaa,0x300030003000300,0xffffffff33003300,0xf3f3f3f3f0f0f0f0,0xddddddddcccccccc,0xfefefefefefefefe,0xffff0c0cffff0c0c,0xc0c00000c0c,0xccccc0c0ccccc0c0],[0xcc00cc00cc00cc00,0xff330000ff330000,0xffcc0000ffcc,0x300030fcfcfcfc,0xf0f0f0f0f0fcf0fc,0x3232323232323232,0xfca8fca8fca8fca8,0xfcfcfcfca8a8a8a8,0xff54ff54ff54ff54,0xafaaafaaafaaafaa,0x33333333fcfcfcfc,0x220022aaaaaaaa,0x330000ffff0000,0x3300330000000000,0xfffffcfcffff0000,0xcc00cc],[0xf0a0f0a0f0a0f0a,0x55005500000000,0xffffffff55005500,0xfffffffffff0fff0,0xf0f0f0f0f000f00,0xcccc0000cccc0000,0xf0fff0f0f0fff0f0,0xfcfca8a8,0xfcfca8a8fca8a8a8,0xfcfcfcfcfcf0fcf0,0x33003300300030,0xfe00fe00fe00fe,0xfefefefe00000000,0xfefefefe,0xffff00fcffff00fc,0xff03ff03ff00ff00],[0xfffcfffcff00ff00,0xccccccccfcfcfcfc,0xfffcfffc00000000,0xfffcfffc,0x300030f0f0f0f0,0xffffffff44444444,0xbbbbbbbb00000000,0xfa00fa00fa00fa,0xfafafafa00000000,0xddccddccddccddcc,0xf0f0f0f0a0a0a0a,0xf000f00000000,0xffffffff0f000f00,0xf0fff0ff00000000,0xf0fff0fff0f0f0f0,0xf5f5f5f5f0f0f0f0],[0x5555555550505050,0xffeeffeeffeeffee,0x5544554455445544,0x1111111100000000,0xcc00cc00ff00ff00,0xcc00cc00000000,0xffffffff0c0c0c0c,0xff00ff00cc00cc00,0xffffffff00cc00cc,0x33333333cccccccc,0xff00ff00ffccffcc,0xfcfcf0f0fcfcf0f0,0xffffccccffffcccc,0x3333000033330000,0xff000000ff00,0x5555050455550504],[0xffff0f0cffff0f0c,0xffaa0000ffaa0000,0xffcc0000ffcc0000,0xffff00ccffff00cc,0xcf00ce00ff00ee,0xfcfca8a8fcfca8a8,0xcfcfceceffffeeee,0x303020203020202,0xfcfcfcfcfca8fca8,0xff00ffffaaffaa,0x330022ffffaaaa,0xffabaaaaffabaaaa,0xffbbaaaaffaaaaaa,0x3333222233222222,0xf0f0a0a0f0a0a0a,0xff32ff32ff32ff32],[0xcdcdcdcd00000000,0xccccccccfefefefe,0x54005400540054,0xcc88cc88ffaaffaa,0xf0a0f0a0ffaaffaa,0xccccccccffeeffee,0xffeeffeecccccccc,0xddccddcc00000000,0x2233223300000000,0x3333333311001100,0x7733773355005500,0x54545454,0xccffccff88aa88aa,0xf0fff0ffa0aaa0aa,0xff03aa02ff03aa02,0xffffaaaafcfca8a8],[0xfeaafeaafeaafeaa,0x5554555455545554,0xababababaaaaaaaa,0xbbaabbaa,0xbb00bb00aa00aa,0xafaaafaa,0xaf00af00aa00aa,0xffccffccaa88aa88,0x33003300220022,0xff33ff33ff22ff22,0xffccffccf0c0f0c0,0xffcfffcfffccffcc,0xff33ff33f030f030,0xfcf0fcf00cc00cc,0xcfcccfcc0f000f00,0x3f333f330f000f00],[0x3033303300000000,0xcfcccfcc00000000,0x3333333303000300,0xff33ff33ff30ff30,0xcf00cf00cc00cc,0xff030000ff030000,0xfcccfcccfcccfccc,0x33333333ff00ff00,0xccccccccff00ff00,0xbbaabbaaaaaaaaaa,0xff330000ff000000,0xff330000ff00,0xffffffff03000300,0xfcfffcff00000000,0xffffffaaffffaaaa,0x2233223322222222],[0xf3f0f3f0f0f0f0f0,0xfcf0fcf0fcfcfcfc,0xf400f400f400f4,0xf4f4f4f400000000,0xf4f4f4f4,0xfafafafa,0xf0f0f0f0f0a0f0a,0xaaffaaff00000000,0xff00ff00aa00aa00,0xbbaabbaabbaabbaa,0xa8a8a8a8fcfcfcfc,0xabababab00000000,0xfc00fc00000000,0xffffffff00fc00fc,0xfc00fc,0xff03ff0300000000],[0xff00ff00fffcfffc,0xfcfcfcfcfc00fc00,0xfc00fc00fcfcfcfc,0xf0fcf0fc00000000,0xf0fcf0fc,0xfc00fc00f000f0,0x33003300,0xf000f000fc00fc,0x3322332222222222,0xcc00cc00cccccccc,0xffffffffeeeeeeee,0x5555555544444444,0x7070707070707070,0xff88ff88ff88ff88,0xffff8888ffff8888,0xe0e0e0e0e0e0e0e0],[0xee00ee00ee00ee,0xeeee0000eeee,0x8888888888888888,0x2222222222222222,0xaa00aa00aa00aa,0xffccff00ffccff00,0x5555444455554444,0xf0f0c0c0f0f0c0c,0xff00cc00ff00cc,0xf0f00000f0f0000,0xff000c0cff000c0c,0xaaeeaaeeaaeeaaee,0xcccccc00cccccc,0xfff0f0f0fff0f0f0,0x5555550055555500,0xaaffaaaaaaffaaaa],[0xcc00cccccc00cccc,0x44ffcc0044ffcc,0xff00ffccff00ffcc,0xff33ff00ff33ff00,0x5555505055555050,0xfc33fc33fc00fc00,0xcfcfcececfcecece,0xf400f4f4f4f4f4,0x550000ffffaaaa,0xcfcfcfcfcf8acf8a,0x3333333303020302,0x3030303030203020,0x303030303020302,0xcfcfcfcfcfcecfce,0xff00aa55ff00aa,0xfcffa8aafcffa8aa],[0xffffaaaaffccaa88,0xff33aa22ff00aa00,0xffffaaaafff0aaa0,0xff0faa0aff00aa00,0x3cc03cc03cc03cc,0xffccffcc03000300,0xff33ff33fc30fc30,0x3cf03cf00cc00cc,0xff30ff30fffcfffc,0x30003000fc00fc,0xfcccfcccfc00fc00,0x33303330fffcfffc,0xcfcccfcc03000300,0xff33ff33fc00fc00,0xfffefffeaaaaaaaa,0xaafeaafeaaaaaaaa],[0xffffabaaffffabaa,0xcccccccc88888888,0x3232323222222222,0xfffffefeffffaaaa,0x101000055550000,0x3030303fcfcfcfc,0x5555000054540000,0x555500005454,0xfffcfffc30303030,0x330033cccccccc,0x330033ffccffcc,0xccfcccfcfcfcfcfc,0xfafefafeaaaaaaaa,0xfc00fcf0f0f0f0,0x33223322aaaaaaaa,0xff00ff33cc33cc],[0xcc33cc33ff00ff00,0xfcf8fcf8f8f8f8f8,0xf5f4f5f4f4f4f4f4,0xff0000ff00,0x3333333333cc33cc,0xffff0000ffcc00cc,0xcc33cc33cccccccc,0xffeeffee00000000,0xffeeffee,0xff00ff00ee00ee,0xff11ff11ff00ff00,0xf400f400f400f400,0xff44ff4400000000,0xffffffffff44ff44,0xff44ff44,0xbb00bb00000000],[0xff00ff00440044,0xffbbffbbff00ff00,0x4f444f444f444f44,0xbbbbbbbbb0b0b0b0,0x4f4f4f4f44444444,0xff44ff4444444444,0xbbbbbbbbbb00bb00,0x44444444ff44ff44,0x44ff44ff44444444,0xffffffff32323232,0x3332333233323332,0xfffafffa00000000,0xfffafffa,0xccfeccfeccfeccfe,0xffffffff00fa00fa,0xff05ff0500000000],[0xfefefefecccccccc,0xfffafffaff00ff00,0x3333333332323232,0xff00ff00fa00fa,0xff00ff00fffafffa,0xcdcdcdcdcccccccc,0xff05ff05ff00ff00,0x3322332200000000,0xffffffff33223322,0x33223322,0xccddccdd00000000,0xffaaffaacc88cc88,0xcfcecfcecfcecfce,0xffffffff0f0a0f0a,0xf0f5f0f500000000,0xffaaffaaf0a0f0a0],[0xffffffaaffff0000,0x550000ffff0000,0xccddccddcccccccc,0xffffffffddccddcc,0xddccddcc,0xffff00005500,0xeeffeeffcccccccc,0xa8fca8fca8fca8fc,0xaaffaaff88cc88cc,0x55ff55ff55005500,0xaaaaffffaa00ff00,0xcfcfcfcfcececece,0xff0fff0fff0aff0a,0xccffccffcceeccee,0xffddffddffccffcc,0xdd00dd00cc00cc],[0x3131313130303030,0xf500f500f000f0,0x3311331133003300,0xff550000ff000000,0xff550000ff00,0x5454545400000000,0xaa88aa88ffccffcc,0x7755775533003300,0x5f555f550f000f00,0xfffffffffc00fc00,0x3ff03ff00000000,0xaafeaafeaafeaafe,0xaaaaaaaafefefefe,0xfcfcfcfc00fc00fc,0xff0cff0c00000000,0xffffffffff0cff0c],[0xff0cff0c,0xf300f300000000,0xff00ff000c000c,0xfff3fff3ff00ff00,0x3f3f3f3f0c0c0c0c,0xf3f3f3f3f300f300,0xcff0cff0c0c0c0c,0xffffffff55445544,0xaabbaabb00000000,0xffccffcc33003300,0xffffffff0f0c0f0c,0xf0f3f0f300000000,0xf0c0f0c0ffccffcc,0xffff0000ffcc0000,0xffff0000ffcc,0xff33ff33cc00cc00],[0xbbaabbaa00000000,0xfc00fc00f000f000,0xff55ff55ff44ff44,0xffffffffcfcccfcc,0xf0fff0ffc0ccc0cc,0xff0fff0fff0cff0c,0xff00ffcccccccc,0xff00ff00cccccccc,0xfff0fff0fcf0fcf0,0xf000f000fc00fc00,0xf000f00cfcccfcc,0xf300f300f000f0,0x3333333333303330,0xcccfcccfcccccccc,0x2322232223222322,0xafaaafaa00000000],[0xcfcccfcc,0xfcfffcffcccccccc,0xdddddddddcdcdcdc,0xff55ff55ff50ff50,0xccffccffccfcccfc,0x2323232322222222,0x3303330333003300,0xff0f0000ff00,0xcc88cc8888888888,0xffeeffeeeeeeeeee,0x5544554444444444,0xcccccccccc88cc88,0xddddddddddccddcc,0xcfcfcfcfcfcccfcc,0xaaaaffffaaaaffaa,0x2222222233223322],[0xaaeeaaeeaaaaaaaa,0xf0fcf0fcf0f0f0f0,0x3033303330303030,0xff44ff44ff44ff44,0xfffafffafffafffa,0xfffffffffafafafa,0x505050500000000,0xaa00aa00ff00ff00,0xff0cff0cff0cff0c,0xf3f3f3f300000000,0xfcf0fcf0fcf0fcf0,0xffffffffcc00cc00,0x33ff33ff00000000,0xccccccccc0c0c0c0,0xc0c0c0c0cccccccc,0xcc00cccccccccc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x1818181818181818
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,0x10]
def n0_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n0_d4_0 := Packed.states n0_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l4_0 : LevelN true n0_T 4 n0_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 3) rfl rfl (by decide +kernel)
def n0_d4 : List (List Nat) := n0_d4_0
theorem n0_l4 : LevelN true n0_T 4 n0_d4 := n0_l4_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 5 := lowSearch n0_B n0_l4 (by decide +kernel)

def n3_T : Nat := 0xe8e8e8e8e8e8e8e8
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[(n3_T,[])],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,0x20,0x40,0x80]
def n3_QM : List Nat := [1,2,4,0x10]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 1 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := Packed.states n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x188018801880188
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x80,0x100]
def n4_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 2 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n4_d5_0 := Packed.states n4_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l5_0 : LevelN true n4_T 5 n4_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x3e0]) n4_cfg (LevelN_nil true n4_T 4) rfl rfl (by decide +kernel)
def n4_d5 : List (List Nat) := n4_d5_0
theorem n4_l5 : LevelN true n4_T 5 n4_d5 := n4_l5_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 6 := lowSearch n4_B n4_l5 (by decide +kernel)

def n5_T : Nat := 0xac80ac80ac80ac8
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,0x40,0x80,0x200,0x800]
def n5_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n5_d4_0 := Packed.states n5_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4_0 : LevelN true n5_T 4 n5_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_d4 : List (List Nat) := n5_d4_0
theorem n5_l4 : LevelN true n5_T 4 n5_d4 := n5_l4_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 := lowSearch n5_B n5_l4 (by decide +kernel)

def n6_T : Nat := 0xad80ad80ad80ad8
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[(n6_T,[])],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,0x10,0x40,0x80,0x200,0x800]
def n6_QM : List Nat := [1,2,4,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 2 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n6_d5_0 := Packed.states n6_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l5_0 : LevelN true n6_T 5 n6_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x1e0]) n6_cfg (LevelN_nil true n6_T 4) rfl rfl (by decide +kernel)
def n6_d5 : List (List Nat) := n6_d5_0
theorem n6_l5 : LevelN true n6_T 5 n6_d5 := n6_l5_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 6 := lowSearch n6_B n6_l5 (by decide +kernel)

def n7_T : Nat := 0xa88ca88ca88ca88c
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[2]],[2,3,7,11,13,15],[0,1,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x80,0x800,0x2000,0x8000]
def n7_QM : List Nat := [1,2,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 1 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n7_d4_0 := Packed.states n7_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 := lowSearch n7_B n7_l4 (by decide +kernel)

def n9_T : Nat := 0xa8eca8eca8eca8ec
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[(n9_T,[])],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n9_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := Packed.states n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n11_T : Nat := 0xaae8aae8aae8aae8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n3_B n3_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[(n11_T,[])],[[],[1]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,4,0x10,0x100,0x400,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 2 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d5_0 := Packed.states n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 2 [0xde0]) n11_cfg (LevelN_nil true n11_T 4) rfl rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 := lowSearch n11_B n11_l5 (by decide +kernel)

def n13_T : Nat := 0xabc0abc0abc0abc0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[(n13_T,[])],[[],[1]],[6,7,8,9,11,13,15],[0,1,2,3,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n13_QM : List Nat := [1,2,4,8,0x10,0x20,0x400,0x1000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 2 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := Packed.states n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n15_T : Nat := 0xaefcaefcaefcaefc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 1 31 11 5 32 (mkRep 5 11) (2^(11*5)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := Packed.states n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n17_T : Nat := 0xe8aae8aae8aae8aa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n17_B n3_B n3_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[(n17_T,[])],[[],[1]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x20,0x80,0x800,0x2000,0x4000,0x8000]
def n17_QM : List Nat := [1,4,0x10,0x40,0x100,0x200,0x400,0x1000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 2 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d5_0 := Packed.states n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 2 [0xde0]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n19_T : Nat := 0xeae8eae8eae8eae8
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n19_B n3_B n3_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[(n19_T,[])],[[],[1]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n19_QM : List Nat := [1,2,4,0x10,0x100,0x400,0x1000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 2 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := Packed.states n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x3e0]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n21_T : Nat := 0xa8a8ec8ca8a8ec8c
def n21_R : List Nat := [0,1,2,3,4]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,5,13),(4,2,18)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff,6,[1,3,0,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 4) n21_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[(n21_T,[])],[[]],[2,3,7,10,11,13,14,15,19,21,23,27,29,31],[0,1,4,5,6,8,9,12,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n21_QM : List Nat := [1,2,0x10,0x20,0x40,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 4 262143 14 18 262144 (mkRep 18 14) (2^(14*18)-1) n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0,2,1,4,5,6,7,8,9,10,11]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n21_d5_0 := Packed.states n21_I wBank 9 6 [0xee1c2f868de183b,0x11117c406f0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 0 []) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxHeartbeats 0 in
theorem n21_len5 : 6 = n21_d5.length := by decide +kernel
def n21_d6_0 := Packed.states n21_I wBank 9 8 [0xfe263f160fe243f,0xc7f141f8247e2f,0x143f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6_0 : LevelN true n21_T 6 n21_d6_0 := levelStep_fast (nl := 6) (nx := n21_x5) (decHints n21_P 12 [0x817206152430]) n21_cfg n21_l5 n21_len5 rfl (by decide +kernel)
def n21_d6 : List (List Nat) := n21_d6_0
theorem n21_l6 : LevelN true n21_T 6 n21_d6 := n21_l6_0
def n21_x6 := toC16 n21_d6
set_option maxHeartbeats 0 in
theorem n21_len6 : 8 = n21_d6.length := by decide +kernel
def n21_d7_0 := Packed.states n21_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l7_0 : LevelN true n21_T 7 n21_d7_0 := levelStep_fast (nl := 8) (nx := n21_x6) (decHints n21_P 28 [0xe01e128721e06543,0x121127e01e12a921,1]) n21_cfg n21_l6 n21_len6 rfl (by decide +kernel)
def n21_d7 : List (List Nat) := n21_d7_0
theorem n21_l7 : LevelN true n21_T 7 n21_d7 := n21_l7_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 8 := lowSearch n21_B n21_l7 (by decide +kernel)

def n22_T : Nat := 0xaaabc8c0aaabc8c0
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,0,16)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,4,1,3],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x55005500550055,5,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n22_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n22_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n22_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n22_B n0_B n0_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[]],[6,7,11,14,15,16,17,19,21,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,12,13,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [0x40,0x80,0x800,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n22_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x400,0x1000,0x2000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 5 262143 14 18 262144 (mkRep 18 14) (2^(14*18)-1) n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0,2,1,5,11,6,7,8,9,10,3,12,13]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n22_d5_0 := Packed.states n22_I wBank 9 7 [0x4546eab1d86c5453,0x14e30378b8ee2c3e,0x5a1b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
def n22_x5 := toC16 n22_d5
set_option maxHeartbeats 0 in
theorem n22_len5 : 7 = n22_d5.length := by decide +kernel
def n22_d6_0 := Packed.states n22_I wBank 9 9 [0xfd0a3f150fc003f,0x6c6ead1f9547eac,0x8c8fc5a3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l6_0 : LevelN true n22_T 6 n22_d6_0 := levelStep_fast (nl := 7) (nx := n22_x5) (decHints n22_P 20 [0x2322a91827016253,0x4241]) n22_cfg n22_l5 n22_len5 rfl (by decide +kernel)
def n22_d6 : List (List Nat) := n22_d6_0
theorem n22_l6 : LevelN true n22_T 6 n22_d6 := n22_l6_0
def n22_x6 := toC16 n22_d6
set_option maxHeartbeats 0 in
theorem n22_len6 : 9 = n22_d6.length := by decide +kernel
def n22_d7_0 := Packed.states n22_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l7_0 : LevelN true n22_T 7 n22_d7_0 := levelStep_fast (nl := 9) (nx := n22_x6) (decHints n22_P 24 [0x1298761e12532de0,0x1e11b20b21124]) n22_cfg n22_l6 n22_len6 rfl (by decide +kernel)
def n22_d7 : List (List Nat) := n22_d7_0
theorem n22_l7 : LevelN true n22_T 7 n22_d7 := n22_l7_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 8 := lowSearch n22_B n22_l7 (by decide +kernel)

def n23_T : Nat := 0xaaccfbc0aaccfbc0
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xcccccccccccccccc,5,[0,2,4,3],false),(0x505050505050505,5,[4,1,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 2) n23_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n0_B n0_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[(n23_T,[])],[[]],[6,7,8,9,11,12,13,14,15,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,10,16,17,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n23_QM : List Nat := [1,2,4,8,0x10,0x20,0x400,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 5 32767 17 15 32768 (mkRep 15 17) (2^(17*15)-1) n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0,1,5,6,10,11,9,3,2,7,12,13,8,15,14,16],[18,20,21,17,19,22,23,24,25,26,27]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n23_d3_0 := Packed.states n23_I wBank 9 1 [0x2342b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
def n23_d4_0 := Packed.states n23_I wBank 9 9 [0x1685c6e2d1b45c5a,0x68966d05164de2e,0x134dc4b051b8b26d,0x9a6f259bce059]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 1) (nx := n23_x3) (decHints n23_P 2 [0x22]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxHeartbeats 0 in
theorem n23_len4 : 9 = n23_d4.length := by decide +kernel
def n23_d5_0 := Packed.states n23_I wBank 9 23 [0x1685c552f0b8545a,0x164dc3b368ec5a2e,0x68b64d1516c540a,0x176363e169c0b62a,0x2ac762d0516c1455,0x134966f1d934aa4f,0xee383d16ab8962d,0x4807f1f1f4787d1d,0x10c3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 9) (nx := n23_x4) (decHints n23_P 24 [0x541b54361b239332,0x50b0ba9544a6]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
def n23_x5 := toC16 n23_d5
set_option maxHeartbeats 0 in
theorem n23_len5 : 23 = n23_d5.length := by decide +kernel
def n23_d6_0 := Packed.states n23_I wBank 9 11 [0xfce03f150ec5c3e,0xb476551fa147e0a,0xfd5c3f110fc9a3f,0x1a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 := levelStep_fast (nl := 23) (nx := n23_x5) (decHints n23_P 58 [0x482761b117932700,0x118b4b2b403b0ba5,0x9b4b0b77975b2b36,0x1bb5bab85117b6b6,0xa1fbeb0db7bcb06b]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6 : List (List Nat) := n23_d6_0
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := n23_l6_0
def n23_x6 := toC16 n23_d6
set_option maxHeartbeats 0 in
theorem n23_len6 : 11 = n23_d6.length := by decide +kernel
def n23_d7_0 := Packed.states n23_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l7_0 : LevelN true n23_T 7 n23_d7_0 := levelStep_fast (nl := 11) (nx := n23_x6) (decHints n23_P 27 [0x1b89131e11e02ae0,0xb0ba11153e184868,0x2b3]) n23_cfg n23_l6 n23_len6 rfl (by decide +kernel)
def n23_d7 : List (List Nat) := n23_d7_0
theorem n23_l7 : LevelN true n23_T 7 n23_d7 := n23_l7_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 8 := lowSearch n23_B n23_l7 (by decide +kernel)

def n24_T : Nat := 0xaaecffecaaecffec
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0x3333333333333333,4,[0,3,2,4],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n24_B n9_B n9_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[(n24_T,[])],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,16,17,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n24_QM : List Nat := [1,2,0x10,0x10000,0x20000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 2 1023 22 10 1024 (mkRep 10 22) (2^(22*10)-1) n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[2,0,3]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n24_d3_0 := Packed.states n24_I wBank 9 1 [0xc9a45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
def n24_d4_0 := Packed.states n24_I wBank 9 2 [0x268bc063d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 1) (nx := n24_x3) (decHints n24_P 2 [0]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxHeartbeats 0 in
theorem n24_len4 : 2 = n24_d4.length := by decide +kernel
def n24_d5_0 := Packed.states n24_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 2) (nx := n24_x4) (decHints n24_P 3 [0x210]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 := lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0xaaeefac8aaeefac8
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xff00ff00ff00ff,5,[1,4,0,2],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xf000f000f000f,4,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n25_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n25_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n3_B n3_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[]],[3,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,1,2,4,5,8,10,16,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n25_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 6 8191 19 13 8192 (mkRep 13 19) (2^(19*13)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[4,2,1,6,7,0,8,9,3,11,12,10,13,17,18,19],[20,21,22,15,16,23,14,24,25,27,28,31,42,26,29,30],[32,35,36,40,41,33,34,37,38,39,43]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n25_d2_0 := Packed.states n25_I wBank 9 1 [0x1abc3460]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 1) rfl rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxHeartbeats 0 in
theorem n25_len2 : 1 = n25_d2.length := by decide +kernel
def n25_d3_0 := Packed.states n25_I wBank 9 7 [0x2900030e0203480,0xc3451308883808,0x162423511028a261,0x160030d18406af]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 1) (nx := n25_x2) (decHints n25_P 4 [0x331e0]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxHeartbeats 0 in
theorem n25_len3 : 7 = n25_d3.length := by decide +kernel
def n25_d4_0 := Packed.states n25_I wBank 9 26 [0x201478018701078,0x68d4220e020d41c,0x68e203289643808,0x28e20a28964061c,0x14496222892c441c,0xc346501ac4aa1a,0x68ca2200828ca01,0x1544408051940608,0xcb20a391540671,0x68e2032b068e2b0,0x19406860d1c45a03,0xc34723280d641a,0x1c41465112cc1465,0x2216828e222]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 7) (nx := n25_x3) (decHints n25_P 34 [0x7470636030404030,0xa9114030000b6070,0x3e0a]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 26 = n25_d4.length := by decide +kernel
def n25_d5_0 := Packed.states n25_I wBank 9 38 [0x164061c2c870105a,0x88385b288ec380a,0x15c06092a870345b,0x4065d588fc4409,0x13c440127804145d,0x28ba0304174021a,0x20344f110209e08,0xfc061a2b80c1455,0xb4065901958b272,0x17406b22e80c3455,0x881457388fc0672,0x164e20a2eacc145d,0x4886e22051545a0a,0x885a5b920ee4637,0x16c441a2b8b4345b,0x10c1a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 26) (nx := n25_x4) (decHints n25_P 117 [0x201ba4900b376432,0x8b97bb1b68bbba0b,0x3b3b012b09b09b0,0xb605b4104b31002b,0xab7b07b06b4b705,0xb2b091102c0db0cb,0x10fbeb000db0cb04,0x6b13c06bfb7b10eb,0xb01b4c3c000c4c10,0xdb00c110000c05b3,0x2c00]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxHeartbeats 0 in
theorem n25_len5 : 38 = n25_d5.length := by decide +kernel
def n25_d6_0 := Packed.states n25_I wBank 9 17 [0xfc383b178fc583f,0xc7e081f8047e09,0xfc143d050fc063d,0x2b47e551fab07e85,0x343f110fc5a3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_0 : LevelN true n25_T 6 n25_d6_0 := levelStep_fast (nl := 38) (nx := n25_x5) (decHints n25_P 146 [0xb0a900b078643525,0x813b2b289b8bbb11,0x82ab7b6b5b4b3112,0xc04b8b1a04dbcb10,0x3cfb2e1ab100eb02,0xcac1ab15c0ab0c4c,0x7c11006c05b9b06b,0xec81dc281cc28111,0xb00b229c08c06ceb,0x8c07c15c116b2b11,0x208fc111c11c1000,0xfb1cb7b3b091111c,0x1c10009c011]) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_d6 : List (List Nat) := n25_d6_0
theorem n25_l6 : LevelN true n25_T 6 n25_d6 := n25_l6_0
def n25_x6 := toC16 n25_d6
set_option maxHeartbeats 0 in
theorem n25_len6 : 17 = n25_d6.length := by decide +kernel
def n25_d7_0 := Packed.states n25_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_0 : LevelN true n25_T 7 n25_d7_0 := levelStep_fast (nl := 17) (nx := n25_x6) (decHints n25_P 40 [0xb515752256254535,0xb18bbb1ba11e2950,0x12225b3e24b3b2b9,0x7b16b]) n25_cfg n25_l6 n25_len6 rfl (by decide +kernel)
def n25_d7 : List (List Nat) := n25_d7_0
theorem n25_l7 : LevelN true n25_T 7 n25_d7 := n25_l7_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 8 := lowSearch n25_B n25_l7 (by decide +kernel)

def n27_T : Nat := 0xff30ff31fca8a8a8
def n27_R : List Nat := [0,1,2,3,4,5]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,18,26),(4,10,26),(5,0,32)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := [(0x5555555555555555,8,[3,5,4,2,1],false),(0xf0f0f0f0f0f0f0f,8,[3,1,0,4,5],false),(0xffff0000ffff0000,8,[3,2,0,1,5],false),(0xffff0000ffff,8,[3,0,2,5,1],false),(0x1111111111111111,6,[5,3,2,4],false),(0xf0000000f,5,[0,1,5],false),(0xf0f0f0f0f0f0f0f0,6,[3,0,4,5,1],false),(0xaaaa0000aaaa,5,[3,2,1,5],false),(0x505050505050505,5,[3,5,1,4],false),(0xff000000ff0000,5,[2,0,1,5],false),(0x5555000055550000,6,[3,5,2,1],false),(0xaaaa0000aaaa0000,5,[3,2,1,5],false),(0x1111000011110000,4,[2,3,5],false),(0x5050505050505050,4,[3,5,4,1],false)]
set_option maxHeartbeats 0 in
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n27_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n27_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 1) n27_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 16) n27_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 16) n27_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 17) n27_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 16) n27_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n9_B n9_L (by decide +kernel)
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(4,[]),(5,[]),(2,[(3,0,4)]),(3,[(3,0,3)]),(3,[(3,0,3),(1,2,4)]),(6,[]),(2,[(1,0,2),(1,1,3)]),(2,[(1,1,3),(3,0,4)]),(2,[(1,1,3),(1,0,2),(3,0,4)]),(7,[]),(0,[(0,0,1)]),(1,[(1,2,3)]),(0,[(1,0,1)]),(2,[(1,0,2),(3,0,4)]),(8,[]),(2,[(1,0,4)]),(0,[(2,0,1)]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(1,0,1),(0,2,5)]),(3,[(3,3,4),(1,0,5)]),(3,[(1,3,4),(3,0,5)]),(3,[(1,2,4),(2,1,5),(3,0,3)]),(3,[(1,2,4),(0,1,5),(3,0,3)]),(3,[(2,1,2),(3,0,3)]),(3,[(2,1,2),(1,4,5),(3,0,3)]),(3,[(2,1,4),(3,0,3)]),(2,[(3,1,4)]),(2,[(1,1,4)]),(0,[(1,0,1),(3,4,5)]),(2,[(1,0,2),(2,1,3)]),(3,[(2,3,4)]),(2,[(3,3,4)]),(3,[(2,3,4),(1,2,4)]),(2,[(3,3,4),(1,1,3)]),(3,[(3,3,4)]),(3,[(3,3,4),(1,2,5)]),(3,[(1,3,4)]),(2,[(1,3,4)]),(3,[(0,3,4)]),(3,[(0,3,4),(1,2,4)]),(3,[(0,3,4),(1,2,5)]),(2,[(1,0,3)]),(2,[(1,0,3),(1,1,3)]),(2,[(2,1,3)]),(2,[(1,0,4),(1,1,3)]),(3,[(1,2,4)]),(2,[(1,1,3)]),(2,[(1,2,4)]),(2,[(1,0,2)]),(0,[(0,0,1),(1,3,5)]),(1,[(3,1,4)]),(1,[(2,1,4)]),(1,[(1,1,4)]),(1,[(0,1,4)]),(0,[(0,0,1),(1,4,5)]),(1,[(0,1,4),(1,2,5)]),(1,[(3,2,4)]),(1,[(1,2,4)]),(1,[(1,2,3),(1,2,4)]),(0,[(0,0,1),(2,2,5)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(0,[(2,1,3)]),(2,[(3,1,4),(1,3,5)]),(0,[(1,1,3)]),(1,[(1,1,4),(3,0,5)]),(1,[(1,1,4),(3,2,5)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(2,[(1,0,1)]),(2,[(3,3,4),(1,2,4),(1,1,3)]),(2,[(3,3,4),(1,2,4)]),(2,[(2,1,3),(1,3,4)]),(2,[(1,2,4),(1,3,4)]),(2,[(1,0,3),(0,4,5)]),(2,[(1,0,3),(0,4,5),(1,1,3)]),(2,[(1,2,4),(2,1,3)]),(2,[(1,1,3),(3,4,5)]),(2,[(1,1,3),(0,4,5)]),(1,[(0,1,4),(1,3,5)]),(2,[(1,2,4),(1,1,3)]),(3,[(1,2,4),(2,1,3)]),(3,[(1,2,4),(0,1,3)]),(2,[(1,0,2),(3,4,5),(1,1,3)]),(1,[(2,1,2),(1,2,3)]),(2,[(1,1,3),(3,2,5)]),(13,[]),(3,[(1,2,4),(0,1,5),(0,1,3)]),(2,[(1,2,4),(3,0,5)]),(3,[(2,1,3)]),(3,[(0,1,3)]),(2,[(1,0,2),(3,4,5)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[(n27_T,[])],[[]],[3,5,7,11,13,15,19,21,23,26,27,28,29,30,31,32,36,37,40,41,42,43,44,45,46,47,52,53,56,57,58,59,60,61,62,63],[0,1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,33,34,35,38,39,48,49,50,51,54,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,0x20,0x80,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n27_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 100 101 268435455 36 28 268435456 (mkRep 28 36) (2^(36*28)-1) n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[5,6,1,0,14,10,3,2,25,11,16,58,19,4,23,61],[54,60,59,286,17,22,55,15,40,41,20,746,747,70,39,53],[37,21,65,72,44,45,64,7,50,49,120,66,56,101,106,269],[317,47,34,104,105,68,237,319,35,38,103,123,126,131,290,102],[108,113,125,127,250,258,261,273,359,109,114,117,119,122,128,62],[63,24,48,300,318,362,406,75,78,107,110,111,112,116,118,121],[81,79,175,178,85,190,208,230,26,241,253,264,268,275,285,293],[297,310,323,377,407,411,51,115,130,150,88,170,174,176,177,184],[187,188,191,192,203,209,210,214,233,236,256,260,270,271,287,288],[322,329,344,352,355,384,391,397,401,403,404,405,43,445,455,465],[124,28,129,18,133,136,138,145,154,155,158,161,168,169,172,181],[185,186,189,193,196,198,200,205,211,212,216,12,231,234,235,239],[240,251,272,274,294,295,296,298,302,307,313,315,316,325,330,333],[336,337,338,341,342,346,351,357,360,363,364,367,369,371,373,375],[385,388,410,413,421,422,454,76,492,754,46,42,13,9,132,137],[142,143,146,149,156,164,171,173,179,180,182,183,194,195,197,199],[201,202,204,206,207,215,217,218,57,232,238]]
def n27_d3_0 := Packed.states xRoots6 wBank 9 1 [0x5a21ca1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
def n27_d4_0 := Packed.states xRoots6 wBank 9 6 [0x3643952015a988e2,0x551055000c6b4385,0x65b9d01d440f8e81,0x747]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 1) (nx := n27_x3) (decHints n27_P 2 [0x2d2d]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxHeartbeats 0 in
theorem n27_len4 : 6 = n27_d4.length := by decide +kernel
def n27_d5_0 := Packed.states xRoots6 wBank 9 30 [0x6438802000107908,0x64a600ae0aa04800,0x7018020b00210015,0xa61a8d8a6032e88,0x388ae015a9d40131,0x5b18ce900800c4,0x746a003a8c6872ac,0x30003d2000494b10,0x4e6548fce65c00d7,0x20164b10f960b832,0x780d001d04106962,0x60e80e8007c742,0x6750143a883a83a0,0x1d81d44954050ead,0xe8f97c750747cbd,0xa1d931d41d3a154,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 := levelStep_fast (nl := 6) (nx := n27_x4) (decHints n27_P 18 [0xfe50df2df50df2d,0xdf9d3d9d8d40ffd4,0x3d3dd10df3d8de10,0x20df]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxHeartbeats 0 in
theorem n27_len5 : 30 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n27_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 30) (nx := n27_x5) hs n27_cfg n27_l5 n27_len5 rfl
def n27_d6_0 := Packed.states xRoots6 wBank 9 48 [0x6a7c49c7b0b108b9,0x172bf0017206001,0x2762b800c12e400c,0x2500101824009400,0x1d8ea008240002,0x9100400c23a802,0x2400044880209080,0x63a86e01001d4010,0x2090601122008003,0x78ea1b804187500,0x670041226398020c,0x1c016195c0700878,0x8249273004041e3,0x4093214c016215c0,0x403c730dc021039,0x92b80a010f19c01,0x10e6008103c670d4,0x82456044186e010,0x47300412040f20c0,0x1b2099415c010207,0x83c6c8ac0002,0x14b95c0f60029172,0x1948f6c606172006,0x2e477950fa520617,0x7b294b0b9294acb9,0x968]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 := n27_g6 (decHints n27_P 31 [0x1fd2e1bf040f12d,0x50df2da50df950df,0xfab12d010b50dfb,0x8dfd2d8d13318d14]) (by decide +kernel)
def n27_d6_1 := Packed.states xRoots6 wBank 9 48 [0x3900320b90031cb9,0x395c006517200649,0x300406004a0027,0x949401802000125,0x400773a80c0100,0x1b1d4010032cea,0x2cce008306c75004,0x701802273380c010,0xec00b34ae00b30a,0x1802383a80c010b,0x5008d8e603190ae,0x46c193980c352b8,0x6009e0ae034b8ae0,0x402003c9d4570095,0xc0e9008009c74,0x5074804005a3a802,0x398c6f670de01000,0x7533c6f008c4a,0x4a0ae01001d4013c,0x3a01250010180074,0x2030010d2100800,0x1d201018001e908,0x8002a74804160,0x40074804005b0125,0x40011012120106,0x3a802000104d09,0x100344ea00b40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_1 : LevelN true n27_T 6 n27_d6_1 := n27_g6 (decHints n27_P 18 [0xfe1f3d9d1ed1f09d,0xe50dfe0f650f8de1,0xf350df9da50dff1f,0x350d]) (by decide +kernel)
def n27_d6_2 := Packed.states xRoots6 wBank 9 48 [0x100170ea67000ab,0x43e003aa5e002ac,0x1000ecea0018cab0,0x6271804cc0038c0,0x691d4cf001560100,0x690088c007500400,0x2c02412ac0216001,0x74800c855804b25,0x1d43500156010006,0x8009e74804005d,0x6a0c2ac0200259d4,0x91cab0092c18750,0x5a6574c06f5d0de0,0x37cc46f00b50ae00,0x5ac57005aa574c8,0x7009042c74ccc6f0,0x15c350814e012994,0x352b86a0429c6e35,0x40e9009740873074,0x380050083a400081,0x6000403d21040c4a,0x54e905800107480,0x483400083a40008,0x413424001104009,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_2 : LevelN true n27_T 6 n27_d6_2 := n27_g6 (decHints n27_P 19 [0xf40f650df12f02f1,0x3be1f163633d1160,0x860f1]) (by decide +kernel)
def n27_d6_3 := Packed.states xRoots6 wBank 9 48 [0x3b041d41f00020ea,0x60e9000206271800,0x2e88e082ac00080,0xb90302c006c87c0,0x172006c172d700,0x173643a482b9b2,0x18001e7898877058,0x20045172da001720,0x2e48813275b6002e,0x39001241478b7000,0x50fa006f172006e9,0x4133640011011b27,0x1e21b06800f10000,0x5c801be5c8340029,0x8b900384b900380,0x72172e300172007,0x4bc672b83e3c2e80,0x8d9018011678,0x7d000048d36518,0x31e2003116657008,0x788002a5c80c002,0x1600011b2030680,0x78800305c8fc005d,0x1600219e203004d0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_3 : LevelN true n27_T 6 n27_d6_3 := n27_g6 (decHints n27_P 4 [0xf1f250f9d]) (by decide +kernel)
def n27_d6_4 := Packed.states xRoots6 wBank 9 48 [0x7a420021854f1,0x6e50003d214700c,0x183cf101b981e788,0x67880c1e133c4480,0xf0a9e20b0003,0xecf80187c007c,0x5c80c00313c406,0x1b20347800f19a8,0x5800086c814160,0x406732e47e03001f,0x5800f8058002a6c,0x165c82c007b3e07e,0x5800e9059ccb9208,0x5c82c007c3a4ca0,0x1720d00054f10580,0x6c91000113641a00,0xa44001b2440004c,0x28f822000086c8,0x5ca40000a3c43e0,0x1e2001d828f89b00,0x6c8026e5c800620a,0x1a00191e2002f808,0x4802725cce0005c8,0xb92c03cb919960b,0x219e2581a172112c,0x39200001e7890000,0x9d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_4 : LevelN true n27_T 6 n27_d6_4 := n27_g6 (decHints n27_P 12 [0x1f22f22f1c3ff0f,0x832f82001f]) (by decide +kernel)
def n27_d6_5 := Packed.states xRoots6 wBank 9 48 [0x21e24008000f1,0x38b87c002765c900,0x71f0009e172000,0xb900038767c07c0,0x3c4cc00071e2003d,0x2300038f80003862,0x641c592e4820e2e4,0x47c001d05c801ce5,0x44811011b2001d80,0x10c4f1330000478,0x47c045220236400,0x69e2410117200748,0x1198340078834007,0x420003c41a00341e,0x1d20d00010f106,0x3906801d674835d4,0x652400011b33d001,0x2e008f800009266,0x46cbb000023640,0x3643e00011f0ed00,0x8809180880826,0x120008808ce8c07c,0x1179093f00022024,0x1001e8266c800220,0x400023e0007a011b,0x1f000ba01164b911,0x13f2e97600079d5,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_5 : LevelN true n27_T 6 n27_d6_5 := n27_g6 (decHints n27_P 15 [0x2fcfc11f1b32f11f,0xc3f118842ffcf0f]) (by decide +kernel)
def n27_d6_6 := Packed.states xRoots6 wBank 9 48 [0x2e1d4160003cf1,0x78ea3f07c0075500,0x407c01413e03e002,0x61f001d41f00508f,0x19cea0f802887550,0x3ba31d5451ec005e,0x28f1000ee8e75000,0x1bb846003a800314,0x245000f8e90014cb,0x608c7491400183a,0x6f2e40a1d001d400,0x747e0c2ea903d801,0x2152e416252e6923,0x2e87e162f2942f89,0x765d0fd285d11c7e,0x3858b93e1ecae239,0x2473e15665239564,0x2e8ca942ac174b2e,0x505e130305cd3098,0x40f4ba0b0f4bc1e8,0x6161e172231e1743,0x5cd3c77a70fd4d1e,0x11894ba06894]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_6 : LevelN true n27_T 6 n27_d6_6 := n27_g6 (decHints n27_P 8 [0xf56f00f21f00f21f,0x60f2bf70]) (by decide +kernel)
def n27_d6_7 := Packed.states xRoots6 wBank 9 29 [0x3912860b90b094b9,0x166160696a25279,0x43806967501dc1af,0x2e850302e5780d2b,0x1e7885aa45c88ea2,0x314e410a972410b0,0x2892aca75329ca64,0x2b83a3e2baa83e91,0x68182e6aa378803a,0x7074fe57114e8559,0x4050e810e60e860a,0x757c750143abd3b,0x78854b9ab0fa05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_7 : LevelN true n27_T 6 n27_d6_7 := n27_g6 (decHints n27_P 24 [0x110f10ffc42f0efc,0xf76f66f31f80f21f,0xf70f600fb10df176,0x31f70fd3f120df80,0xf10df]) (by decide +kernel)
def n27_d6 : List (List Nat) := (((n27_d6_0 ++ n27_d6_1) ++ (n27_d6_2 ++ n27_d6_3)) ++ ((n27_d6_4 ++ n27_d6_5) ++ (n27_d6_6 ++ n27_d6_7)))
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := (LevelN_append (LevelN_append (LevelN_append n27_l6_0 n27_l6_1) (LevelN_append n27_l6_2 n27_l6_3)) (LevelN_append (LevelN_append n27_l6_4 n27_l6_5) (LevelN_append n27_l6_6 n27_l6_7)))
def n27_x6 := toC16 n27_d6
set_option maxHeartbeats 0 in
theorem n27_len6 : 365 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n27_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 365) (nx := n27_x6) hs n27_cfg n27_l6 n27_len6 rfl
def n27_d7_0 := Packed.states xRoots6 wBank 9 48 [0x7e8d1fd183fa2c7f,0x43fd647fac0ff571,0x58585e8b0505ed6,0x663fbc87f1c0b0bb,0x22ec855b2ede83fb,0x1e85d909e65d909e,0x2908bb08108bb21,0x7e4202176420c976,0x63fd787fae8ff5c1,0x254324fa54204fd7,0x209627ec23fd807f,0x31fec43fa58324f8,0xfe281797b641fec,0x3817976161797b65,0x55a07fb38ff661fc,0x4063a97c0600070f,0x2e40c982f80c972f,0x7901800387c800ea,0x1c011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_0 : LevelN true n27_T 7 n27_d7_0 := n27_g7 (decHints n27_P 94 [0x4670337667467467,0xd4804480ad026703,0x4844840f502d040a,0x760080476672513,0x1512d25135222804,0xb8d222cbbbbfd2fd,0x1b1b0fd00509d1b1]) (by decide +kernel)
def n27_d7_1 := Packed.states xRoots6 wBank 9 48 [0x3b00260bb0025cbb,0x7da47f5f8fe007a9,0xff6b1fed43fb007,0x5e3fdb87fb68ff6c,0x7b90ff711fee03fd,0x1fee83fb047fb98f,0x209001dd761feea,0x4830ea0082400750,0x7700406093b8020,0xe01049dc010498,0x4a00ee008240477,0x287704802093b802,0x380209081cc01048,0x104810ee02804127,0x4567700412043980,0xf1dc370095c0104,0x7d0043c5700412,0x780c09061f406048,0x7b019005f018c05,0xc09021ec060484,0x3a3e8ec3f818565f,0x304800f904800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_1 : LevelN true n27_T 7 n27_d7_1 := n27_g7 (decHints n27_P 183 [0x228d03d191b2191b,0xd521b236715229d3,0x50f104e1f176253,0x99009902ff1fe0f0,0x99c3ff0f1960f12f,0x22f15c1005c11101,0xc11f150f32f01f11,0x400f121fe0f42f4f,0x116c1ab3e112f56f,0xf10f112b170fab1,0xf134476f3431f2b8,0x86f86f332b20f3d3,0xbf11e86f22f60f11,0xbf31680df96f20f3,0x401ff0f780df16c3,0x4664642b20f10f3e,0xf3336c496f1346c,0xc3f44260df160df8,0xdf21ffc360df32f,0xd3f31f80f360df36,0xf2bbbcb2b11680df,0x50f10e1]) (by decide +kernel)
def n27_d7_2 := Packed.states xRoots6 wBank 9 48 [0x3b1760900008f9,0x2420003cc00c22ec,0x3001760900010f30,0x4001e2ec6e002ec5,0x48300879801025d,0x7637061762b06176,0x2f418812ec181e2,0xff781feee3f80cc,0x3701180bdbd0ff79,0x713e071593e09131,0x9f618ff7b1fc0e1,0x3e0fe020f13e2b01,0x24925bdf87fbe8ff,0x6102dd883fdfc7f0,0x14564f8403c5b8d,0x1f158109f028789f,0x5c124b021ec040f1,0x7048ac086b8dc085,0x81e2dc12040f1a,0x2b2bd8c3f88c565f,0xaf0257e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_2 : LevelN true n27_T 7 n27_d7_2 := n27_g7 (decHints n27_P 96 [0x2f19f1f4bfa6fe0f,0xa6f160f1bf012f00,0x15b80dfb6f0f0f19,0xf04bfc3f00c80df9,0x5bf215c0d80df122,0x1332f05c16bf001f,0xffc011f343352467,0xf0254bf21fa6f042,0x10f56f00f334090d,0xd3f331f380f31c6f,0xdfc6f96f3bf120f3,0x63babd80df1ab680,0x17]) (by decide +kernel)
def n27_d7_3 := Packed.states xRoots6 wBank 9 48 [0x7ef61eca43e9487f,0x500264b9c10fec51,0x60c7f638fe074c97,0x4002ed903fe107f,0x52bd04042dd923fa,0x400f72ef0c3fa0b0,0xb8047c8030e5d,0x6f881fc002e021e6,0x10216eca1fc5c262,0x4007501802003bb1,0x3b80c01061d40600,0x6008c8ee0300406,0x4047701c0c013b8,0x33b80c01251dc060,0x406008a4ee030043,0x428770480c013b,0x103b80c014d1dc06,0x5c0503004ee03004,0x3004087701802193,0x2363b80c017c1dc0,0xe8ee008d8ae0300,0x3b4023a2b80200,0x100008ed0080c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_3 : LevelN true n27_T 7 n27_d7_3 := n27_g7 (decHints n27_P 156 [0x390df7bf6bfb6f52,0xc80df445490df44,0xf1341e3f8bf00220,0xdf0e3f76367258b,0xf01613790df91079,0x76e3f890df1920e3,0xd04990df0d1890df,0xf3f9bf0e6f00d6f0,0xdff0ff6fd90dff3f,0xd00d0012ef3ff90,0xa0df01f0d0d450df,0xf0011450df450df0,0x3a0df42a0df07fd6,0xbf1e62fe6f01e52f,0xdf05a0df1babf49,0xf10f2b7a0df40d6a,0xfcb04f3434427f17,0xf33111e42bbbf420,0x1e060df0a0dff90d,0x7f00c50df304f17f,0x1ea44004cbf6643]) (by decide +kernel)
def n27_d7_4 := Packed.states xRoots6 wBank 9 48 [0x149d6010d800eb,0x50eb090040075804,0x72bc02332bc02000,0x25780422578041,0x8d0af0084caf12,0x6003a402001d1d4,0x19d60100008e9008,0x3008cc0075804004,0x400683ac0200079d,0x1d60100044eb00,0x6b00800267589002,0x420003ac02001a1,0xc9d60500800eb0,0xeb0080008758040,0x418043ac0a0106,0x12b15e070080ced,0x3c40012bc020b2bc,0x2570042a578044e5,0x17caf34804af00be,0x502bc0e01011da01,0x6c04770044c57804,0x13515e012d95c012,0x21b3ac020d2bc0,0xa6caf41804af09,0x12715e013c95c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_4 : LevelN true n27_T 7 n27_d7_4 := n27_g7 (decHints n27_P 254 [0x24f00072f014f01,0xbf704343082f034f,0xbf47f143ebf7034d,0xf00340e92f0a437f,0xf0f6f44f4c102f0c,0x50df67f0057fc50d,0xd6f10050f57f01ed,0xf00dcdcaa64f54f0,0xfaa074fdcdca2f77,0xe0f67f000a2f84,0x1cf87febeb0e6fdb,0xa02cfd1febd1feb,0xf9a002f0197f054f,0x4cf972f0a7f64f3c,0xf650df987fa00b7f,0x6cf0650df650df5c,0x6f09c7f7cf94f24f,0xf92f1cf92f92f0af,0x12f09cf82f08cf92,0xfd7f9b4fa4f0b2f,0xdf0e430dfe7f00f,0xf7f0acf0c4f95d,0xe08f60f08f08fa2f,0x2f0ccf5cbcf001f1,0x250df177f07f3412,0xd0df7250dfabd0df,0x2f342a0df7dd0dfc,0x44100ed0df46633a,0xd0df474f311f3343,0xf84f31e40003366f,0x333471e0df170e0d,0x2f41114f2e0df466,7]) (by decide +kernel)
def n27_d7_5 := Packed.states xRoots6 wBank 9 48 [0x2f00a74af4e004af,0x3c24010a1d601181,0x6009682877004925,0x15e011415e012d15,0x162bc02232b80254,0x470558042c56804,0x60280420739906f0,0x402182bc6e05009d,0x280408738050857,0x74ae1a8de051a95e,0x40c9ce012795e012,0x4ae0092c08770040,0x4f15e011c95e0125,0x107580010023b402,0x3c00080a1d612000,0x6578901057844105,0x20e9040d0af0404,0x7580010023a40600,0x8079d63300020,0x20eb0004410758,0x7580010133ac480,0x40a00041d600040d,0x1820ed000200875,0x40082bc16082bc0e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_5 : LevelN true n27_T 7 n27_d7_5 := n27_g7 (decHints n27_P 220 [0xdf4300f324f03434,0x2f440d34f33663e0,0x4119cf74e0df3408,0x4f1b2f3361164133,0xdf41f5a0df1e1aa,0xcf6a0df1e1ab115e,0xfab16161ab11a4fd,0xf7a0df1170f1340d,0x8fc2f10f1d7f340d,0x331f14ecf17f20f1,0xf1d4f20f334e7f34,0x6d2f76f7d4fd2fec,0xdfd2f27f6d2f628f,0x6633d4f18fbcf5d0,0xacf38f1411c4f6c4,0x3662b420f338fc2f,0xe4f0111e4ccff7f3,0x1433b603463b0bd0,0xf001148f10101fcf,0xe2f2f0df11e2f58,0xdf3f0dfdbdb0db0,0xf0df1848f101814f,0xf0df0813f0df1005,0xf0df017f0df1e4f6,0x1e2f08f0df081bd4,0x619f0df158f3463b,0x3b]) (by decide +kernel)
def n27_d7_6 := Packed.states xRoots6 wBank 9 48 [0x6d04054af0409caf,0x3c10502bc0e08011,0x579a810578204c5,0x50eb040c0af0682,0xa2bc50082bc2408,0x2008738203057817,0x63597c390415e050,0xc482f80c9f2f80,0xb830fa030002e7d,0x74771fc004a2f40c,0x300c007c818d8003,0x4a3e40c00011f20,0x1dcbb00128b90300,0x1b176006597600,0x7c0c0b27c18362ec,0x6d81fdae3f8184e4,0x2517a4a1917acc1f,0x2c7f668fed91fc0e,0x5d8182c5ee307fc,0x64b7028d8b7030e,0x3d019acbdc68fe36,0x6b011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_6 : LevelN true n27_T 7 n27_d7_6 := n27_g7 (decHints n27_P 87 [0xe4f02f0df3b63e2f,0xe2bb138f0df60bd3,0xf90ffd670990df41,0x1f0f2fcf0df68fd6,0xfef0df229bf0e6fd,0x920d90df90f1e0f2,0xff90dff2f0f6f021,0xa0df368f07f30a0d,0xdff2f367cf0df42,0xbf76524ef0df343a,0x6a0df5a0df76425a,0x3104fc6f417f3]) (by decide +kernel)
def n27_d7_7 := Packed.states xRoots6 wBank 9 48 [0x7f901ff1e3fe387f,0x61764800177911,0x16e480816f921fc9,0x142bc91932bc9004,0x6c01952edf43f923,0x10005c747d001f45,0x2e023e406000b9f,0x4f82c2e4fe587f00,0x77303fe5c7f0b89c,0x3f8e02e5d8582e5,0x796efb1fcae3f9e,0x2c7c8cc06003e406,0x642403001f203001,0x30003cf501800287,0x406132f448032f40,0x5e8002a5e82c005e,0x721200028f922000,0x6890145e800280a3,0xf920000bd0504cb,0x1c293e4360007,0xe0a1f21200038f9,0x901c5e800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_7 : LevelN true n27_T 7 n27_d7_7 := n27_g7 (decHints n27_P 65 [0xdf13145c19152376,0xff4f51990f067ff0,0x4cbf37ff4f3d1fd1,0xa0f1a0f376101df1,0x201b0f005f301df2,0x3f701df0601df11e,0x2601df0110901df0,0xb01df020b0a01df1]) (by decide +kernel)
def n27_d7_8 := Packed.states xRoots6 wBank 9 48 [0x1f038449f0704cbd,0x193e110113e07099,0x7c800d4023e4041,0x17a240117a00010d,0x7c86c00023e41a00,0x2400011f200010a4,0x808dd00008287c8,0x65e8000413374001,0x1e4bb0d84cbb0104,0x27172002717600,0x6c009d2ed38002ec,0x5c800605d801405,0x44bb0903cbb000c,0x2d176002497612,0x6c00282e400282ec,0x43f850265d950005,0x2bc980f2ed263fa4,0x7efd1fdf83fa381e,0x70003cbb7f8fefe1,0x17c1f0017c040796,0x113397c1f1f83e11,0x112ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_8 : LevelN true n27_T 7 n27_d7_8 := n27_g7 (decHints n27_P 123 [0x20b13f24d13f3302,0xf78f115f2225f15f,0xb01df2024b25fc0,0x88f0022172f214f2,0x222c0f023f051c0f,0xe4f24f0005f411df,0x234f03f05f00b155,0x2511dfb0f22bd82f,0x6753426b91b0f552,0x2067025670346818,0x11df51f15a0f1920,0x44451f90f461f36,0x13f20090f711df3b,0x19]) (by decide +kernel)
def n27_d7_9 := Packed.states xRoots6 wBank 9 48 [0x2257a407f1e044bb,0x78ec7e08978af3f0,0x44a132ec623b8c47,0xf1fc00132ee003f,0x10ff011fc00182f5,0x23e4066c001f30,0xbb0022cbb3600,0x780017600469768c,0x6400fb2ecae002ec,0x1d008f901800747,0x47c81c06003e40,0x3cc0600219e60300,0x3b05800bb018001e,0x2976001397620001,0x47ca8406003e4001,0x40600219e2030028,0x3cf1018001e7c,0x227c80c00e63e406,0x644803001f203000,0x3000d0f901800267,0x87c81406003e40,0x2e4060b001f20300,0x791000c007c82c00,0x600139]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_9 : LevelN true n27_T 7 n27_d7_9 := n27_g7 (decHints n27_P 184 [0x83b61f71f80611df,0xdf54471f711df476,0xb940df5fcf47fa40,0xdf102022764d0207,0xf911df3d1b1b1811,0xf811df191b0a11d,0xdf03d19911df1b09,0x544fb11df0cfa11,0x67f57f91c11df10b,0x45f18b35f8b133f,0x7b145f100121df20,0xf1154f0019130f19,0x43f421df321df1a0,0xfa8f98f003e1dc20,0xfc8f53f1b8f48f64,0xdf21b8f0181fb21d,0x3fd8f01dc24b0d21,0xf1dc105f1f21df15,0xb0f1131dfc8f031d,0xf8b0dc18b0231df1,0xdc531df10431dfe8,0xdf831df731df63f1,0xff4f68f58f77f350,0x7bf8f4bb21df421d,0xfe8f231df00a31df,0x18b33f8b63f19f09,0x5ddc]) (by decide +kernel)
def n27_d7_10 := Packed.states xRoots6 wBank 9 48 [0xa9720300054f9,0x6488002e406002e4,0x7828f919800147,0x147c800220a3e40,0x3e4000a099f22400,0x500028f9000d014,0x24005d800080a3e4,0x10c8f90017cbb3,0xb05c800640f3cc0,0x8b920000b900,0xe3e40043071f2,0x41f2000703cf9198,0x1000441c7c8001c6,0x1c133e44800071f,0x71f200070d0f900,0x79028001c7c84000,0x1c043e4000e0c9,0x89b60700008f90,0xbb03800266d81c0,0x11b60d001760013,0x7900008266d80022,0x4a33e4005b011,0x1011f22400008f90,0xf900008fa7c8012,0x3e41a002e41a0001,0x52008f9000082a,0x86023e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_10 : LevelN true n27_T 7 n27_d7_10 := n27_g7 (decHints n27_P 229 [0x63fcd91f2263f35f,0x81f43fe2fa2f5d,0x12e08b5d0022a0f1,0xf8bcd141df041df1,0x18a0f12210073f55,0x29f0441df041df10,0xf1741df0641df181,0x65f141df0181841d,0xf073f8b081cd055f,0x39f8b30f39f8b030,0xfc41df00a0fb41df,0x41dfe41df2e02249,0xf79f00069f59f88f,0x9f0049f451df351d,0xe08bcd228b5d99f8,0xf79f0451df4d13f1,0x6d849f0751dfe41d,0xdf075f351dff41df,0x3f59f20a9f6d8951,0xfc51dfb51df06d81,0x24d286de51dfd51d,0x85f89f05d0b9f69f,0x86d261df6d8161df,0x4d213f299f8b095f,0xf0b41df35f33f8b0,0x1df02074f0029130,0xbdbd0f661dfc9f46,0xdf8bd9f4d00b24de,0x39fdbeb0ba1f0961,0x84febdb91fe9fe9f,0xb11d61dff9f2f0df,0x71df0afe61df91f8,0xdfcd91f45f001af0,0x43f0b271]) (by decide +kernel)
def n27_d7_11 := Packed.states xRoots6 wBank 9 48 [0x2079f23300008f9,0x8f900008d07c800,0x4800220236400110,0x2099b2000104cf,0x8f908000047c80,0x7c80004193e40a00,0x76d0001760001010,0x43cc019a2ef32002,0x4bb00344bb0010c0,0x4997692001763309,0xf3ac019b2ec00,0x6176e50003ceb470,0xfe2edfa002ec00f,0x901e5dbfc005d80,0x100003cf30784cbb,0xb85d800080f3cc,0x376000bb00170ba0,0x1f41f00176ed0017,0x7d07c005d07c0011,0x761109976000899c,0x59f800113ad20002,0x624089760008978e,0x2cc003b2e8003b2e,0x6259800625d99800,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_11 : LevelN true n27_T 7 n27_d7_11 := n27_g7 (decHints n27_P 222 [0x12471df2af11f9f1,0xafc0f23f81f1dbeb,0xdf4af671dfdbeb03,0xbeb0871df4b02d61,0xfd9fc9f0083fc9fd,0xf0df87fb71dfa71d,0xd71dfc71df4d83f3,0x1dfe71df83fc51df,0x4f0df1cf13f83ff7,0xfa1f0a5fe61df8b0,0x1dfebdb95fdbeb5a,0x110b02cf0af08b26,0x281df197f43f0b09,0x471df011912af100,0xdf91198f118191b0,0xb0192006afa8f381,0x11153f106b190250,0x1f2bf55581df1c8f,0xf2e1681df191a7f8,0xf023f0671df3af75,0x1b05f0dfb7f4afc0,0x5f0a71df51fa9f19,0x81df51f51f881dfb,0x441dfd21dfa81df9,0x1dfb81df871dfa9f,0x5f8b71df1b090fc8,0x8b5f1029f83f24bc,0x1df91c71df750df8,0xc9fd71df16dc5f88,0xf6f0df6cf91e81df,0xf5a40df091dff81d,0x61dfb51df741dfd8,0x61dfd51df2e194f4,0x41dff21df05f0116,0xf0df7cfd5f841df8,0xd0fe51df5940df7]) (by decide +kernel)
def n27_d7_12 := Packed.states xRoots6 wBank 9 48 [0x4884cf900670bb,0x6c68132ee00002ec,0x5da3c005d801a45,0xbb11800ba1180,0x3b208f6160017216,0x10bb2c8f6002c9,0x612ec0a10001e60,0x60bb028007c7c80,0x182e40a000c1f200,0x879802025d800,0x63ac0a45001d6050,0x4bb00174bb028008,0x4e97600279720027,0x8193cc0a002ec01,0x2294f90012cbb000,0x153e400392ec000,0x6787f00408bb0001,0x7ba11ff403fe7c7f,0x21fd4c022f54c032,0x17a0b1517ba31ff4,0x2a2f748022f45415,0x34a3f834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_12 : LevelN true n27_T 7 n27_d7_12 := n27_g7 (decHints n27_P 134 [0xcf0be81df014d4b0,0x19cf910b0f131df8,0x1291dfa5fb9f2e19,0x212581df11b2f211,0x85f2e1a4f8b5d001,0x1b4f212112051a1f,0xe5f8b05af161df11,0x1f06f08f5f30f911,0xf0dfe7f008bcd22b,0x6ff5f93f2bf2208,0x1acfc4fb1f8192bf,0x5f9130f01922e022,0xf99f8b891df0f7fe,0x13402e8f0af08b73,0x8b15d76217626725,0xcd]) (by decide +kernel)
def n27_d7_13 := Packed.states xRoots6 wBank 9 48 [0x187ce987f0c0a8bd,0x61760b0617607018,0x152ec18272ec400,0x98bb03808187c83,0x61061760d061760c,0x1418043cc300c2ec,0x3061760506118eb0,0xffa71fc720c2ec9,0x70593e031316fa8,0x28fe201fc0e2727c,0x603539ea032817a1,0x2cdd0380c4c7a81,0x273740e0b2f40e03,0x58bd03854bd0380c,0x312972031297a070,0x40e032f407a92f40,0x5b854425e82c425e,0x1c9f058089f01834,0x43feac7fd50fe021,0x1fc06282f5143fb6,0x30c17bac1fdb6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_13 : LevelN true n27_T 7 n27_d7_13 := n27_g7 (decHints n27_P 59 [0x7af2991df5d1230f,0x5c1cd28b5c115c10,0x3763ccf11230f5c1,0xf1e01a3f8b76333f,0x3f1c91df18afc91d,0x1df245f3335f8afa,0x376b0f105f5130]) (by decide +kernel)
def n27_d7_14 := Packed.states xRoots6 wBank 9 48 [0x3d0289c9f0282c9f,0x393e0b0213e031c9,0x6032ec7e032f8082,0x27c400b27c4e3f91,0x7e3f0fc165f02c2a,0x5858165e82cf65f0,0x5285d91c7b2382cb,0x59f0af3282caf05,0x60bd0c0fe201393e,0x710098b7130fe200,0xfe20d715e20d695,0x390a97a151393e0b,0x68fe0d0a96e391fc,0x2065dc107f818fe0,0x2930bb26410bb26,0x3e055413e4c02176,0x427c0e442f550042,0x75e5e910084f8148,0x5bb707f28028bd03,0x3747f24828]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_14 : LevelN true n27_T 7 n27_d7_14 := n27_g7 (decHints n27_P 120 [0x431dfe8f333231df,0xf731df63f3e91df1,0xf31a1df0a1dff91d,0xdf4447af121df461,0xf3b1b2a1df41f831,0xa1df41ff91df3a1d,0x1df0a1df1abf8f14,0xaf9af2f8f4a1df2a,0x1df119f0dfbd0dfa,0x8a1df11b1a1df57a,0xdf9afab09f3b61f1,0xf119f3a1df4768a1,0x766f66f3330f31aa,0x3e91df672515d346,0xf026703476cd91f3,0x1aa1df0011809a1d,0x701df73f355f038,0x901df203f152]) (by decide +kernel)
def n27_d7_15 := Packed.states xRoots6 wBank 9 48 [0x3d0c028bd14028bd,0x7b4c7fd80fe39051,0x49f348089f039a49,0x1316e5f0113e072f,0x363d2f81a322dc64,0x70487a5f0f4525f0,0x4be080f4be1e850b,0x217c3d0c97c051e,0x763cd8977051fc7a,0x42ec203c2ec79052,0x85d8f0325d8147,0x20040b703900bd1e,0x7a070117a400216e,0x62817aa91f40ea92,0x17c280717ade1fc1,0xe2ec2c0e2f4460e,0x717ae81fdce3f8e0,0x2070697bb21fc720,0x1fc0e4e2f404502f,0x71817bb41ff66]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_15 : LevelN true n27_T 7 n27_d7_15 := n27_g7 (decHints n27_P 83 [0xf3671aa1df740df5,0xdfb41df39f33ed0d,0xa1df040ca1df0ba1,0xf804b670844851fd,0xf50fa1df0ea1df71,0x89f871f71f80b1d,0x1df2a01df00399f3,0xf41ea1df740df5ba,0xfca1dfb9f1ab1b1d,0xdf85f1ab1fa1df41,0x7685f1ab15dcfda1,0x3176a3f95f261df]) (by decide +kernel)
def n27_d7_16 := Packed.states xRoots6 wBank 9 48 [0x3703998b7038ecbe,0x388cbeda8fe07189,0xbddb0fe071c1760,0x2797a051316e070c,0x77b71fc4c192dc0e,0x62dc40a72dc0fb82,0x60e3f894045e89a0,0x5d897725d894045c,0x14bb08094bb12c1c,0x502176250c976051,0x554192dc0aaa2dc4,0x3f834425eaa4045e,0x40425e938425eee8,0x30b084bd11884be1,0x17a181097a381097,0x3ddd8fed41fc9e21,0x117ae90117c28011,0x27d2dde0022ec2c0,0x34525b86c1a5b83,0x2f06810b706840b7,0xd751]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_16 : LevelN true n27_T 7 n27_d7_16 := n27_g7 (decHints n27_P 81 [0xb1df251366f33076,0xf3b1df6702b1df12,0xb1df16f807b1e08a,0x16f87b505b1df04,0x7b1df816f6b1df,0x523b1dfb10df38af,0xb1df14b1df5b01df,0xdf7b1df6b1df1515,0xf38b1df961df3fd0,0x8b1dfa1f19b1dfa1,0x15fe9fab1df9b1df,0xdf8b1dfe61df25f2,0xdfcb1df10af31bb1,0x7071]) (by decide +kernel)
def n27_d7_17 := Packed.states xRoots6 wBank 9 48 [0x371c808bd06bacaf,0x73807f6f8fea40a9,0xbb1c008bb11808b,0x3fef47fde0fe1b18,0x7176d51ff7e3fef8,0x7fe00fee11fc664,0x431ff843ff047f71,0x7c60342ec60142ef,0x4542ec24282edc63,0x1ff883f814925b84,0x7e2414176d61ff8a,0x72a010b7e30fee41,0x720be840fe54e395,0x6e1195c238417c23,0x7792162f482162ed,0x25e9042c5c85b945,0x184b702810b70b05,0x67298ee052996e10,0xa10231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_17 : LevelN true n27_T 7 n27_d7_17 := n27_g7 (decHints n27_P 110 [0xf278fab1df31af6,0x521a1f1bb1dfa5fc,0x212e0df367167125,0x6423f2672588f134,0x411df26f226f2767,0xf3e0df513226f762,0xf671613511df2226,0x291df1ab1ab1eb1d,0xdf213b4114111411,0xc1df1e15e0df1fb1,0x8b1df1c1dff8f110,0xf12c1df11131c1df,0x1df11e5f1c2f3c1d,0x2c]) (by decide +kernel)
def n27_d7_18 := Packed.states xRoots6 wBank 9 33 [0x3b02948bd02f2cbd,0x60fe610216e057b1,0x6201f17a0544977c,0x2bc40452bc8a3e2b,0x7e5e814e85d8808c,0x2860af229fcaf0c1,0x6832315e182315e4,0x21cfcd1fd08462b,0x2f028108c738148a,0x715e050e95c050e9,0x65d0216fcf1fc0bc,0x217cef1fca6042d,0x72a52f7a2042efa0,0x7bc4085dc242a5e8,0x7487]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_18 : LevelN true n27_T 7 n27_d7_18 := n27_g7 (decHints n27_P 83 [0x1df76161f461f484,0x4c1dfbaf5c1df84c,0x8c1df866f36ff5f1,0xc1df8ac1df9c1df0,0x10df1ac1df9c1df5,0xcc1dfbc1df8c1dfb,0x1dc1df6251b1f06f,0xfb800df4d2f4d2f7,0x36fbafec1df193f7,0xfc1df1cc1dfbc1df,0xdfdc1df1dc1df4e1,0x43b114d2f428f800,0xd1df891df138f61,0x5246f046f0d1df]) (by decide +kernel)
def n27_d7 : List (List Nat) := ((((n27_d7_0 ++ n27_d7_1) ++ (n27_d7_2 ++ n27_d7_3)) ++ ((n27_d7_4 ++ n27_d7_5) ++ (n27_d7_6 ++ (n27_d7_7 ++ n27_d7_8)))) ++ (((n27_d7_9 ++ n27_d7_10) ++ (n27_d7_11 ++ (n27_d7_12 ++ n27_d7_13))) ++ ((n27_d7_14 ++ n27_d7_15) ++ (n27_d7_16 ++ (n27_d7_17 ++ n27_d7_18)))))
theorem n27_l7 : LevelN true n27_T 7 n27_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n27_l7_0 n27_l7_1) (LevelN_append n27_l7_2 n27_l7_3)) (LevelN_append (LevelN_append n27_l7_4 n27_l7_5) (LevelN_append n27_l7_6 (LevelN_append n27_l7_7 n27_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n27_l7_9 n27_l7_10) (LevelN_append n27_l7_11 (LevelN_append n27_l7_12 n27_l7_13))) (LevelN_append (LevelN_append n27_l7_14 n27_l7_15) (LevelN_append n27_l7_16 (LevelN_append n27_l7_17 n27_l7_18)))))
def n27_x7 := toC16 n27_d7
set_option maxHeartbeats 0 in
theorem n27_len7 : 897 = n27_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n27_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 897) (nx := n27_x7) hs n27_cfg n27_l7 n27_len7 rfl
def n27_d8_0 := Packed.states xRoots6 wBank 9 48 [0x423f9b07f030b0be,0x31617ea31fe143fa,0x4242c2fc58292fc3,0x5f840585f8b0285f,0x10bf16064bf028b0,0x63f9087b210fe2c0,0x1797e961fd2a3ff4,0x242f2fc5e292fc36,0x78405e5f8bc285f8,0xbf17864bf028bcb,0xe176060e17c2f02,0x7e030e17e751fc00,0x41fc38022fc0e1c2,0x7547f4c0fe971ffa,0xa1c2ffac3fbd47f,0x70041257070085f8,0xbb04800bf03024b,0x497e09061760900,0x601fc12602fc06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_0 : LevelN true n27_T 8 n27_d8_0 := n27_g8 (decHints n27_P 886 [0x41e04040442e033,0x41e040040003341e,0xd440f677612d4100,0x524241e0400404f,0x400049d48d67760,0x76763d1415242400,0x14e1f12452040400,0x401041e041e06776,0x440050f34404001,0xdff1f10400e0f34,0x1403b4404043b54,0x234e03032e044034,0xad48845ad5ad0023,0x2f6776102f515ad5,0x200206fe0560f51,0x2f48845c3f5f0f9e,0x11f32f4884501f52,0xe030300848442ffc,0xf677600525203034,0x33e070f56f00f21,0xf10f525203032e03,0x76768831f100f180,0x255230032e030300,0xf3e06776170f76f1,0xbf01050258820fd3,0x396f050252534013,0x50780df05680df04,0x3f10f10a6f0132f2,0xf43badb6f04bf34d,0x3b4b80df000f0111,0xf80f1fc01c80df0,0xf142f070fd80df02,0xf44242336bf47c5b,0x224244c6f444090d,0xe05bf00530322334,0xf00390df227bf1b3,0x8bf510030303490d,0x35790df5e3f19911,0xdf1230322004322,0x990df1b677611b89,0xf1b006bf3e0d6f1b,0xb41b41b390df007b,0xdf1b441b3441b41,0xf04015caf4141149,0xdf49bf67764141e6,0x201bf6f032234d90,0x1b6617771b614233,0x1b140a0df1bf90df,0x231118bf1b090df1,0xbc6f41b1b21b321b,0x321b007f01be3f41,0x611b2a0df11b1b32,0x7c53e4661b7771b,0xabf14142c3a0df04,0xa0df0322341b7676,0x1b6a0df1233201b5,0xdf441b1b4467761,0x47a0df0440e1b79,0x1b467761417f18c4,0xb141b41bbc52c444,0x4f27f01b441b343,0xbf0401037f0bbf10,0xe172f014f01d040c,0x11d1d141d124f142,0xd141d133382f134f,0xbf47f1ebfdbf11d1,0x7f44f40cf611464f,0x4f54f41d41d467f5,0x4f74f33a2f477f46,0x11414487f1e41418,0xf5252127f4333444,0x1010002cf05441c,0x97f10054f0004f9,0xf0054cf5a7f3cf3e,0xf94f6cf19915cfb7,0x12121101c7f7c,0x4e064f00bbf10101,0xa4fb2f9cf1e18cf1,0x3d7f097f37f43b4f,0x204300304cbf0030,0xdfe7f67760330255,0x77f1e0acfc4f5d0,0xf7f00d7f00]) (by decide +kernel)
def n27_d8_1 := Packed.states xRoots6 wBank 9 48 [0x3f04808bf03824bf,0x1024bf400fe09401,0x6090816e090a17e1,0x2dc12042fc0a092f,0x563f824565f82408,0x61fc121e2fc6e3f8,0x2087f4c8fe811fc3,0x5c5f8005c5dbdc7f,0x7010b717008bf038,0x6010015e060095c2,0x2bc020c2ac02002a,0x257804645780406,0x86caf00808af038,0x6120095e011495e0,0x2bc02102bc02142b,0x857804325781402,0x20ab00020af008,0x6030415e08061560,0x2bc10022bc0e082b,0x1057820285784810,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_1 : LevelN true n27_T 8 n27_d8_1 := n27_g8 (decHints n27_P 1399 [0xfbd0dfccfbcf114f,0x44e7f344c4f4cd0d,0xff7f03cf72fdd0df,0x31424f2fd0dfed0d,0x33214050e0df0311,0xe0df51e0df567762,0xe15c1fa2f1c1f142,0x4e0df3e0df134f53,0x82f5e0df44534454,0x1dbf1cb113131352,0x116c3e1b7fcb74f1,0x43ebf18fc2f112b1,0x41d14343d4fecf2b,0x38f28f147f134433,0xe1332bbd332be4f3,0x84f2b2bfbf86f2b1,0xfbdfcf118cf5cf2b,0xfcf3140cf3158f48,0xcb31e2f134411d6c,0xf6cf4cb87f4cbcb1,0xfccfe7f02f0df09c,0xfecf31315252ed0d,0x4f0df7773f0df628,0x2f94f1e444f1e466,0xf0df45f0df04040b,0xc2f7f0df45242426,0x46c7476764642bbd,0x34448f457fcb1313,0x5520c4f8f0df0311,0x46776118f3336c12,0x46c6c67f360df6c4,0xd0dfbd0dfa4f7cf4,0x4458f38fd4f18ff,0x769b42452049f0df,0xb4fc7f2b444cb467,0x90f1011e030300,0x30032112068f1010,0xf0dff2fcf0df6776,0x3434419b11ff0dfe,0x2101df0f2f01f4f4,0xf131313a0f1e121,0x3117301df767616a,0xf0df05f04412b434,0x116776311321120f,0x1e090f01001e1b0f,0xf4f2e100601df151,0x1df00112e010b0f1,0xf1f2f1068f03f170,0xb01df1a01df1901d,0x3113f701df1ff0df,0xf12b1a0f112b1113,0x25f0d015f4d0103,0x88f0bb040c0f078f,0xdf0d411df04023f0,0x44bb0d611df0d511,0x1df0d711df0dbbbb,0xb44bb911df440d81,0xc11dfb11dfa11dfb,0x45f35f444f48b33f,0x4644644bbbb4bbbb,0x21df0303031e0333,0xa2e04d10027f30f1,0x421df00321dfa0a,0xfa5ba9a98fa43fa0,0x5b1c8f53f1b8faa8,0x21df81fb21df5b77,0xf21df6e05b5bd8fd,0x15f004c2e004f00,0x1df9e0031df00a2e,0xf431dfe8f231df13,0x3f5b5b995b5b531d,0x5bf8f831df731df6,0xd19f09fa31df5b99,0xf6ea0a2e095b95b5,0x12e0bbf3e01eab3,0xf1b3f15c1ce025f0,0xf5cb3f5cb3fcd191,0xdf0078f100303037,0xc01012e0031df321,0x41dfa53fa0041dfe,0x55fec77ec00ecec1,0x3ecec29f441df73f,0x11a013300641df01,0xf1741df1ab77100a,0x11e0c0f1001841d,0x3088f9c0014fab10,0x65f1e0041df00030,0x39fa81faacac65f0,0xc52facb41df173f1,0x1df3007ac7ac52fa,0xfa065f330049f0c4,0x9ff41df1ad8fe41d,0xc0072f003c773c12,0x131df421df0023f3,0xf0e3c0065f03c000,0xf1113431162f3c62,0x53f0a43fcaf511d,0x59fd40dfa1a1aaa1,0x169f1d40df771aaa,0x3311351df41379f,0xab771aaa101451df,0x611df1e199f189f1,0x4fabaaa1aa98fc1f,0x43438c711df118c3,0x9f751df081f0aa8f,0x175fa75faaaddaa5,0xa7dd7dd951df169f,0x332c4b51df4a9f3a,0xf1a75f0d8fc51df0,0xaa7d777d179fd51d,0x8f2c811df112c82f,0xdf143aa75fa7daab,0x1e1dbf1cb1313e51,0x9f01a31dfcba11df,0x61df11a101085f1b,0xb17771e1ab11a1a1,0x95f1ab12b1261dfa,0x9bb11df119bebf11,0xf439b344f461df43,0xbc9f073f0fb91f09,0x5f1661dfa69fafbf,0xfd9ffbd0f2bd0f19,0x413117fb7fb7961d,0x11a01e9f03311a1f,0xdf1e19b1ab77111a,0xf111ab1119f6cc11,0xb4e61df4d61df3f9,0x71dfa029f0af0332,0xcc77cc9bd0fa79f0,0x112b2bfbf47f2b11,0xf12ecccd5d2b33f,0xe016161e101f9f1d,0xaf00110112e03031,0x12af1271df2e1001,0xf671df3af471df1e,0xe14c14c12e04c04a,0xdf00100fe04c14c2,0xfa71df183f5e0871,0xfd71dfc71df1b71d,0xaf1a5f1f71dfe71d,0xe0105e1012e01e15,0x61602e102fe05e12,0x12e0871df1003031,0x1df001e10281df10,0xc681df581df6af38,0x3039c69c69c9c09,0x5f0b5f1e0281df00,0x16af1881df13af1b,0x363b3b600981df,0x114afa81df10b5f3,0x3c001681dfb81df,0xb5f00083f1af088,0x271df43431616a10,0x5f2e1c81df03af01,0x344361163e1c5f1c,0x5e1c5f04afe81df0,0x169b111c5f112afa,0xf43433bf81df1616,0x4e1091df06af01a5,0x11d5f1d5f]) (by decide +kernel)
def n27_d8_2 := Packed.states xRoots6 wBank 9 48 [0x3f0305cbe04010af,0x6176060017606001,0x4322fc0c032fc0c0,0x18045f81c0c5f81,0x365f9287f03128bf,0x1018bf030a4bf030,0x6064d17e060a17e1,0x317e060817e9a1f,0xc042fc0c192fc0a,0x78186c5f819f05f8,0x4d63f9ac2e5f8d87,0x172fd3e3fa7c2e5f,0x7fae172fc903f920,0x5d8002e5d8002e5,0xc8bf0185cbf0b83,0x170117e070b97e17,0x7c2e292fc36172fc,0x65f85c285f8482e5,0x64bf0285cbf0805,0x1d17e170217e17,0x3a1fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_2 : LevelN true n27_T 8 n27_d8_2 := n27_g8 (decHints n27_P 678 [0xdf291df034436116,0x12b1e1d5f1e10681,0x5f11d5f115af12b1,0xf2e344406f4f5f4e,0xc4d3405bf3393fb1,0x991df5252891df07,0x3f0054f07af00544,0xc0b1f0b1f2e015ff,0xaf3e0c91df00a3f7,0xa1df5f91dfe91df8,0x91911a1df194f150,0x27c27c7c07c07c00,0x5f450df0064f007c,0xf11e093f093f2e02,0x5c15c12a1df1b2,0x1df3a1dfa3f78f34,0xf14134aaf449af4a,0x52f8a1df0c0f7a1d,0x303039a1df04388f,0x43c91df23f62f04,0x43003048af411df4,0x61aafaa1df125520,0xdf891df3e0330677,0x1df408a1df000e91,0x345141511df3409a,0xf52611dfba1df141,0x1b4323435243711d,0x44911df4243811df,0xf14405ca1df03443,0x442332677615da1d,0x47c54457c7c52c2c,0xf0ea1dfa11df74f3,0xf1c2f2b4bb7cfa1d,0x3bb40b1df143b11d,0xf1c11df314334134,0xbd33f84fcb431b1d,0x143142b4bb8b4341,0x2b1df034434435f4,0x3167764425520aaf,0x2b45f060df2b4413,0xdf442a1df1a1df2b,0x40e5f1b1df0b1,0xdf00400e5f000303,0xf125524b1df003b1,0x3677616b1df5b1d,0x8c434344244f5f30,0x1df050bc58cf5f8c,0xdf515bc44bc5447b,0x406f3223677618b1,0xf9b9b4343443b414,0xf0ab1df9b1df9b06,0x445252bb1df05b1d,0x766eb1df26fcb1df,0x419b3113677fb1df,0xbc430c1df4542552,0x1df551c1df2e0b1f,0x19911c7f9b1df12c,0xb1f0003c1df000,0x25c1df004c1dfbc0,0x93fbcbc0bcbc2bc,0xc5c11b4fab1df12e,0x3b1df0093f2e015,0xf4c1dfbaf45b1df4,0xf419c1df18c1df36,0xb1df340330052f52,0x1255c1df62f62f04,0x3341b41ac1df1145,0x41cb1df343125342,0x3bbccc1df0bc1df3,0x6f3413349b3b46c4,0x121df04053200212,0xdf132e03322304ad,0x4ec1df4677614dc1,0xf4004004000fc1df,0x400030]) (by decide +kernel)
def n27_d8_3 := Packed.states xRoots6 wBank 9 48 [0x3d01800bd01800bf,0x17e000717a00051,0x22f400022fc0e0,0x525d86c005d80,0x7f00050bb09000bb,0x783c7f0003cbf198,0x4483f8447f00044b,0x341fc263f800265f,0x6c00042fc0a002fc,0x5d800745d9b0005,0x28b901800b90180,0x7172001917600,0x6400022ec0e002ec,0x5d800865d800045,0x1a0bb0003cbb1980,0x2400176000897600,0x6c00342ec00132ec,0x25d814005d840005,0x7b00010bb0006,0x1d91fd4c3ff607f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_3 : LevelN true n27_T 8 n27_d8_3 := n27_g8 (decHints n27_P 1593 [0x120d1df152520100,0x1321df10390df012,0x1df21246f121e100,0x4d1df13d1df2e12d,0x1df1221215d1df11,0xdf8d1df007d1df6d,0x101022000209d1,0xd1df6e15e0ad1df0,0xdfdd1df11cd1df1b,0xf7b02200027e0ed1,0x1df4b000b1e0fd1d,0xb6d884b1e1df4b0e,0x1df3e1df4b2e1df4,0xf52520b6b5e1df4e,0x520b2527e1df6e1d,0xe1df00b0020b5225,0xfae1df220b9e1df8,0xf220bdaf220bbe1d,0x90df0009d1dfde1d,0xb001af421df0b04,0xebdbfe1df0bee1df,0x1df0b0f1df0bdbeb,0xf3f1dfdaf2f1df1f,0x1122143f10504f1d,0xe1df0e1df1110510,0x1df511050101511e,0x6f1df05152e1225f,0x118f1df7f1df1001,0xdf2e122001151000,0x122198faf1df19f1,0xf1511fe1df1e1df1,0x2bf1df050271dfa8,0x2e1dfbd1df3d1df2,0x5cf1df050500f1df,0xf1df5ef1df5df1df,0x2df151550505055f,0x5102df022919100,0x55302df202df50,0x99115402df1001e5,0x4d1df222afb8f221,0x51f1df3e1dfcd1df,0x5153f4343502df55,0x2df6776511553e1,0xb12002205702df56,0x344315555d1df115,0x521000802df20220,0x2df661777902df61,0x2dfc02dfb02dfa0,0xd1df1e02df1c8fd,0xff02df11ef1df2e1,0x22f1df204b0012d,0x2df435515b7b5502,0xf43312df3212df11,0x4b412df471dfb21d,0x28e1df6e1df2020,0xf1df4b04b20512df,0xa02df612df14b4bf,0x6812df777712df61,0x4343533af81f0b56,0xdf6d1df6b5912df5,0xb550bdaf4e1dfdd1,0xa12df151515556b6,0x7b75767656b12df5,0x3f1df7b4b2002025,0x1df2227b034431e5,0x127b000c12df205e,0x567761c02dfd12df,0xdf671dfd21df92f5,0xfed1df7d1df7be12,0xdf9e1df7e1df5e1d,0x2df1e7b5f1df4f1,0x12df10b56b534435,0x4afd8f4b5677615f,0x252022df010b50b5,0x5b15c02df5122df5,0x5a02df25529d1df0,0xf02df11222df5,0x7bf505007af00505,0x5100422df00322df,0x5622df19911522df,0xf1000220055722df,0xc1df199114cf822d,0xa22df0a1df922df1,0xd50df002cf005000,0xad03c1df000f21df,0x18e0c22df00b22df,0x22df010dc01012e0,0x32dff22dfe22df0d,0x132df19910012520,0x432df332df232df,0x97f0b22df0322df,0xdc0632df0532df01,0xa3f0871df10031df,0xf46f732df14c1df0,0x2a32df1932df832d,0x32df1dcdc112146f,0xe32dfd32dfc32dfb,0x42df1f32df2e1000,0x42df142df1dcdc10,0x542df442df342df2,0x13e0dc1dc1642df,0xe0842df8e0742df0,0x11a42df942df100f,0x2dfc42dfb42df188,0x1f42df2e1e42dfd4,0xdf011e08181052df,0x52df2e1002152742,0x101000252df11,0x8fe0452df1352df,0xf8e0652df00552df,0xdf952df852df752d,0xdf6d886db52dfa52,0x2dfe52dfd52dfc52,0x2df062df6d886df5,0xd86d362df262df16,0xf1e0d22df6b4e086,0xf752df462df0462d,0xdf15252662df562d,0x3e09191762df1232,0x862df125520462df,0xb6e019911432df,0xb0eb0352df0e22df,0x962df00462df000d,0xc62dfb62df0a62df,0xdfbe1dfd62df20b0,0xdf072dff62df2e62,0x2df642df272df172,0x2df1e0dbebebdb37,0x1df03cf0c22df042,0x83fdb0131dfeb070,0x72df5c1df0c91df0,0x772df672df572df4,0x2df872dfdbebebdb,0x72dfa72dfd62df97,0xdfdbebebdbbe1dfb,0x2dfe72dfd72dfc72,0x82df0ebdbebdbf7,0x201021201231df10,0xf11732df1f22df11,0x1e02df1472df852d,0xe15282df1182df4e,0x8f482df050382df1,0x942df46f11a71dfe,0x515572df952df111,0x15e02df582df5111,0x5782df5682df199,0xa42df04cf882df,0x9982df1551102212,0xb82df4c1a82df95b,0xfe82dfd82dfc82df,0x32df11b71df431d,0xfa42df932df832df,0x51672dfa52df452d,0x92df092dff82df15,0x2df392df10292df1,0xf1df7f1df1001149,0xdf14c1115b2e1518,0xe1531df692df1592,0x1511772dfb52df2,0x992df892df792df,0x650df1c1df0a92df,0x20c52df0c71df63f,0xdfb32df4b4b24b20,0x2df562dfc52dfb42,0x92df972df872df96,0x82dfc92df1e12dfb,0x92df95b9d92df11b,0x92dff92df5554c1e,0x5050d71df731df5b,0xf56b1a2df50a2df0,0xdfd52dfc42dfc32d,0xf5df1df5cf1dfd62,0xf511e5f92df5f82d,0xa2df53a2df152a2d,0xe12df5b59194c514,0xdf000a1df5a2df05,0x2df00e52df2226a2,0x2df7a2df1412dfb9,0x31df92f5519911d8,0xfd32df7b7be71df8,0xdf662dfe52dfd42d,0x2dfb72dfa72dfa62,0xdf55b92df092df58,0x2df5059a2df08a2,0x15aa2df155302df2,0x1dff8f412df51991,0xe42dfe32df0b0bf7,0x2df555be1dff52df,0x10ca2df1ba2df08a,0xf0111a31df1b7f10,0x111010ea2df1da2d,0x2df151c72df062df,0xf111b2df10b2dffa,0xf14c1115b2e1192d,0xdf113b2df1112b2d,0xdf094f0a5f09f430,0xff42dff32df114b2,0x5b2df0d72df162d,0x7b2df6b2df0232df,0xd82df59b2df8b2df,0x2dfab2df13b2df15,0x94cbb2df1ab2df2b,0xb2df0115bcb2df91,0x1fb2dfeb2df1001d,0xdf4e10c2df151001,0xdf262df2e119f1c2,0xc2df02c2df111e72,0xc2df004c2df0c7f3,0x642df432df6c2df5,0x2df7c2df55b82df0,0x5cf1119911c2dfab,0x2df115af5d08f03f,0x72df362df052df04,0xbf2bf292df382dff,0xfe02c2df1ab2df12,0xf9e0742df0022204,0x19911e02df51752d,0xf2e15e12df5412df,0x391912b2df11c2d,0x12121102024e03,0xdf9c2df8c2df6776,0x30300bc2dfac2,0x202dc2df1e0cc2df,0xf1525255dc2df020,0x7676ec2df19c2d,0x20b20002022e0303,0x1bc2dffc2df10e0b,0x6776]) (by decide +kernel)
def n27_d8_4 := Packed.states xRoots6 wBank 9 48 [0x3f010a8bd018a8bd,0x61762a0217e05151,0x40c2ec0e0c2ec060,0x30085d814185d80,0x7fdc1ffb63ff687b,0x21fc06a22fd42032,0x40e032f40e032fd4,0x5f80c045f80c425e,0x587f01958bf1980c,0x701850bf0900cbf2,0x17e030217e050197,0x200197e0b1fc060b,0x38fe031397e201fc,0x7f0a8fe030a97e2,0x281fc063f9307b26,0x517e070517a441fd,0x20a2fc280a2fc240,0x1fdf23f810145f81,0x71917e5f1fcd2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_4 : LevelN true n27_T 8 n27_d8_4 := n27_g8 (decHints n27_P 889 [0xcc2df1010742df10,0xd2df0d2df0022000,0xf752df0b02d2df01,0xd2df3d2df220dc2d,0x9c2df01c2df1e01,0xdf0815d2df04d2df,0xf1d2df00bc2df6d2,0x21211742df012b2d,0x10007d2df1016e01,0xd2df9d2df8d2df1e,0x6b26b6b06bbd2dfa,0x50df07d2df5e06b2,0x1cd2df0cd2df1e00,0xc15c1dd2df19d2df,0x52df00b0b20b2005,0xf10cd2df1e00b0b7,0x15c5c11bd2dfed2d,0x1c2df100cd2df2e0,0xf0b2f0191f121211,0xe2df09d2df0fd2d,0xe11e2df11e2df111,0x211211b3f2e2df3,0xf4e2df00b4f3e2df,0x2df5e11e2df0bd2d,0x1e2df1e1cd18cf2b,0xe0100200206fe011,0x10003031e006fe18,0x30076766e12124e0,0x7761e121121e0300,0x7f532df401e17e06,0x304632df04330d,0xdf46776300324523,0xf2e04006e2df45e2,0xe2df1007d2dfd22d,0xc10c19e2df8e2df7,0x6d1df281df041df1,0xdf1de2df100ce2df,0x2df0f2dffe2dfee2,0xeaf113f2df1eaf1f,0x5f2df4f2df000,0x2e07f2df06f2df01,0xf7f2df9f2df8f2df,0xe22df11c0c11af2d,0x51146fcf2dfbf2df,0x152d1df21020d1df,0x7620021521123443,0xdfef2df5df2df567,0x1df3d1df11151141,0x3df55ff2df2506d,0xdf5203df50103df0,0xdf0f32df4d1df303,0xc0603df503df403,0xc0c00703dfec11c0,0x3df803df042df01,0xdf01142df0a03df9,0xecc03df1b03dffe2,0x3df43e03dfd03df1,0xf43113df3013dff0,0xa1df381df55f250d,0xdf8d1df132df36f3,0xf108d2df0d2df242,0xe2df18f2df01213d,0xbf2df8f2df0f2df8,0x3df2413df313df52,0x3df503df01015251,0x713df777613df680,0xdf342df1ce03df66,0x3dfd03df7e2df403,0x3436af73fec11c81,0x913df9d2df232df4,0xdfb13df5252a13df,0x3df7676d13df6c13,0xf10813dfc03df7e1,0xdf1f2df442dff13d,0x1103443023df813,0x13df677610012552,0x1df581df441df0c8,0xd2df332df8c1df4a,0x603dfcf2df9e2dfa,0xcaf2df703df903df,0x23dfe03df542df0,0x52223df123df3443,0x6776423df323df25,0x1df29ff13dfe03df,0x42df9d1df432df68,0xdfeafbd2df1d2df6,0x2025e03031e09f2,0xf677621125156e10,0x6fe05623df5523d,0x11802df519e02002,0x15823df5723df188,0x181a23df1923df2e,0x2e0742df11e03038,0x600121207f2df101,0xcc03df0cf13df677,0xdf52526e03031e01,0x13df10c1c23dfb23,0x1df4e0303007676b,0xd23df1e0842dfad,0xdf1525200d23df2e,0xf23dfe23df1c1423,0xf0007f2df2e06776,0xd1df00033df0d23d,0x1dd250011133dfd,0xd1dfbd1df233df05,0x50433df0333df10d,0xcd1df0533df17d25,0xdfb23df1fb1923df,0x42df423df00c0e23,0xb13df081633df0f,0xc23df1cc1a23df1c,0x52df0733dff23df,0x641df1010100010,0x6033021123003040,0x4933df4833df677,0x152df43431741df0,0xc0b33dfa33df111,0x1010111212913df0,0x1841df4343117676,0xf1252df1c0223df0,0x1102112d33dfc33d,0x3df7f2df1e167760,0x223df10c1c33dfa3,0xe33df1]) (by decide +kernel)
def n27_d8_5 := Packed.states xRoots6 wBank 9 48 [0x783f8f47e010c8bf,0x5010fe401fc783d8,0x17e1b0717e070717,0x142fc240e2fc1c29,0x141c5f8401c5f838,0x707010bf07064bf0,0xfe078597f0a0397,0x70117a070117f0b,0x7c0e292fc0e1b2fc,0x65f81c285f8480e5,0x1407f03940bf1201,0x3f0281cbf03840bf,0x397e070217e070c9,0x7062fc40072fc0ea,0x1fc4c3f81c4c5f81,0x1c7f550fe251ec4a,0x70d884bf01084bd0,0x17e121097e291097,0x212fc20212fc2821,0x64425f814]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_5 : LevelN true n27_T 8 n27_d8_5 := n27_g8 (decHints n27_P 687 [0xdfb33df1c1913df1,0xe0352df1f33dfd33,0xdf51f043df51f16f,0xf243df51f4884143,0x443df4884343df51,0x4743df643df543df,0x2025e03031e0848,0xb54b5884b54b54b0,0x4b67761843df5154,0x9e0200206fe00b22,0x871f5a43df5943df,0x8871f54b5512df58,0x3dfc43dfb43df71f,0x3871f871fe43dfd4,0x652dffd1df2e030,0xdf0052520f43df5e,0x13df6776153df053,0x20253df30031c11f,0x7611c423df120b0b,0xf000752df0b2e067,0xf1e0f43df5e0253d,0xf453df353df0253d,0x43df00553df4e1d,0xf1d40df105025caf,0x43df01653df00e1d,0xdf1e1df1ab25c1f1,0xe1df0b1dd258c243,0x53df20b2004e1df2,0xdf17d252c343df07,0x853dfcb443df3e1,0xdf10f13df01b43df,0x53df062df1ab1053,0x3dffaf84ba53df09,0x3df1fb1c43df9b54,0xc53df8faf162dfb5,0x1ab1d43df6c643df,0xd53df01c10262df,0x3df1e43df2b743df,0x1df40362df1cc115,0x452300304043309a,0x3677614e53df12,0x462df1e040040003,0xeaff53df000cd2df,0x3dfdafb5f65f31e0,0x163df5151250006,0x3df0363df1263df1,0x3df0257b20525246,0x3df56b463dfdaf56,0x7e1dfac9c763df66,0xb234436b5063df22,0x7615863df15520b6,0xb5881df39f200267,0x553df133dfce2df6,0xdf0963df6b5063df,0xf9cac6ba63df03f2,0xd63df1c63df0b63d,0xe63df100c0ac9c,0xdfeaf0f63df1010c,0xdfde2df03f2df073,0x1273dfb13df6b173,0xcc13df273dfc63df,0xdfe63df19e2dfac9,0x1eaf0373df10ca33,0x3373dfc13dfee2df,0x255201c223df0344,0xf100167760cc13df,0x81dfb41dfa01dfbc,0x7e2dfdd2df762df9,0xf940df940dfe33df,0xf63dfd63df66f66,0x4f2df2025e03031e,0xb57b57b00473df00,0x73df5157b57b5887,0x6fe027b52677615,0xdf9e05f2df002002,0xf5873df5773df673,0x6f5c12df57b58816,0xa73df973df16f881,0x6f816fc73dfb73df,0x52528e03030081,0xfd73dfb10dfb10df,0xc03df0c16776e73d,0xe07f2df000303001,0x5252253df0253df1,0x7676b13df10c1,0x473df0453dff73df,0x3df253df000673df,0x1050251e09f2df08,0x283df2510183df0,0x256b383df0205225,0x483df073df1973df,0xf87b683df0583df0,0xc01d73df1a73df0b,0xdf080bf783df0100,0xe73df1b73df10c03,0x883df1]) (by decide +kernel)
def n27_d8_6 := Packed.states xRoots6 wBank 9 48 [0x7f2d808bf02084bf,0x5008bf0128cbf2d8,0x4bf010d0bf350fe6,0x68fe0d0117e023e,0x7ea40117e020a97e,0x22fc04292fc36022,0x45f808285f8480,0x1064bf02808bf08,0x7e120d976020217e,0x43f9e47f4d8fe831,0x5017e9d1fd383f93,0x7e12ee97ea01fc24,0x20a176301fc24302,0x424042fc0a122fc2,0x142fc923f848925f,0x7c50142fcb43f968,0x142ffbc142fc503,0x2fc0a142fca83f95,0x231f8463f85008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_6 : LevelN true n27_T 8 n27_d8_6 := n27_g8 (decHints n27_P 796 [0xf2df01c73dfb63df,0x40b62dfc41df3409,0x3400049f40040400,0x61983df412542300,0x4b1df3000330677,0xae1df250bc62df04,0x1dfe41df43430daf,0xb550b0b2520b5a8,0x67761a83df5150b,0xb58e1dfb83df2022,0xdf0c83df1cbe1df0,0xdfed3c0be83dfd83,0xdff62df1f83dfd33,0xdf1323dff83dff53,0xf41df43433ced072,0xfde1df862dfb81df,0xdfed2df3d2df172d,0x13df00c0f33dfaf2,0x93df083dff53df9,0x323df1c5252193df,0x6493df393df293df,0xf10110677593df76,0x23dfeafbf2df693d,0x423df272df793df3,0x3df25372df793df1,0x3df1ee1df1551109,0xdf1193df993df189,0xdaf0f1df4b52fe1,0x1df250b83df2020b,0x3df1293df01c011f,0xdf0d83dfc72df0a9,0xdfc53dfed3c0bb93,0x72dfb53df3cedd72,0x93df0693df1001ce,0xdf515159ff72df13,0x1e15111511122c93,0x50154343169f225,0x57676165151d93df,0x505e93df03443117,0x515179f116776151,0x51df141e14c1f111,0x30f93df40c1f4113,0xa3df67762332311,0x34316f1df41a3df4,0xf17f1df111451df4,0x83df163df1e18f1d,0x2002221112a3df22,0xdf263df3a3df6776,0x43189f11993df4a3,0xf0263df019f1df43,0x2121112121e15a3d,0xf199f43431176761,0x93df06a3df01af1d,0x1677621121112129,0x47a3df0448c431e,0x776148a3df1348c3,0x8c4448c448c32236,0x520550b25bcbf1df,0xb5534439a3df5550,0xdf120baa3df0b220,0x22067761003dfba3,0xcf1dfc81df751df0,0x463df0b0bdf1df0b,0xdf0b0bc93df383df,0x25da3df5ca3df9a3,0x29a3df5c5f75f31e,0x1212dd1ea3df1522,0xdf03443155152152,0x61521120003dffa3,0x1df13e0df1221677,0x1333df11002df195,0x4a9f342c1ea3df1e,0x51df442c42c42c44,0x4300b3df4042c44b,0x2677611b3df4132c,0x3df0557c102df233,0x343780df50f255ca,0xdf50be81dfc51df4,0x3df6b5302df5202,0x740df740df533df1,0x2b3df2b83df753df,0xb3df203df1226b55,0xbca3df2002677613,0x151da3df525506b6,0x2df1d51df43437d1,0x14b3df0203df0140,0xdf1511da3df12121,0x26776b3df76615b3,0x3df2512217d11211,0xdf148e14cb4cb15b,0xa2df4cb4cb1e1e51,0x3112127b3df0401b,0x1433cb6617774631,0x448b3df4e1ca2df1,0x3df853df1e19b3df,0xcfe1a93df483df96,0x4cb4e2f111ab3df0,0x1e1]) (by decide +kernel)
def n27_d8_7 := Packed.states xRoots6 wBank 9 36 [0x77df1f42c3e8587f,0x702840b7020fe381,0xfe053097e370297,0x200297e051f17e61,0x7c0a182fc0a7f2fc,0x2842fd06052fc303,0x2dc0a042fd083f81,0xc578148a5781408,0x51fc9e3f9747f029,0x496042fc08192dc0,0x252fc08812fc963f,0x7c723f8e4085f811,0x5fc24085f8102a5,0x11365fa787f4f01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l8_7 : LevelN true n27_T 8 n27_d8_7 := n27_g8 (decHints n27_P 635 [0x43434bf41fe0f41f,0xea2df1da2df11b9f,0x3df3f2df953dfbe1,0xdfbb3df12d83df58,0xf677601011212fa2,0xdf41f5e11c00f13d,0x85f11db3df41fcb3,0xdf41fea1df41f111,0x9fe1eb3df3e1bc1,0xf583df3f2df213df,0x6fe116fe01e1fb3d,0x7e1b6fdcff1fdcf0,0xfa1dfdcf111161df,0xfa2df3e1cc1dfdcf,0x3dfa63dfa53df4e1,0x344306fe1b93df68,0x3df211201c223df0,0xf12b12b11677610c,0xf1e10c3df1e12b2d,0x3b2df1c3dfc2f195,0xdf2c3df10c3df5e1,0x1df114c3df1e13c3,0x16c3df5c3df49b46,0x61f40b1dfbd7c3df,0xdf9b43fb13d4ffb1,0x49c3df04461f48c3,0x747664349b324520,0xdf9b4449b4311367,0x3df1c3dffd2df4b2,0x2df913df1ac3df8c,0xdf8cc3df0bc3df5b,0x3dfd63dfa13dfbc3,0x603dffb1ec3dfdc,0xdf1fbd73df1fc3df,0x1d3df0d3df00cb23,0xd3dfa13df7b2df08,0xf34433d3df2d3df0,0x423df025520ca13d,0x420df0110677601c,0x2df091dfc9f420df,0xd2df8b2df022df6b,0x633df403df0e2df5,0xa3df51783dfc63df,0x115221fb14d3df1e,0x56d3df034435d3df,0x1211267762112150,0xc2e1511151661df5,0x3dfbdd5fd0f32e1c,0x3df11e2dfab2df8c,0xf118d3df1800df7d,0x4d2f11ad3df19d3d,0xfcc3df1bb2df4d2f,0xe12d3df1d3dfdc3d,0xdf7d3df17d3df4,0x11fbbd3df117fb18,0xcb2df61f3b61f3b6,0xd3df8ec3df82e2df,0xdf15d3df14d3df13,0x8d3dfcc8d3df14c3,0xf406c411a1f143e1,0x776133121120cd3d,0x3df11db2df36c436,0xb2df111e9f4343dd,0xfe63df1e1fb2df1e,0x677610012112883d,0x434319b0c03df0c0,0x2913df00c011c2df,0xc3df10c3df1e121,0xd3df1117fb767616,0xdf1e1dd3df3c3dfe,0xb12c2df1f9f110c3,0x441bdd61dfe4f342,0xe61df442b42b42b4,0x5420fd3df4042b44,0xdf1331677632b432,0x428f26f33e2df3c2,0x1e3df2b0e3df1c2b,0xdff23df1cc153df1,0xdf2e3df4c2df02e3,0x291df0af43430123,0xe2df5c2df123df1c,0xd53df733df703df4,0x13df0c02552693df,0x393df0100167760b,0xf3e3df123df803df,0xf3e3df0223df6c2d,0x71df434325114e3d,0x11515e3df0501510,0xf212216776211251,0x1515b3d]) (by decide +kernel)
def n27_d8 : List (List Nat) := (((n27_d8_0 ++ n27_d8_1) ++ (n27_d8_2 ++ n27_d8_3)) ++ ((n27_d8_4 ++ n27_d8_5) ++ (n27_d8_6 ++ n27_d8_7)))
theorem n27_l8 : LevelN true n27_T 8 n27_d8 := (LevelN_append (LevelN_append (LevelN_append n27_l8_0 n27_l8_1) (LevelN_append n27_l8_2 n27_l8_3)) (LevelN_append (LevelN_append n27_l8_4 n27_l8_5) (LevelN_append n27_l8_6 n27_l8_7)))
def n27_x8 := toC16 n27_d8
set_option maxHeartbeats 0 in
theorem n27_len8 : 372 = n27_d8.length := by decide +kernel
def n27_d9_0 := Packed.states xRoots6 wBank 9 29 [0x7e1c1fc5e3f8b07f,0x378046f170fe091,0xfe171fc0c3f82,0x7c183d8a87f000f6,0x7f050fe031fce03,0x211fc0e3f8387f19,0x78a47f0d8fe021fc,0xfe101fc283f8487,0x107f0c8fe05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l9_0 : LevelN true n27_T 9 n27_d9_0 := levelStep_fast (nl := 372) (nx := n27_x8) (decHints n27_P 2188 [0x3e32dde303303e3,0x200040f0201fe,0x607070601000fd,0xf3d540df9d0008d0,0xdf43b3b4e1f540d,0x3b4e0f540df50f54,0x460f12f02ff1f43b,0xf00201e3033b43b,0x22f000221e0c3ff,0x1f00060707060100,0x3fe3033332f0000,0xb4fcad11fad00fe0,0xb421fad42fad43b3,0x10f70f56f00f43b3,0x9e323327e33b43b4,0x22231f2233380f,0xd3f076f1b0040f4,0x333bf020f0103b01,0x80df1b96f4119e23,0xdf1b61747461116,0x1b6f44bf1ba6f478,0x3b1c80df1b80df2e,0xf1d3331331be33b1,0xbf03335bf3e3d80d,0x7bf0c6f10090df6,0xdf390df00fd4001,0x1e3f08bf0101d049,0xdf790df2196f422e,0x3d6f1990df2e1890,0x90df19bfe6f2e133,0x90df61747461f6fd,0xf2a0df07f40a0dff,0x131d11d1abf43a0d,0x12100115a0df1003,0x116171716133322e,0xe37a0df1116a0df1,0x1011017f10ae318,0xfe104f027f010101,0xd80df7e31e1bbf03,0xcbf033337f3372e3,0x34f024f072fa014f,0xaebfadbf082f01e7,0xe70cfafbfa3e747f,0x1e754f67f57f44f1,0x77f64f0de3de6373,0x84f01074f0a2f10,0x7f12cf11cf2e187f,0x380f2e32d333cf19,0x7e337fbb3e35bf2e,0xb7f4cf0a7f33a7f,0xbb094f06cf05cf7c,0x8d400c7f07cf040,0x4f7cb2f7c9cf8cf0,0x7f7cb4f7c4bbbb4a,0xdfe7f24a6f427cd,0x7facfc4f4bbbb45d,0xdf1407f41ccfbcff,0x64bb4bb4cd0dfbd0,0xf003a7f1e3746474,0x24009d4ed0dfdd0d,0xbcb6f40e0dffd0df,0xbf42e0df1e0df142,0x36474746413e0dfa,0x4e0df0333a7f06fe,0x18f0c2fbc05e0df,0x28f0d4f0403b0ecf,0x43b3b4e4fbc38fbc,0xf43b3b4fcfbcbdbc,0x3b42f0dfe2f58f48,0x220231f2221e03b4,0xdf3f0df3040f530,0x10cbf5b0106bf04f,0x1e24e0df04cf064f,0x6f0df5f0df04e20,0xf0df0105b017f0df,0x2268f90f09f0df8,0x22f2f222cf0df222,0xef0df2224c2225b2,0xdff4f511ff0df222,0x75b75b6111a0f101,0xdfb0f505f301df61,0xf2e103f5701df601,0x5b15b1a01df1901d,0xdf013f0b01df2e0,0xf4c014f5b017f009,0x2225e0df0b7f077,0x5b078f25f015f4d,0x1df23f088fc0f04c,0x11df611df511df41,0xdf4c5b5b4c811df7,0x1dfb11dfa11df911,0xf8b33f4c5b5b4cc1,0x305b4c5b4c45f35,0x121df201e232e,0x60707060100030f,0x421df000321df00,0x2220222be01e21e,0x2e19e298f9e043f0,0xdf3e28181b8f1a8f,0xf010c6f2e09e2121,0xf05cf0a2f1072fb3,0xf010b3f01053f0c2,0xf181f2e1b21df0c8,0x30b3f1b3f1d21d,0xe0d8f10020afe030,0x60707060100221,0xe0031df000f21df0,0xd3f2e006fe19e015,0xd131df30107bf010,0x4fec0e8f231df30f,0xf018f06cf074f102,0xf015f6f0df4d5f0d,0xc02e10010053f143,0xf0531df431df010e,0x831df22e1731df63,0x2e1a31dff8f21f4f,0x15d2e100019f109f,0xfcd617ec7ec6191f,0xf73f55f141df041d,0x1ec1641df29f441d,0xdf0021e032e030ec,0xf00221e0841df741,0x66007077006065,0x7fe0b41df00039f0,0x3e017e025f7f0df0,0xf149f6e1000c41df,0x59f1f41df2e1e41d,0x11301169f1308181,0x716100022e12165f,0x1df11179f1116171,0x4f1010101012e035,0x8f10ecf094f01103,0x101010011001107,0x3006fe189f0451df,0x20afe0303099f000,0x221e075f751df00,0x700601000951df00,0xf000a9f006600707,0xb51dfbe0c0f8f0d,0xd51df4bc51df4b1e,0x4be51df4bfaf884b,0xdf85ffaf88fafb9f,0xf8faf95f261df161,0x8bf06b020f2e08fa,0x84f9c082fac027f0,0xd461df30d4f07cf0,0xf0df0661dfc9f308,0x431df0c8f6b088f9,0x451dfc41df0531df,0xf00b51df009c0ac0,0x6bd9fa9fd0fd9fd0,0xacac9ca1f6b961df,0xf26bf9f6be9f6b9c,0xfe61df26bb0fd61d,0xf071df9cacac9c0a,0x1471df2af271df1a,0xf4af1671df55f3af,0xc69cac9cac9c871d,0x32e031e07ac69c7a,0xe0a71df83f0021e0,0x1000b71df000221,0xe0c71df006070706,0x7bd71dfae063f0cf,0x887bf71df7be71df,0xbf5af7ba5f7b0bf,0xf381df281df0bf88,0x80bf80bf581df6a,0x9d881dfb5f681df3,0x20bc71dfd9fd0f30,0xfb81dfa81df981df,0xdfc5f1c81df20b03,0x1df641dff81dfe81,0x6ed73c73c6ed109,0x4f0e3f00b03bf5e,0xc7f087fed0dbf3c0,0xdf68f23f90f028f0,0xf0b21df0b98f0411,0xed03c089f0731d,0xf0bd71df00d9fd0f,0xd3c3c0b291df0bd5,0xc3cedf5f0be5f0be,0x91df93fb1f06fed3,0xaf3dcaf3ced3ced8,0x196f132e11e211fc,0xb2fcaf111ebf1e13,0x222cf0df2238fcaf,0x1df3e101f4f102e1,0x2d5fe71df961dfc5,0xe2991df3e212213e,0xaf11161717166e13,0x91df132e1a3f1117,0x201118af1013111c,0xf111617171611e21,0xfc1ff91df111e91d,0x47f3e11e2fcc1fe1,0x2e4fc1fa4fc1f111,0xfd51df5e1222f2f2,0x1222291dff71dfa1,0x42f8c50f8c9e18e2,0xfdd118c990df11e2,0xd8cb4f8c1cf18cfb,0xa1df38ca6f538cb,0x1222ef0df221a1df,0x1df1dddd1149f09f,0x2a1dfe5fa5fe9fe5,0xa1df3a1df05b0f50,0x229afae2991df224,0x17a1df1aaf2e19af,0xa1df8a1df117af51,0xdd617dd61dd1dd19,0xa1dfaa1df32c2227,0xfca1df0532cb6f5b,0xf20ea1df03f5da1d,0x50b1dffa1df1129a,0x26177d77d6111a3f,0x11e221f2ce0f2c22,0xf12c0cf7d112cd6f,0xdf22fcf2cd7f2c2c,0x1e41df19f1222ff0,0xf5aff9fb9f17d7d1,0xdf2e12229af8e2f5,0xb7d17d12b1df11b1,0xdf132e100fcbf1fc,0x1e131314b1df13b1,0x4fcb11144f2e1e6f,0x101e133f1148fcbc,0xdf1016b1df15b1df,0xdf071df85f7e17b1,0x8b1df1112106f281,0x717711600fe12121,0xdf5e19b1df116611,0x56f9b02f9b5e1ab1,0x19b9bf119bb80df1,0xcf9b97f19b57ffb1,0x7fbb1df39b58f9ba,0x1df126fcb1df39b0,0xdf5d181f1a8f8b90,0xf161df1fbfb11f41,0xeb1dfb1f381df1a,0xdf00c1df55ffb1df,0xf1aaf6e12c1df1c1,0x217af3c1df211b1d,0x1df3e15c1df4c1df,0x1dfbaf36fbaf11ab,0x1df61fb1fb136f9b,0x9c1df7fb617fb68c,0x13111ac1df131e17,0x2e1210111bc1df10,0x1df1161717161e12,0xf7e170f6c12f6ccc,0x1e2f6cf7f6c11167,0x71df261df8e135f1,0xc1df04fe193f6af2,0xc1dfec1df32b1e1d,0x46f32babf0d1dff,0xf4d1df3d1df2d1df,0xd1df2105d1df641d,0x21a3f8d1df7d1df6,0x7cc61cc1df36fbaf,0xf2b60f2b111617cc,0x90df112bc80df110,0x54fcc1bbf12bf6fd,0xdf2bbcf2b3cf12b,0xf1b8f45fa01df12f,0xccc1159f91f1d21d,0x1df581df2af95f1c,0x2b1df17a1df6e189,0x11800df111800df1,0xcc1dc1df1136fbaf,0xcc1]) n27_cfg n27_l8 n27_len8 rfl (by decide +kernel)
def n27_d9 : List (List Nat) := n27_d9_0
theorem n27_l9 : LevelN true n27_T 9 n27_d9 := n27_l9_0
def n27_x9 := toC16 n27_d9
set_option maxHeartbeats 0 in
theorem n27_len9 : 29 = n27_d9.length := by decide +kernel
def n27_d10_0 := Packed.states xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l10_0 : LevelN true n27_T 10 n27_d10_0 := levelStep_fast (nl := 29) (nx := n27_x9) (decHints n27_P 64 [0x38d323fd340f32d3,0x350f3e1f633d739d,0xf212f02ff1f2e0f,0x77601f22fc3ff0f6,0x21f242ffc11f32f6,0x70f256f2627200f2,0x76f31f80f10f6776,0x7676]) n27_cfg n27_l9 n27_len9 rfl (by decide +kernel)
def n27_d10 : List (List Nat) := n27_d10_0
theorem n27_l10 : LevelN true n27_T 10 n27_d10 := n27_l10_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 11 := lowSearch n27_B n27_l10 (by decide +kernel)

def raw : Nat := 18388477868711127208
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n27_T) (V := 13) (p0 := 32) (p1 := 33) (p2 := 37) (p3 := 39)
    (by decide +kernel) (by decide +kernel) n27_B n27_L h hlt

end PEqualNP.Outside.V_meta_128713__k13

theorem PEqualNP.Outside.V_meta_128713__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388477868711127208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388477868711127208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128713__k13.upper, PEqualNP.Outside.V_meta_128713__k13.lower⟩
