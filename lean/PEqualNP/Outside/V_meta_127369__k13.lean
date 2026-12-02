import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127369__k13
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 14757395258967641292
def w2 := 17361641481138401520
def w3 := 14178673876263027908
def w4 := 11719107999768421026
def w5 := 11574427654092267680
def w6 := 723401728380766730
def w7 := 13889313184910721216
def w8 := 868082074056920076
def w9 := 16204198715729174752
def w10 := 15914838024376868060
def w11 := 17216961135462248174
def w12 := 2459565876494606882
def w13 := 5787213827046133840
def w14 := 12731870419501494448
def w15 := 16927600444109941482
def w16 := 4919131752989213764
def w17 := 3472328296227680304
def w18 := 3617008641903833650
def w19 := 6076574518398440532
def w20 := 18085043209519168250
def w21 := 18229723555195321596
def w22 := 8102099357864587376
def w23 := 5497853135693827148
def w24 := 9838263505978427528
def w25 := 12943542831852598176
def w26 := 18374966859414961920
def w27 := 8309268101867795280
def w28 := 3674993371882992384
def w29 := 17294086455919964160
def w30 := 1080880403494997760
def w31 := 18158790778715962368
def w32 := 14916149568230969088
def w33 := 13902824189954408688
def w34 := 18216212550151634124
def w35 := 14973571339666640844
def w36 := 14902075604643794638
def w37 := 12587190073825341102
def w38 := 17940362863843014904
def w39 := 17153909778591706638
def w40 := 17149969068787297792
def w41 := 66992066674950382
def w42 := 67555025218437360
def w43 := 18422818335611355050
def w44 := 6124988953138320640
def w45 := 18432388630850633676
def w46 := 3684563667122271010
def w47 := 12249977906276641280
def w48 := 47851476196393130
def w49 := 10342674360942759816
def w50 := 5711777382218878788
def w51 := 14699973487531969536
def w52 := 17510262536618963712
def w53 := 18226345803934399728
def w54 := 17577817561837401072
def w55 := 13892690936171643084
def w56 := 18441958926089912302
def w57 := 6144129543616877892
def w58 := 11574532107696930720
def w59 := 18446639212082995360
def w60 := 6629399808102652928
def w61 := 6655295901103053916
def w62 := 18446462603027742720
def w63 := 5476481601762254592
def w64 := 12948869965690413216
def w65 := 280375465148160
def w66 := 6872299862518354000
def w67 := 3689345503322124336
def w68 := 14974412466062085324
def w69 := 1085366410937368320
def w70 := 5497874026414759756
def w71 := 1085099281151364108
def w72 := 8319081243147980880
def w73 := 18229446478265057532
def w74 := 18446687779573189836
def w75 := 17578658688232845552
def w76 := 17361377598347673840
def w77 := 14757451334060670924
def w78 := 14757170958595522764
def w79 := 14974468541155114956
def w80 := 14974188165689966796
def w81 := 104453604663040
def w82 := 11529495424217972480
def w83 := 6872211557990727680
def w84 := 14700029562624999168
def w85 := 3689292520605548544
def w86 := 18446727516610621680
def w87 := 1085086035472220160
def w88 := 13889382454143287232
def w89 := 12153149036796881064
def w90 := 868349255382531852
def w91 := 3472555895134682928
def w92 := 17361657973812822000
def w93 := 9838300889373780616
def w94 := 11574438649208548000
def w95 := 3472331594762564400
def w96 := 18229670778637176060
def w97 := 6845575888801652480
def w98 := 14757170082422194176
def w99 := 225176545447116
def w100 := 6125175870115086080
def w101 := 18229710309516177648
def w102 := 3675217672255110912
def w103 := 17361654726817545468
def w104 := 18229670572478745804
def w105 := 1081144286285725440
def w106 := 14757448241684217084
def w107 := 11574438692158220970
def w108 := 12297641735351828480
def w109 := 17361376567555522560
def w110 := 264913582878960
def w111 := 70932776479359228
def w112 := 1084258154755919628
def w113 := 57421771435671756
def w114 := 18442521884633399280
def w115 := 18429010879589711808
def w116 := 17348130476094714048
def w117 := 17506321826814554866
def w118 := 15046755950319947984
def w119 := 17651002172490708212
def w120 := 17072280789786094828
def w121 := 14468034567615334600
def w122 := 3038287259199220266
def w123 := 2497847057451721386
def w124 := 14719114078010526788
def w125 := 14142644529479861316
def w126 := 2461817710668554794
def w127 := 4957412933946328268
def w128 := 12259548201515919906
def w129 := 768438411859724970
def w130 := 922126094231669964
def w131 := 12295014589755599520
def w132 := 14754017507706719424
def w133 := 71776849222369450
def w134 := 1152651755159227050
def w135 := 18446650250148948650
def w136 := 281406257299440
def w137 := 18446479095702163200
def w138 := 17365775344212091050
def w139 := 1148435428713435120
def w140 := 18446742978492890880
def w141 := 18446655747707088810
def w142 := 18446726485818470400
def w143 := 18446744009285042160
def w144 := 18446463633819894000
def w145 := 1030792151280
def w146 := 71777149870080240
def w147 := 18374967890207113200
def w148 := 17361640450346250240
def w149 := 1085102528146640640
def w150 := 11863788345444574372
def w151 := 12538212680541974016
def w152 := 11592442327483850976
def w153 := 12269118496755198532
def w154 := 6147507294877799760
def w155 := 18394107449893519172
def w156 := 18086169126606142206
def w157 := 18423944252698329006
def w158 := 913681716079365294
def w159 := 778571665642490574
def w160 := 48977393283367086
def w161 := 724527645467740686
def w162 := 12316969972951591662
def w163 := 18443647801720373236
def w164 := 68680942305411316
def w165 := 1082006320581971716
def w166 := 70369817935872250
def w167 := 18378344610675883788
def w168 := 1083695196212432650
def w169 := 17365019232399323388
def w170 := 6126114870225294596
def w171 := 5788339744133107796
def w172 := 289360691352306692
def w173 := 18445336677350834170
def w174 := 18377781652132396810
def w175 := 2814792717434890
def w176 := 19140590478557252
def w177 := 17364456273855836410
def w178 := 3377751260921868
def w179 := 6148914326164296960
def w180 := 5787213483448750080
def w181 := 18422537230001766400
def w182 := 23925373025976320
def w183 := 12659529495044140800
def w184 := 4919056986198507588
def w185 := 12297922840961417130
def w186 := 24206478635564970
def w187 := 281105609588650
def w188 := 17361641137541017760
def w189 := 17316604454062059520
def w190 := 18398892232440938240
def w191 := 18085042865921784490
def w192 := 71776119077928960
def w193 := 18422724877122972330
def w194 := 18446743708637331370
def w195 := 18397292786619535440
def w196 := 12321754755499010730
def w197 := 14757170374479970372
def w198 := 17361464528485765120
def w199 := 18446556061516125440
def w200 := 19215357269263428
def w201 := 22606302669721680
def w202 := 18374686483949813760
def w203 := 93458488382720
def w204 := 6148820867675914240
def w205 := 18384537154654240546
def w206 := 12252792698994076170
def w207 := 15924971278159633664
def w208 := 18420003542893920160
def w209 := 5832250510525092080
def w210 := 17316604797659443280
def w211 := 9982943851654580874
def w212 := 18388477864458649392
def w213 := 12288259087233755784
def w214 := 12297642422546596000
def w215 := 6148821211273298000
def w216 := 18085032171453214960
def w217 := 17361652519204354810
def w218 := 18446473641093696010
def w219 := 17723071912712929280
def w220 := 17654379923751630080
def w221 := 790956753599204090
def w222 := 723666641963645690
def w223 := 18446479138651836170
def w224 := 18422801799987261600
def w225 := 18379095568527895050
def w226 := 1085097073538173450
def w227 := 67741985144875770
def w228 := 187647121205930
def w229 := 18446650593746332410
def w230 := 186959926438410
def w231 := 723578337436019370
def w232 := 18377782339327164330
def w233 := 275951648832250
def w234 := 18446550907555369040
def w235 := 17723336826295808240
def w236 := 11574515958619894000
def w237 := 11577242446809702570
def w238 := 12297818344407081120
def w239 := 6148909172203540560
def w240 := 12297652773417781770
def w241 := 17294102948594384640
def w242 := 48038393173158570
def w243 := 18422817605466914560
def w244 := 18398611856975790080
def w245 := 6149008514797120170
def w246 := 18446463333172183210
def w247 := 18374967589559402410
def w248 := 18442240478376165360
def w249 := 18442417087431376880
def w250 := 11574532515718799520
def w251 := 6868094230541131600
def w252 := 18379188984066604800
def w253 := 18446744069414584320
def w254 := 6867989433339109200
def w255 := 18442240478376099840
def w256 := 18446744009284976640
def w257 := 18446649520004508160
def w258 := 11577347265486561450
def w259 := 18446650207199275680
def w260 := 11529496519434608640
def w261 := 281470681743360
def w262 := 11601168120483389680
def w263 := 6849798013453295360
def w264 := 104861626531840
def w265 := 17365863605790044400
def w266 := 71776806272696480
def w267 := 18442417087431352480
def w268 := 18442521880339415040
def w269 := 12297904441321516782
def w270 := 6872316011595390720
def w271 := 6868094228942028800
def w272 := 6872316355192774480
def w273 := 4222124651642880
def w274 := 11578649778743910560
def w275 := 12659530182238908320
def w276 := 5476461037458836556
def w277 := 11601167776886005920
def w278 := 6845576295229685760
def w279 := 18397204482091974480
def w280 := 18397204482091909120
def w281 := 18397485201154441040
def w282 := 280719062531920
def w283 := 18397485196870942720
def w284 := 18446743322090209280
def w285 := 5836472635176734960
def w286 := 12614493498759950080
def w287 := 5836471947981967440
def w288 := 18446743322090274640
def w289 := 12250053549240676044
def w290 := 6196760605450260720
def w291 := 6196766103008400880
def w292 := 12254200030928284160
def w293 := 12321755056146721520
def w294 := 4665804858006193356
def w295 := 12614488001201809920
def w296 := 1080968708022624080
def w297 := 17361553176610775200
def w298 := 18442428082547632800
def w299 := 1080968729245777920
def w300 := 18374967220208926720
def w301 := 18442334280461866320
def w302 := 6151729419529442640
def w303 := 18446556405113509200
def w304 := 4503530908942320
def w305 := 12294826985584110240
def w306 := 6147413492792055120
def w307 := 1085350949055099120
def w308 := 18374950366740541440
def w309 := 6124999948254600960
def w310 := 18398892576038322000
def w311 := 724809103264647690
def w312 := 17723342323853948400
def w313 := 5787214514240901360
def w314 := 11574427997689651440
def w315 := 49258851080274090
def w316 := 18446537661876225092
def w317 := 17650807902529930308
def w318 := 18442520853841248000
def w319 := 5714861512335508548
def w320 := 18393901841219077188
def w321 := 18442505391958978800
def w322 := 4971767573646361668
def w323 := 11529390970613309440
def w324 := 6872316418017198080
def w325 := 83889301245004
def w326 := 11574532513023918080
def w327 := 11574511543393512684
def w328 := 18374967933156786170
def w329 := 18085042135777344000
def w330 := 723618074473451214
def w331 := 17723341293061797120
def w332 := 49258120935833600
def w333 := 71776462675312720
def w334 := 12659513689564487840
def w335 := 5787406241581039440
def w336 := 6196671613727866880
def w337 := 18082228416801733360
def w338 := 75642964034764
def w339 := 1085097030588500480
def w340 := 6196765072216249600
def w341 := 17339123139398922400
def w342 := 17361658016762494970
def w343 := 6147694899049332720
def w344 := 4222167601315850
def w345 := 17365863648739717370
def w346 := 17361464872083148880
def w347 := 18374779942438196480
def w348 := 18443929259517280240
def w349 := 1082287778378878720
def w350 := 12295108391841366000
def w351 := 6869413300897386240
def w352 := 18374702976624234240
def w353 := 12297642465496268970
def w354 := 1152641060690657520
def w355 := 18379172491392184320
def w356 := 1152656522572926720
def w357 := 17365862574997893120
def w358 := 1081145317077876720
def w359 := 18442256971050520320
def w360 := 12659524727630441130
def w361 := 67835400683585520
def w362 := 18442241509168251120
def w363 := 12299236757356915370
def w364 := 12321755099096394490
def w365 := 12249977949226314250
def w366 := 18374967885928857600
def w367 := 5497844305241064516
def w368 := 12252792656044403200
def w369 := 6126396328022201600
def w370 := 6147501797319659600
def w371 := 18085043166569495280
def w372 := 12297828652328593920
def w373 := 12659530225188581290
def w374 := 11574427697041940650
def w375 := 5787219324604274000
def w376 := 17361657969770496000
def w377 := 11577242403860029600
def w378 := 5788621201930014800
def w379 := 5787390436101386480
def w380 := 263882790727680
def w381 := 1152640029898506240
def w382 := 67818908009165040
def w383 := 17294087486712115440
def s0_T := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w3],[w4,w1]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w0,w1],[w6,w0,w1],[w0,w7,w1],[w8,w0,w1]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w9],[w10,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w11,w2],[w12,w1,w2],[w5,w1,w2],[w13,w1,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w0,w14],[w15,w2]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w11,w2],[w16,w0,w2],[w0,w7,w2],[w17,w0,w2]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w11,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w11,w2],[w1,w11,w2],[w11,w2],[w12,w1,w2],[w16,w0,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 10995706271387654296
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
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w18,w0],[w19,w1]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w1,w20],[w13,w0,w1],[w0,w1,w21],[w17,w0,w1]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 3327647950551526958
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
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T := 11140386617063807642
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,128]
def s7_QM : List Nat := [1,4,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[w17,w0]]
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w7,w2],[w0,w1,w21],[w17,w0,w1],[w17,w0,w2],[w17,w0]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T := 13599952493558414524
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w22,w1],[w23,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w24,w1,w2],[w16,w1,w2],[w5,w1,w2],[w13,w1,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T := 9404222468949967490
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,128]
def s9_QM : List Nat := [1,4,8,16,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w6,w24],[w12,w5]]
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w24,w0,w2],[w12,w0,w2],[w5,w0,w1],[w6,w0,w1]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [272]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T := 9501614296973214684
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13107,4,[3,0,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (52275,4,[2,0,1],false) := mkEqSlice (src := 1) (dst := 3) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(13107,4,[3,0,2],false),(21845,4,[1,2,3],false),(61680,3,[3,0,1],true),(65280,4,[1,2,0],true),(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(52275,4,[2,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1)]),(0,[(3,1,2)]),(2,[]),(1,[(3,0,1)]),(3,[(3,2,1)]),(4,[]),(4,[(0,1,2)]),(4,[(3,1,2)]),(1,[]),(3,[(0,2,1)]),(0,[]),(5,[]),(6,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,6,7,8,9,15],[0,1,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,64,128,256,512,32768]
def s10_QM : List Nat := [1,2,32,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 15 15 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,6,0,1,5,9,2,4,8,7,11,15,16,14,17,18],[19,20,21,12,10,22,23,24,25,28,29,13,26,27,30,31],[32]]
def s10_d_3 : List (List Nat) := [[w25,w1,w2,w26],[w27,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w5,w1,w21,w26],[w17,w5,w1,w2,w26],[w17,w5,w1,w26],[w28,w5,w1,w2,w26],[w5,w1,w29,w2,w26],[w17,w13,w1,w2,w26],[w28,w13,w1,w2,w26],[w13,w1,w29,w2,w26],[w13,w1,w29,w26],[w30,w13,w1,w26],[w0,w1,w29,w21,w26],[w0,w1,w2,w31,w26],[w0,w1,w32,w2,w26],[w17,w0,w1,w29,w26],[w30,w17,w0,w1,w26],[w0,w33,w1,w2,w26],[w0,w1,w2,w34,w26],[w0,w1,w35,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 43 [8246661701726069554,10679328846431662263,87584076508201184]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 18 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w5,w1,w2,w26],[w13,w1,w2,w26],[w0,w1,w2,w21,w26],[w17,w0,w1,w2,w26],[w28,w0,w1,w2,w26],[w0,w1,w29,w2,w26],[w30,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 18) (nx := s10_x_4) (decHints s10_P 172 [12692642750170997586,12707833416011946784,7008750070339081737,291531899095378784,1370504973208576971,126341728809648656,3189827414233518852,18152604932462850487,39200145238003907,1374515164581929532,15819778534859839835,4788391407273195,576508091466891859,4458439280843]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 7 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 7) (nx := s10_x_5) (decHints s10_P 26 [1519150226595976469,3128695120607290298,31531]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T := 11429747308416114334
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,7],[0,5,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,128]
def s11_QM : List Nat := [1,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,0,1,5,8,3,4,6,7,9,10,11]]
def s11_d_1 : List (List Nat) := [[w22,w11],[w13,w36],[w17,w37]]
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 3 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w0,w1,w38],[w22,w0,w1],[w24,w11,w2],[w0,w36,w2],[w0,w3,w2],[w6,w13,w1],[w37,w1,w2],[w4,w1,w2],[w8,w17,w0]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 3) (nx := s11_x_1) (decHints s11_P 6 [8721]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 9 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w24,w0,w1,w2],[w0,w1,w11,w2],[w12,w0,w1,w2],[w16,w0,w1,w2],[w5,w0,w1,w2],[w0,w1,w2,w20],[w6,w0,w1,w2],[w13,w0,w1,w2],[w0,w7,w1,w2],[w0,w1,w2,w21],[w8,w0,w1,w2],[w17,w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 9) (nx := s11_x_2) (decHints s11_P 12 [75347473530913]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 12 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 12) (nx := s11_x_3) (decHints s11_P 12 [205147086409761]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T := 11088031472519518688
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (61680,5,[0,1,3],false) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(61680,5,[0,1,3],false),(3855,4,[3,0,1],false),(13107,4,[2,3,0],false),(21845,4,[2,3,1],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(2,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(2,[(2,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,8,11,12,15],[0,1,2,3,4,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,256,2048,4096,32768]
def s12_QM : List Nat := [1,2,4,8,16,512,1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 15 15 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1,4,5,6,15,17,18,19,20,14,16,21,7],[8,9,10,11,12,13]]
def s12_d_3 : List (List Nat) := [[w0,w1,w39,w26]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w1,w40,w2,w26],[w41,w0,w1,w2,w26],[w42,w0,w1,w11,w26],[w42,w0,w1,w26,w43],[w42,w44,w0,w1,w26],[w42,w0,w1,w26,w45],[w42,w28,w0,w1,w26]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 13 [411154072444543280]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 7 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w11,w2,w26],[w0,w1,w2,w26,w43],[w44,w0,w1,w2,w26],[w0,w1,w2,w26,w45],[w28,w0,w1,w2,w26],[w42,w0,w1,w26]]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 7) (nx := s12_x_4) (decHints s12_P 125 [3694378946987630817,1020183249838866496,2450806572332618788,2464384753044050212,1451331756983730724,2382457188711208206,5842071475962597956,16167416589234541841,1948681666064771168,59]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 6 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 6) (nx := s12_x_5) (decHints s12_P 20 [1288172615191499377,186518041]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T := 11072268633301883304
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(13107,4,[2,3,0],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(3,1,3)]),(1,[]),(0,[]),(2,[]),(0,[(1,0,2)]),(0,[(3,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,8,11,12,15],[0,1,2,4,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,256,2048,4096,32768]
def s13_QM : List Nat := [1,2,4,16,64,512,1024,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s13_d_3 : List (List Nat) := [[w46,w0,w2,w26]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [4]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w47,w0,w1,w2,w26],[w0,w1,w2,w26,w43],[w48,w0,w1,w2,w26],[w44,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 12 [107752678830368]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 19 [2513176212264845793,35521505]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T := 12162156373492672712
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T := 9494858794451370948
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (52428,3,[3,0,2],true) := mkSlice (w := 2) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (61455,4,[1,0,2],false) := mkEqSlice (src := 2) (dst := 3) s15_B s9_B s9_L (by decide +kernel)
def s15_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(65280,4,[1,2,0],true),(3855,4,[3,0,1],false),(52428,3,[3,0,2],true),(50115,4,[0,1,3],false),(61455,4,[1,0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(4,[]),(2,[(0,2,0)]),(3,[(3,1,2)]),(2,[(3,2,0)]),(0,[(1,0,1)]),(5,[]),(1,[(3,0,2)]),(6,[]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,6,7,8,9,15],[0,1,3,4,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,64,128,256,512,32768]
def s15_QM : List Nat := [1,2,8,16,32,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 15 15 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,5,3,15,16,4,17,7,18,19,20,10,6,8],[21,23,25,12,9,22,24,26,11,27,13,14]]
def s15_d_3 : List (List Nat) := [[w49,w1,w2,w26],[w50,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w8,w24,w1,w2,w26],[w24,w51,w1,w2,w26],[w30,w24,w1,w2,w26],[w8,w16,w1,w2,w26],[w16,w51,w1,w2,w26],[w30,w16,w1,w2,w26],[w0,w1,w2,w31,w26],[w0,w1,w2,w52,w26],[w8,w30,w0,w1,w26],[w0,w1,w2,w53,w26],[w30,w0,w51,w1,w2],[w0,w1,w2,w54,w26],[w0,w55,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [272766469]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 13 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w24,w1,w2,w26],[w16,w1,w2,w26],[w0,w1,w2,w21,w26],[w8,w0,w1,w2,w26],[w0,w51,w1,w2,w26],[w28,w0,w1,w2,w26],[w30,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 13) (nx := s15_x_4) (decHints s15_P 142 [8303290215057719552,809022296678238011,699240035701568691,6571284244393427203,12836020024465490722,13119003766517090906,12840292726309863968,4885070926071075591,16252084651994264355,9386115920577956016,2605251793871942683,14]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 7 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 7) (nx := s15_x_5) (decHints s15_P 26 [9516123673814171984,1603243027336010]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T := 16782920098433788136
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,128]
def s16_QM : List Nat := [1,2,4,16]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 11090283306693466600
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (61680,5,[0,1,3],false) := mkSlice (w := 4) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (255,4,[0,1,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(61680,5,[0,1,3],false),(21845,4,[2,3,1],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(13107,4,[2,3,0],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,0)]),(2,[]),(1,[(2,0,1)]),(3,[]),(2,[(1,0,2)]),(2,[(1,1,2)]),(1,[]),(4,[]),(0,[(1,0,1)]),(4,[(2,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,6,7,8,11,12,15],[0,1,2,4,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64,128,256,2048,4096,32768]
def s17_QM : List Nat := [1,2,4,16,512,1024,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 11 11 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,0,2,1,8,3,11,7,12,14,13,6,5,9,15,17],[19,16,18,10]]
def s17_d_3 : List (List Nat) := [[w42,w0,w1,w56],[w0,w1,w39,w26],[w42,w46,w0,w1],[w42,w57,w0,w1]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [17]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w0,w1,w9,w11,w26],[w0,w1,w2,w26,w56],[w41,w0,w1,w2,w26],[w42,w0,w1,w11,w26],[w0,w1,w2,w43,w45],[w46,w0,w1,w2,w26],[w42,w0,w1,w43],[w57,w0,w1,w2,w26],[w42,w0,w1,w45]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 31 [1991442435810600467,10813436324755820821,0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 9 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w1,w11,w2,w26],[w0,w1,w2,w26,w43],[w0,w1,w2,w26,w45],[w42,w0,w1,w26]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 82 [1346895573037627251,12745239967551881249,1318149171474367491,288365857409282834,6783548180604652334,2163217683206197473,57435]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 4 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 4) (nx := s17_x_5) (decHints s17_P 20 [11537677402983450471,26337540]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T := 9476660485438037120
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (286331153,4,[3,4,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (61680,3,[1,3,0],false) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (84215045,4,[3,4,1],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (16711680,4,[1,2,0],true) := mkSlice (w := 16) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (4278255360,7,[0,1,2,4],false) := mkSlice (w := 8) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (855651072,4,[4,0,2],false) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (2863289685,7,[1,2,3,0],false) := mkEqSlice (src := 0) (dst := 4) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (65535,5,[1,3,2,0],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (4027576335,7,[0,2,1,4],false) := mkEqSlice (src := 2) (dst := 3) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(286331153,4,[3,4,2],false),(61680,3,[1,3,0],false),(84215045,4,[3,4,1],false),(16711680,4,[1,2,0],true),(11141290,4,[1,2,4],false),(1426085120,4,[1,2,4],false),(4278255360,7,[0,1,2,4],false),(855651072,4,[4,0,2],false),(2863289685,7,[1,2,3,0],false),(2863311530,6,[1,2,3,4],false),(65535,5,[1,3,2,0],false),(4027576335,7,[0,2,1,4],false),(2576980377,7,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1)]),(0,[(3,0,2)]),(0,[(0,2,0)]),(0,[(1,0,1)]),(1,[]),(2,[(2,0,1)]),(3,[(3,2,1)]),(4,[(1,0,2),(3,1,3)]),(4,[(3,0,2)]),(3,[(3,2,1),(2,0,3)]),(4,[]),(5,[]),(3,[(0,2,1)]),(2,[]),(6,[(0,0,2),(1,1,2),(3,4,5)]),(6,[(0,0,2),(3,1,2)]),(6,[(0,0,2),(3,1,3),(1,5,4)]),(0,[]),(7,[(0,1,2)]),(8,[(2,2,3)]),(9,[(1,0,3),(3,1,4)]),(9,[(1,0,3),(2,2,3)]),(9,[(3,0,3)]),(4,[(3,1,2)]),(6,[(1,1,2),(0,3,4)]),(6,[(3,2,3),(1,4,1)]),(3,[]),(7,[]),(3,[(0,2,0)]),(10,[]),(8,[(3,1,3)]),(11,[(0,0,1)]),(6,[(0,0,2),(1,1,2)]),(6,[(0,0,2),(3,1,3)]),(6,[(0,0,2),(3,2,3)]),(6,[(0,0,2)]),(6,[(3,0,2)]),(9,[(0,0,3)]),(9,[(1,0,3)]),(9,[(2,0,3)]),(6,[(1,1,2),(0,0,4)]),(9,[(1,0,1)]),(6,[(1,1,2),(3,0,4)]),(2,[(0,2,0)]),(12,[(2,2,3)]),(8,[(3,0,1)]),(6,[(3,1,3),(1,4,2)]),(6,[(3,1,3)]),(9,[(1,1,3),(2,2,3)]),(6,[(0,2,3)]),(9,[]),(8,[]),(12,[]),(6,[(1,1,2)]),(11,[]),(6,[(3,1,2)]),(9,[(1,1,3)]),(9,[(3,1,3)]),(6,[(3,2,3)]),(6,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[7,10,11,12,14,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,8,9,13,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,1024,2048,4096,16384,32768,65536,131072,8388608,16777216,33554432,2147483648]
def s18_QM : List Nat := [1,2,4,8,16,32,64,256,512,8192,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 60 60 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[4,0,5,11,13,10,6,17,26,29,8,12,35,50,3,2],[27,15,18,25,36,23,71,22,14,21,72,74,75,76,77,78],[60,67,19,70,73,24,80,59,61,65,66,68,69,79,38,53],[62,63,81,82,85,91,7,64,20,30,32,83,84,87,88,89],[93,41,94,95,98,101,102,104,106,47,110,31,86,90,43,96],[97,44,100,103,107,108,109,111,49,112,113,114,115,51,52,54],[55,56,57,1,9,16,37,39,92,42,99,105,48,116,117,118],[28,33,34,40,45,46,58]]
def s18_d_4 : List (List Nat) := [[w58,w1,w2,w59],[w60,w61,w1,w2,w62],[w61,w10,w21,w26,w62],[w60,w61,w1,w21,w62],[w63,w64,w1,w2,w62],[w65,w64,w1,w2],[w65,w66,w1,w2],[w65,w67,w5,w1,w2],[w65,w5,w1,w68,w2],[w65,w69,w5,w1,w2],[w65,w70,w1,w2,w62],[w65,w71,w13,w1],[w65,w72,w1,w2],[w65,w67,w13,w1,w2],[w65,w13,w1,w68,w2],[w0,w1,w2,w73,w74],[w65,w71,w17,w0,w1],[w65,w17,w0,w1,w75],[w65,w0,w1,w76,w75],[w65,w0,w77,w68,w2],[w65,w0,w78,w68,w2],[w65,w0,w1,w79,w2],[w65,w0,w1,w80,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 23 [2309805311084655329,12191138701476126944,224]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 23 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w58,w0,w1,w2,w62],[w81,w5,w1,w2,w62],[w65,w5,w1,w2,w59],[w81,w5,w1,w2,w59],[w82,w5,w1,w2,w62],[w65,w83,w5,w1,w2],[w83,w82,w5,w1,w2],[w61,w1,w2,w26,w62],[w61,w1,w21,w26,w62],[w5,w1,w31,w21,w62],[w65,w5,w1,w21,w62],[w65,w17,w5,w1,w62],[w65,w5,w1,w2,w74],[w64,w1,w2,w26,w62],[w5,w84,w1,w2,w62],[w65,w85,w5,w1,w2],[w66,w1,w2,w26,w62],[w67,w5,w1,w2,w26,w62],[w65,w5,w1,w2,w86],[w5,w1,w68,w2,w26,w62],[w65,w87,w5,w1,w2],[w65,w5,w58,w1,w2,w62],[w5,w58,w1,w2,w62],[w65,w5,w1,w77,w2,w62],[w71,w13,w1,w26,w62],[w65,w13,w1,w2,w74],[w72,w1,w2,w26,w62],[w65,w85,w13,w1,w2],[w67,w13,w1,w2,w26,w62],[w65,w13,w1,w2,w86],[w13,w1,w68,w2,w26,w62],[w65,w87,w13,w1,w2],[w65,w0,w88,w1,w2,w62],[w89,w1,w2,w31,w62],[w65,w0,w1,w2,w21,w74],[w65,w0,w1,w76,w21,w62],[w65,w0,w1,w2,w73,w62],[w0,w1,w2,w73,w62],[w65,w4,w1,w2,w62],[w65,w90,w0,w1,w2,w62],[w71,w17,w0,w1,w26,w62],[w65,w17,w0,w1,w2,w74],[w17,w0,w1,w75,w26,w62],[w17,w0,w84,w1,w2,w62],[w65,w17,w85,w0,w1,w2],[w65,w91,w0,w1,w2,w62],[w65,w17,w0,w1,w92,w62],[w65,w71,w0,w1,w2],[w65,w0,w1,w2,w75],[w65,w85,w0,w1,w76,w2],[w65,w67,w0,w1,w2],[w65,w0,w1,w68,w2],[w65,w87,w0,w1,w77,w2],[w65,w87,w0,w78,w1,w2],[w65,w93,w1,w77,w2,w62],[w0,w78,w1,w76,w2,w62],[w65,w94,w1,w2,w62],[w65,w95,w0,w1,w2,w62],[w65,w0,w1,w2,w96,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 23) (nx := s18_x_4) (decHints s18_P 493 [2462929489459655505,802271930891875605,16213278484266554817,1300999003421323265,63397089142497547,3958315867440097,1013310882580205825,4615553830019547408,5621859496352928480,589930873092058699,16213206305727320350,1157771910243684608,207553792348381474,17294129339236495150,1014349023602983074,4523305206889339,18158709273726554369,18159078984512596993,16285527323850489888,5908758857781092352,798580661028064163,13312959623497716060,16625889046687449392,6919218888448065203,18089303843144282043,12249897505858297866,558481667554057233,18167556127099838620,12784048222106607628,6980613168280505860,219199600656778858,1252002762308923664,581074033250447404,626247053296558396,6558578252765510958,13424110842891453152,14990731370677429895,3260044008534563778,4587972357274673277,16229654844481229109,106516799807744]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 59 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w65,w24,w0,w1,w2,w62],[w97,w0,w1,w2,w62],[w83,w0,w1,w2,w26],[w65,w5,w0,w1,w2,w62],[w97,w5,w1,w2,w62],[w5,w1,w2,w26,w62,w59],[w5,w1,w2,w26,w59],[w83,w5,w1,w2,w26,w62],[w83,w5,w1,w2,w26],[w5,w1,w2,w21,w26,w62],[w5,w1,w21,w26,w62],[w17,w5,w1,w26,w62],[w5,w1,w2,w26,w62,w74],[w85,w5,w1,w2,w26,w62],[w5,w1,w2,w26,w62,w86],[w87,w5,w1,w2,w26,w62],[w65,w5,w1,w2,w62],[w65,w6,w0,w1,w2,w62],[w13,w1,w2,w21,w26,w62],[w8,w13,w1,w2,w26,w62],[w13,w98,w1,w2,w26,w62],[w13,w1,w2,w26,w62,w74],[w99,w13,w1,w2,w26,w62],[w85,w13,w1,w2,w26,w62],[w13,w1,w2,w26,w62,w86],[w87,w13,w1,w2,w26,w62],[w65,w13,w1,w2,w62],[w100,w0,w1,w2,w62],[w65,w0,w7,w1,w2,w62],[w89,w1,w2,w21,w26,w62],[w19,w1,w2,w21,w26,w62],[w0,w1,w2,w21,w26,w62,w74],[w0,w1,w2,w31,w21,w62],[w65,w0,w1,w2,w21,w62],[w4,w1,w2,w26,w62],[w65,w8,w0,w1,w2,w62],[w17,w0,w1,w2,w26,w62,w74],[w17,w85,w0,w1,w2,w26,w62],[w65,w17,w0,w1,w2,w62],[w0,w1,w2,w101,w26,w62],[w102,w0,w1,w2,w62],[w71,w0,w1,w2,w26,w62],[w65,w0,w1,w2,w74],[w0,w1,w2,w103,w26,w62],[w0,w1,w2,w75,w26,w62],[w0,w84,w1,w2,w62],[w65,w85,w0,w1,w2],[w0,w1,w2,w104,w26,w62],[w105,w0,w1,w2,w62],[w67,w0,w1,w2,w26,w62],[w65,w0,w1,w2,w86],[w0,w1,w106,w2,w26,w62],[w107,w1,w2,w26,w62],[w0,w1,w68,w2,w26,w62],[w65,w87,w0,w1,w2],[w65,w0,w1,w77,w2,w62],[w65,w0,w78,w1,w2,w62],[w65,w0,w1,w2,w92,w62],[w65,w0,w1,w76,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 59) (nx := s18_x_5) (decHints s18_P 1963 [1301590954491319889,1302986019373677665,5915004570636984846,3553587708265981478,8169847764790891026,16145529119544787554,3549417267040289586,5837230477326483761,16229655107964331457,1165896846020055332,1216853836834346273,3548208905653002579,8364083028427960545,3977840321647809569,12774179886018335542,2316012059148097296,815401479736864304,3549723872700797916,1374760568871838483,3756198017891371795,3692389874385775902,17078515309622383872,13849416843941462017,230492892173357838,1382942722412650435,4764843740774015344,4630052329616752704,551121680863490,1213563148923363379,1217221045287065563,15974300850771292635,4760459828644232719,1243629299457868114,4905617654766715156,13483332469372163761,16650002919947986795,12817438191533428752,3530994112944886623,8147228330563600560,7201502163875401328,198228799781880256,381680849570762772,2162012394870595632,64180692769374259,9015010683374275392,2306429052956558733,98246953071939811,2283520428356665836,5865124601247302080,16213241245388706107,5117338283105444096,16184582485561057504,4746899770283420741,3387466630245122324,6197123734371832187,2747397246343317248,17726735902472275773,2793061068800386576,78745871295971840,5908742488092729462,14627786150303228000,4760034386518083531,220395421091102734,14127235679856297566,6920259243979448066,4468697013727150085,5775133570534920363,13052929620728702240,7626285218642679297,7645652033264951536,1177187734823986449,1301557979339883310,1420799289957998614,1801748131118715438,1514336955551325712,22790947621314576,319878737652146227,16352576439792492659,6584340984535846447,12907089994245604457,5405743440540146948,13019961430848615690,22632413079472836,10088382069938783263,72427721537290497,10439487835114770178,3545198434221830881,103918354038194433,3391369883689026050,1084827710447399279,1015844393557429785,10025023078466063888,4541882975682764583,13904714450866999081,2408136267031512050,2418470959356903442,2504276335166300603,1014728355684030209,7643980965928309264,1177187747713082641,1661845949537912622,3530921068703711606,16145411274312845489,9430651002573229520,7500331837885092336,17004235500396353640,17397671352522628785,8077522069308872864,2378148339666583809,16155256657910673425,1160537843296120854,11812943051004190216,11601486913367810544,3897021470866413077,12889326426390532182,45508850994516197,2233801397027609375,1301435846269929738,155965811409555216,11025199342004863518,7160758601929598626,171226946911511045,11619291496898895874,1324167374294876186,17361913255647448892,180715741988136578,342858452071253507,9367531755288137504,216492229149032576,387311002506514593,5913282253458309936,3540112088081969457,1023407968924774705,89511375526797577,17946434403146348064,18064689806965864897,696652767172733921,12333248974375850130,7061691297160768178,1901064602789142881,16210291820544980314,17911063066133471234,13047760545520095713,1756705189816249875,456536984996157697,2589592918667100686,9457295459493415440,1366157354577461984,1526193751574577664,156253257443972159,37959608969314]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 59 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w24,w0,w1,w2,w26,w62],[w5,w0,w1,w2,w26,w62],[w5,w1,w2,w26,w62],[w6,w0,w1,w2,w26,w62],[w13,w1,w2,w26,w62],[w108,w0,w1,w2,w26,w62],[w0,w7,w1,w2,w26,w62],[w0,w1,w2,w21,w26,w62],[w8,w0,w1,w2,w26,w62],[w17,w0,w1,w2,w26,w62],[w0,w98,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w74],[w99,w0,w1,w2,w26,w62],[w85,w0,w1,w2,w26,w62],[w0,w1,w109,w2,w26,w62],[w0,w1,w2,w26,w62,w86],[w110,w0,w1,w2,w26,w62],[w87,w0,w1,w2,w26,w62],[w65,w0,w1,w2,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 59) (nx := s18_x_6) (decHints s18_P 1399 [5855296625900327729,5878096378186772787,5860049672694207255,3540977477819217171,3837702753274130769,8156424856268921939,14210318191509706066,6742138309419524893,4981847957120839985,1348037767995928875,8165361759327169363,7877698731897926257,3682593861844547379,13966803102960894925,11276933319414756472,12905940221652235060,1662692148752073137,3554801577356494611,1464321008311742848,1374760551444714773,4346875103047325461,1957731798333729616,13061235808333378277,11191462174389983673,17697909970794771540,1662698058123680529,3538437553361458179,2378795697255281973,2378270251774448916,3692390952127779121,2607044405996228757,4788474380270441505,4906746652130493716,8174439529910978377,6582990912215990850,13967711128647086863,229473519594139656,5387478479092642565,16460734979418031631,5147622813791136882,3477612148682842176,578722469225123244,8156305963424263177,8089616184780329653,8178661542606623053,1356727465599386000,8162570932407703319,6591930666554847601,4914080656394817371,4910404787480314445,2502668939950638120,8206724158619657252,5906261966966188916,5978164769960641090,5850546663630894383,1663823995407987425,5854804803808491280,10882701485017248631,9729771970269114625,3346342041813387184,7383221026451570171,4753458651940086648,9694295647627732870,11599098382849042536,7162243692672484998,8156389809308787557,1397545761106785303,1789925159080519011,1591766381237769751,9685105037398828903,5776809676258175078,868917655047959447,6450000962147124233,71125250135752767,2233909096020147383,12720548575395142517,941144636712893957,18665525520384578,10517101408229147202,10169077347244982388,3466421809220421760,9511637774556591428,17609905814770827328,452718480676930658,360903161007769222,6946950034724980099,290114906609448966,9693576573994928192,4900871883158778104,4810390044077609010,9513013236835041392,6945186426598343234,145910039979229698,37865016875040770,8134050220333554067,11003710612438053369,17358003465204466099,13014628874505614450,9511682696464042056,288301022056057739,3430405401157338120,3743938200720303360,6205773101938525173,6324620815447174253,1119585377461531407,214359754176264587]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 19 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 19) (nx := s18_x_7) (decHints s18_P 44 [15183285547049102172,13745744389623042742,14707926719800222450,14743936063043803931,14106050016547117851,1876041712060]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T := 434041037028460038
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4]
def s19_QM : List Nat := [1,8,16,32,64,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 63 2 6 64 65 4095 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3]]
def s19_d_1 : List (List Nat) := [[w20,w21],[w6,w8]]
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 2 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w1,w2,w20],[w6,w1,w2],[w0,w2,w21],[w8,w0,w2]]
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 2) (nx := s19_x_1) (decHints s19_P 4 [4112]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 4 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 4) (nx := s19_x_2) (decHints s19_P 4 [12816]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T := 481329554681366190
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(3855,4,[0,1,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false),(52428,3,[3,2,0],true)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,128,512,1024]
def s20_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,5,3,4,2,6,7]]
def s20_d_3 : List (List Nat) := [[w0,w1,w38,w26]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w24,w0,w1,w2,w26],[w16,w0,w1,w2,w26],[w47,w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 8 [856772866]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 16 [1432177765936817218,122910]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 157065433632866862
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (255,3,[0,1,2],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s21_B s19_B s19_L (by decide +kernel)
def s21_Z : List SliceD := [(43690,4,[1,2,3],true),(255,3,[0,1,2],false),(42405,4,[0,1,3],false),(3855,3,[0,1,3],false),(43605,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,512]
def s21_QM : List Nat := [1,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,5,6,3,7,8,9,10,2,4]]
def s21_d_2 : List (List Nat) := [[w111,w12,w2],[w112,w12,w26]]
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w12,w2,w21,w26],[w8,w12,w2,w26],[w12,w2,w26,w45],[w113,w12,w2,w26],[w111,w0,w1,w2],[w112,w0,w1,w26]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 4 [12850]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 6 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w12,w1,w2,w26],[w0,w1,w2,w21,w26],[w8,w0,w1,w2,w26],[w0,w1,w2,w26,w45],[w113,w0,w1,w2,w26],[w0,w1,w2,w26,w114]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 6) (nx := s21_x_3) (decHints s21_P 19 [595945228232634880,362]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 6 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 6) (nx := s21_x_4) (decHints s21_P 17 [1258215493800567264,328]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T := 193094780416033454
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,128,512]
def s22_QM : List Nat := [1,16,64,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T := 13175370529296110
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (2779096485,6,[1,0,3,4],false) := mkEqSlice (src := 0) (dst := 2) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (15728880,3,[0,1,4],false) := mkSlice (w := 4) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (3435934515,6,[0,1,2,3],false) := mkEqSlice (src := 1) (dst := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (2857740885,5,[1,0,2,4],false) := mkEqSlice (src := 0) (dst := 3) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(2863311530,5,[4,3,2,1],true),(2779096485,6,[1,0,3,4],false),(15728880,3,[0,1,4],false),(16711680,3,[0,1,2],false),(3435934515,6,[0,1,2,3],false),(2857740885,5,[1,0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(0,[(0,3,2)]),(2,[]),(3,[]),(4,[]),(0,[(3,3,2)]),(5,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,9,10,11,14,15,17,18,19,21],[0,4,8,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,16384,32768,131072,262144,524288,2097152]
def s23_QM : List Nat := [1,16,256,4096,8192,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 8 8 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,4,5,8,9,1,2,6,7,10,11,12,13]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w115,w62],[w0,w1,w116,w26,w62]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w12,w1,w2,w26,w62],[w0,w7,w1,w2,w26,w62],[w17,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w45,w62],[w113,w0,w1,w2,w26,w62],[w0,w1,w109,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 15 [10386168818589720800]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 6 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 6) (nx := s23_x_5) (decHints s23_P 27 [1948679925609284064,1301858236358664753,2]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T := 1736164148113840152
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16]
def s24_QM : List Nat := [1,2,4,32,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 63 2 6 64 65 4095 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s24_d_2 : List (List Nat) := [[w24,w11,w2],[w0,w1,w117],[w0,w1,w118],[w0,w1,w119],[w0,w14,w1],[w0,w120,w2],[w23,w0,w2],[w0,w121,w2],[w18,w0,w2],[w6,w13,w1],[w1,w15,w2],[w122,w1,w2],[w89,w1,w2],[w19,w1,w2],[w8,w17,w0]]
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 15 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w24,w0,w1,w2],[w0,w1,w11,w2],[w12,w0,w1,w2],[w16,w0,w1,w2],[w5,w0,w1,w2],[w0,w1,w2,w20],[w6,w0,w1,w2],[w13,w0,w1,w2],[w0,w7,w1,w2],[w0,w1,w2,w21],[w8,w0,w1,w2],[w17,w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 15) (nx := s24_x_2) (decHints s24_P 18 [12734510242861429248,28423090]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 12 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 12) (nx := s24_x_3) (decHints s24_P 12 [204618808509216]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T := 3378877178008841956
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3855,3,[3,1,0],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (43690,4,[2,3,1],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (61455,5,[0,2,1],false) := mkEqSlice (src := 2) (dst := 3) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (255,3,[2,1,0],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(3855,3,[3,1,0],false),(52428,4,[2,3,0],true),(43690,4,[2,3,1],false),(61455,5,[0,2,1],false),(61680,3,[0,1,3],false),(255,3,[2,1,0],false),(65280,3,[0,1,2],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,0)]),(2,[]),(3,[(2,0,1)]),(1,[(2,2,1)]),(2,[(0,2,0)]),(2,[(0,2,1)]),(3,[(2,2,1)]),(3,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(1,[]),(3,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,32,64,128,512,1024,2048,8192]
def s25_QM : List Nat := [1,2,8,16,256,4096,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 14 14 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,1,10,9,11,3,4,12,15,14,13,5,6,16,7],[8,17,18,19,21,24,20,22,23,25,28,32,26,27,29,30],[31,33,34,35,36,37]]
def s25_d_3 : List (List Nat) := [[w122,w3,w2,w26],[w123,w124,w2,w26],[w0,w125,w2,w26],[w126,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 4 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w23,w0,w1,w2,w26],[w8,w5,w0,w1,w26],[w0,w3,w1,w2,w26],[w0,w3,w2,w26],[w6,w0,w7,w1,w26],[w6,w0,w1,w29,w26],[w127,w0,w1,w2,w26],[w113,w47,w0,w1,w2],[w0,w124,w1,w2,w26],[w0,w124,w2,w26],[w48,w0,w51,w1,w2],[w48,w0,w1,w29,w2],[w122,w0,w1,w2,w26],[w122,w1,w2,w26],[w0,w7,w1,w26,w114],[w4,w0,w1,w2,w26],[w123,w0,w1,w2,w26],[w123,w1,w2,w26],[w0,w51,w1,w2,w114],[w128,w0,w1,w2,w26],[w129,w0,w1,w2,w26],[w130,w0,w1,w2,w26],[w131,w0,w1,w2,w26],[w0,w132,w1,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 4) (nx := s25_x_3) (decHints s25_P 31 [7427158058944602656,12948422286071439899,7017908]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 24 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w24,w0,w1,w2,w26],[w5,w0,w1,w2,w26],[w6,w0,w1,w2,w26],[w47,w0,w1,w2,w26],[w48,w0,w1,w2,w26],[w0,w7,w1,w2,w26],[w8,w0,w1,w2,w26],[w0,w51,w1,w2,w26],[w113,w0,w1,w2,w26],[w0,w1,w29,w2,w26],[w0,w1,w2,w26,w114]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 24) (nx := s25_x_4) (decHints s25_P 229 [1306383997584019746,2162062420038656016,7726842712938273545,13004989517767398929,2166341422161269608,5945407999705723667,1014278452829805515,198189238925047211,2523438576682670875,7070655542771822816,1374525050098848581,376810516826669900,13913080234469367908,3612829947661648694,2372051957436187829,4727653756888539276,806184099412463537,3680]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 11 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 11) (nx := s25_x_5) (decHints s25_P 24 [12788840517305178138,13456114445981367176,176]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T := 270783059417236418
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,64,128,256,512]
def s26_QM : List Nat := [1,4,8,16,32,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [53216]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 4486187830997034
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (43690,4,[1,3,2],true) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(286331153,5,[2,3,4],false),(3435973836,6,[0,2,3,4],false),(43690,4,[1,3,2],true),(3342387,3,[0,4,2],false)]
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
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(2,[]),(0,[(2,0,2)]),(1,[(1,0,3),(2,1,3)]),(0,[(3,1,2)]),(1,[(1,0,3),(3,2,4)]),(1,[(0,1,2),(1,1,2)]),(0,[(2,0,1),(1,3,2)]),(1,[(2,1,2),(1,4,3)]),(0,[(3,0,1),(1,3,2)]),(1,[(3,1,2),(1,4,3)]),(3,[]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[]),(1,[(0,1,2)]),(0,[(0,0,1)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(0,[(2,0,1)]),(1,[(3,1,2)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,12,13,14,15,16,17,18,19],[0,2,4,6,7,8,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,4096,8192,16384,32768,65536,131072,262144,524288]
def s27_QM : List Nat := [1,4,16,64,128,256,512,1024,2048,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 32 32 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,0,13,1,2,11,17,32,4,42,20,22,34,36,33,35],[37,38,41,28,40,12,21,25,57,39,5,6,7,43,18,47],[50,23,26,27,29,31,44,45,46,51,52,53,56,60,8,9],[10,14,15,16,19,48,49,54,55,24,58,59,61,62,63,64],[30]]
def s27_d_3 : List (List Nat) := [[w110,w42,w133,w1]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w134,w1,w2,w26,w62],[w133,w1,w29,w2,w62],[w110,w1,w26,w114,w135],[w136,w1,w2,w26,w135],[w110,w42,w1,w26,w135],[w42,w133,w1,w2,w62],[w1,w2,w26,w137,w135],[w1,w2,w138,w26,w62],[w110,w133,w1,w2,w26],[w139,w0,w1,w2,w62],[w110,w0,w1,w114,w140],[w1,w2,w26,w137,w141]]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 2 [231]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 12 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w1,w2,w26,w43,w114,w62],[w42,w1,w2,w26,w43,w62],[w1,w29,w2,w26,w62,w135],[w1,w2,w26,w114,w62,w135],[w42,w1,w2,w26,w62,w135],[w30,w1,w2,w26,w62,w135],[w110,w1,w2,w26,w135],[w133,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w142],[w0,w1,w29,w2,w114,w62],[w42,w0,w1,w2,w114,w62],[w0,w1,w26,w114,w62,w86],[w110,w0,w1,w26,w114,w62],[w0,w1,w2,w114,w62,w140],[w65,w0,w1,w2,w114,w62],[w0,w1,w2,w26,w62,w143],[w136,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w144],[w145,w0,w1,w2,w26,w62],[w42,w30,w0,w1,w2,w62],[w42,w0,w1,w26,w62,w86],[w110,w42,w0,w1,w26,w62],[w0,w1,w2,w26,w62,w137],[w0,w1,w2,w26,w137],[w30,w0,w1,w2,w62,w140],[w110,w0,w1,w2,w26,w86],[w146,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w147,w62],[w110,w0,w1,w2,w26,w140],[w0,w1,w148,w2,w26,w62],[w149,w0,w1,w2,w26,w62],[w0,w1,w2,w92,w26,w62],[w0,w1,w76,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 134 [122744766566961937,16933652334086144331,12684665408109678520,1225009939111346865,12707815644945193996,10497916792476864009,3544716968272670985,5851771377500205179,2714362958373373221,1373756572887617794,13846756881137789]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 33 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w1,w2,w26,w43,w62],[w1,w2,w26,w62,w135],[w0,w1,w29,w2,w26,w62],[w0,w1,w2,w26,w114,w62],[w42,w0,w1,w2,w26,w62],[w30,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w86],[w110,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w140],[w65,w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 33) (nx := s27_x_5) (decHints s27_P 372 [1369435217755050849,6774042151137521971,1459522608570433761,1964717333042970950,16987022205531138891,2450275964760629473,2576675955455139099,2859831599852299202,13527424920330899726,1020390434880074977,780460689999969324,10529754179227553793,3101638329714392321,3371261779495226123,16366328577179848188,2512389705036861728,2480408990126096896,14631634563735020140,57276295695892736,70980312138718385,133718009832333531,1089872430730647568,30118380331279808,986303419508115656,12758135896232821456,14055744031070662680,1093532332198506809,1305483141560255681,17442758991663931872,2306438953110139440,35380866983183]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 10 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 10) (nx := s27_x_6) (decHints s27_P 52 [438820592516731233,3579289912125504257,5411978865785659820,556669606198008619]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T := 4485090715960753726
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32]
def s28_QM : List Nat := [1,64,128]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 7 5 3 8 4681 32767 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3]]
def s28_d_1 : List (List Nat) := [[w1,w117],[w36,w2]]
set_option maxHeartbeats 0 in
theorem s28_l_1 : LevelN true s28_T 1 s28_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 0) rfl rfl (by decide +kernel)
def s28_x_1 := toC16 s28_d_1
theorem s28_n_1 : 2 = s28_d_1.length := rfl
def s28_d_2 : List (List Nat) := [[w1,w11,w2],[w12,w1,w2],[w1,w2,w20],[w6,w1,w2]]
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 2) (nx := s28_x_1) (decHints s28_P 2 [16]) s28_cfg s28_l_1 s28_n_1 rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 4 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 4) (nx := s28_x_2) (decHints s28_P 4 [12816]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T := 1076939693690588914
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(43690,4,[2,3,1],true),(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,0),(2,3,1)]),(1,[(1,0,1),(0,3,2)]),(0,[(1,2,0)]),(1,[(1,0,1)]),(2,[]),(3,[]),(0,[(2,2,0)]),(1,[(2,0,1)]),(0,[(1,2,1)]),(0,[]),(1,[]),(4,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,16,32,64,128,512,1024,2048]
def s29_QM : List Nat := [1,4,8,256,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 12 12 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,3,4,11,0,5,12,13,14,9,10,1,6,7,8,15],[16,17]]
def s29_d_3 : List (List Nat) := [[w111,w0,w1,w2],[w0,w2,w31,w21],[w111,w0,w2,w21]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 3 [16564]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 3 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w21,w26],[w0,w2,w21,w26],[w8,w0,w2,w26],[w0,w1,w2,w26,w45],[w0,w1,w2,w26,w114],[w30,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 3) (nx := s29_x_3) (decHints s29_P 21 [2914428197146857488,15882891278]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 6 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 6) (nx := s29_x_4) (decHints s29_P 30 [72350171522537729,12923981987394889570,6]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T := 2893606913523066920
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32]
def s30_QM : List Nat := [1,2,4,16,64,128]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 63 2 6 64 65 4095 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3]]
def s30_d_1 : List (List Nat) := [[w24,w5],[w6,w12]]
set_option maxHeartbeats 0 in
theorem s30_l_1 : LevelN true s30_T 1 s30_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1 := toC16 s30_d_1
theorem s30_n_1 : 2 = s30_d_1.length := rfl
def s30_d_2 : List (List Nat) := [[w24,w0,w2],[w12,w0,w2],[w5,w0,w1],[w6,w0,w1]]
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 2) (nx := s30_x_1) (decHints s30_P 4 [4112]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 4 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 4) (nx := s30_x_2) (decHints s30_P 4 [12816]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T := 766749536229264036
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (255,4,[0,2,1],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (52428,5,[2,3,0],true) := mkSlice (w := 2) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(255,4,[0,2,1],false),(3855,4,[0,3,1],false),(13107,4,[0,2,3],false),(52428,5,[2,3,0],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,1),(3,0,3)]),(0,[(1,2,0),(2,3,1)]),(1,[(1,2,1),(3,0,3)]),(1,[(1,2,0),(2,3,1)]),(2,[(2,0,1),(2,0,2)]),(1,[]),(1,[(3,0,2)]),(2,[(0,0,1)]),(0,[(3,0,2)]),(2,[(0,0,2)]),(3,[(2,0,2),(1,3,1)]),(3,[(2,1,2),(1,3,0)]),(3,[(0,0,2)]),(2,[(2,0,1)]),(3,[(0,1,2)]),(2,[(2,0,2)]),(1,[(1,0,2)]),(3,[(2,2,0)]),(0,[(1,0,2)]),(3,[(2,2,1)]),(3,[(2,0,2)]),(1,[(1,2,1)]),(3,[(2,1,2)]),(0,[(1,2,1)]),(0,[(2,2,1)]),(2,[]),(3,[(1,2,0)]),(3,[(1,2,1)]),(0,[]),(1,[(2,2,1)]),(3,[(1,0,1)]),(3,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,5,7,9,11],[0,1,3,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,32,128,512,2048]
def s31_QM : List Nat := [1,2,8,16,64,256,1024,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 32 32 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[5,7,8,10,12,25,28,6,1,3,15,13,34,39,32,35],[36,44,33,37,41,38,40,42,43,45,46,47,19,16,48,52],[18,54,27,0,17,49,50,53,55,21,23,24,4,51,56,57],[60,61,62,26,31,2,58,59,63,64,65,66,67,29,30,9],[11,14,20,22,68,69]]
def s31_d_1 : List (List Nat) := [[w150,w151],[w152,w153]]
set_option maxHeartbeats 0 in
theorem s31_l_1 : LevelN true s31_T 1 s31_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 0) rfl rfl (by decide +kernel)
def s31_x_1 := toC16 s31_d_1
theorem s31_n_1 : 2 = s31_d_1.length := rfl
def s31_d_2 : List (List Nat) := [[w154,w119,w26],[w154,w2,w155],[w48,w2,w156],[w6,w26,w157],[w6,w158,w26],[w48,w159,w2],[w160,w6,w0],[w6,w151,w37],[w160,w6,w37],[w160,w6,w26],[w160,w6],[w48,w161,w0],[w48,w152,w162],[w48,w161,w162],[w48,w161,w2],[w48,w161]]
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 2) (nx := s31_x_1) (decHints s31_P 10 [38202787218774156]) s31_cfg s31_l_1 s31_n_1 rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 16 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w0,w119,w20,w26],[w0,w119,w26,w114],[w0,w2,w26,w163],[w164,w0,w2,w26],[w0,w2,w155,w43],[w0,w2,w155,w114],[w165,w0,w2,w26],[w16,w131,w2,w26],[w16,w154,w2,w26],[w48,w113,w2,w20],[w0,w2,w156,w26],[w113,w166,w0,w2],[w6,w8,w26,w43],[w48,w6,w8,w26],[w48,w113,w6,w2],[w48,w6,w1,w114],[w6,w0,w37,w26],[w6,w37,w26],[w6,w0,w26,w167],[w159,w0,w2,w26],[w0,w2,w26,w157],[w8,w168,w0,w26],[w158,w0,w2,w26],[w48,w0,w162,w2],[w48,w162,w2],[w48,w0,w2,w169],[w0,w151,w37,w2],[w160,w0,w37,w2],[w160,w0,w2,w26],[w160,w0,w2],[w170,w0,w2,w26],[w152,w0,w162,w26],[w161,w0,w162,w26],[w161,w0,w2,w26],[w161,w0,w26],[w171,w0,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 16) (nx := s31_x_2) (decHints s31_P 72 [1953290359085435963,2090189960382822808,13599106934588406455,3292794988509498244,12803962158546596879,14671242805907273874,9870572038347208877,146852059]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 36 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w0,w2,w119,w26],[w0,w2,w26,w155],[w16,w0,w2,w20,w26],[w6,w16,w0,w2,w26],[w16,w0,w2,w26,w43],[w48,w16,w0,w2,w26],[w16,w0,w2,w26,w114],[w6,w0,w1,w20,w26],[w1,w2,w20,w26,w43],[w48,w1,w2,w20,w26],[w172,w0,w2,w20,w26],[w113,w0,w2,w20,w26],[w0,w1,w2,w26,w173],[w166,w0,w1,w2,w26],[w6,w0,w3,w2,w26],[w0,w1,w2,w26,w174],[w175,w0,w1,w2,w26],[w6,w1,w2,w26,w43],[w48,w6,w1,w2,w26],[w6,w8,w0,w26],[w113,w6,w0,w2,w26],[w6,w0,w1,w26,w114],[w48,w0,w1,w2,w43],[w8,w0,w2,w26,w43],[w176,w0,w2,w26,w43],[w168,w0,w1,w2,w26],[w48,w0,w124,w2,w26],[w0,w1,w2,w177,w26],[w48,w8,w0,w2,w26],[w48,w113,w0,w2],[w48,w0,w1,w2,w114],[w0,w37,w2,w26],[w0,w2,w26,w167],[w0,w162,w2,w26],[w0,w2,w169,w26],[w131,w0,w1,w2,w26],[w154,w0,w1,w2,w26],[w178,w0,w2,w26,w114]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 36) (nx := s31_x_3) (decHints s31_P 198 [6578381881597179707,8303249764580373042,13310312149243244724,14533151229271026449,1430783150212723634,16935418273601936147,13884598421133462779,16048208642619521731,5521425289910618898,14705276821089027761,11764559924949685155,18130265983869110818,14034275005542042624,15912567495992488650,4525774392320247509,15942000357473525268,5192427994399763915,18229464418328050868,17076729504667996995,211]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 38 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w16,w0,w2,w26],[w0,w1,w2,w20,w26],[w6,w0,w1,w2,w26],[w0,w1,w2,w26,w43],[w48,w0,w1,w2,w26],[w8,w0,w2,w26],[w113,w0,w2,w26],[w0,w1,w2,w26,w114]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 38) (nx := s31_x_4) (decHints s31_P 227 [5871376102491255012,12354089951448210290,13524556156283620647,13318090439565447177,4161607731300674317,13996075074265938740,792840981340423353,13500520702256202448,7479854187378648748,5550317333485222961,5889921275968777244,11208083418355322064,7646168587696521916,1171029489733762413,13893654457324216021,1536287472747599325,14821925877596618997,17466686056591139060,14317241721757412144,17384755691419373811,138007295392]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 8 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 8) (nx := s31_x_5) (decHints s31_P 30 [13114965557417123141,11332473613468067252,25814911669]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T := 770127287490185904
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(39321,4,[0,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(1,[(1,0,1)]),(3,[]),(1,[(2,0,1)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(2,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,128,512,2048]
def s32_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,2,4,13,9,10,11,12,3,5,6,7,8,14,15],[16,17,18,19]]
def s32_d_3 : List (List Nat) := [[w166,w0,w1,w2],[w129,w1,w2,w26],[w154,w1,w2,w26],[w42,w30,w0,w1]]
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 4 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w5,w0,w1,w2,w26],[w0,w1,w2,w20,w26],[w6,w0,w1,w2,w26],[w13,w0,w1,w2,w26],[w47,w0,w1,w2,w26],[w0,w1,w2,w26,w43],[w0,w1,w29,w2,w26],[w0,w1,w2,w26,w114],[w42,w0,w1,w2,w26],[w30,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 4) (nx := s32_x_3) (decHints s32_P 34 [1301744807430951425,146419932775756208,262722]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 10 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 10) (nx := s32_x_4) (decHints s32_P 25 [3696113101591942400,8893302004944753376,139]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T := 789267877968743156
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (52428,4,[3,2,0],true) := mkSlice (w := 2) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (43605,4,[1,0,2],false) := mkEqSlice (src := 0) (dst := 3) s33_B s28_B s28_L (by decide +kernel)
def s33_Z : List SliceD := [(52428,4,[3,2,0],true),(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,16,32,64,128,512,2048]
def s33_QM : List Nat := [1,2,8,256,1024,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s33_d_4 : List (List Nat) := [[w47,w0,w1,w2,w26],[w0,w1,w2,w26,w43]]
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 5 [132128]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (decHints s33_P 18 [152562969247556320,31523374]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T := 49169352551739204
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3435973836,7,[3,4,2,0],true) := mkSlice (w := 2) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) s34_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (13369548,4,[2,0,4],true) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (3425946675,6,[0,2,1,4],false) := mkEqSlice (src := 1) (dst := 3) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (4042264335,6,[0,1,3,2],false) := mkEqSlice (src := 2) (dst := 4) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (61680,4,[0,3,1],false) := mkSlice (w := 4) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (1145324612,4,[2,3,4],true) := mkSlice (w := 2) s34_B s16_B s16_L (by decide +kernel)
def s34_Z : List SliceD := [(3435973836,7,[3,4,2,0],true),(1431655765,6,[1,3,2,4],false),(252645135,6,[1,0,3,4],false),(4042322160,7,[0,1,3,4],false),(13369548,4,[2,0,4],true),(21845,3,[1,3,2],false),(3425946675,6,[0,2,1,4],false),(4042264335,6,[0,1,3,2],false),(858993459,6,[0,2,3,4],false),(61680,4,[0,3,1],false),(1145324612,4,[2,3,4],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,3,2),(1,3,0),(2,5,1)]),(1,[(2,0,1),(1,1,3)]),(1,[(2,0,1),(1,1,3),(3,2,5)]),(1,[(1,0,1)]),(2,[(3,1,0),(1,4,2)]),(3,[(3,0,1),(1,4,2)]),(4,[]),(3,[(3,0,1),(0,2,3),(1,0,5)]),(5,[]),(3,[(3,0,1),(1,2,3),(3,0,5)]),(6,[(1,2,3),(3,0,4)]),(1,[(1,1,3),(0,2,4)]),(1,[(2,0,1)]),(2,[(1,1,2),(2,0,2)]),(6,[(3,0,1),(1,0,2)]),(2,[(1,1,2),(2,0,4)]),(4,[(3,1,0)]),(7,[(1,0,2)]),(8,[(3,0,1),(1,0,2)]),(3,[(1,0,2)]),(0,[(3,3,2),(1,3,0),(1,5,1)]),(1,[(1,1,3)]),(3,[(0,2,3),(2,0,4)]),(0,[(3,3,2),(1,0,1),(3,4,5)]),(1,[(1,1,3),(3,2,4)]),(2,[(2,2,3),(1,4,1)]),(3,[(2,1,2)]),(0,[(1,3,0),(2,4,1)]),(3,[(1,0,2),(2,1,4)]),(0,[(1,3,0),(0,4,1)]),(2,[(1,1,2),(2,4,3)]),(2,[(1,1,2),(0,4,3)]),(9,[(2,2,1)]),(10,[]),(8,[]),(2,[(3,1,0)]),(6,[(1,2,3)]),(3,[(3,0,1),(1,2,3)]),(1,[(2,1,3)]),(6,[(3,2,3)]),(2,[(1,1,2)]),(0,[(3,3,2),(1,3,0)]),(2,[(2,0,2)]),(2,[(0,2,3)]),(8,[(3,0,1)]),(2,[(1,2,3)]),(0,[(3,3,2),(1,0,1)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(0,[(3,3,2),(3,0,1)]),(0,[(1,3,0),(1,3,1)]),(9,[]),(8,[(1,0,2)]),(0,[(1,3,0),(1,4,1)]),(3,[(1,0,2),(1,4,3)]),(0,[(1,3,0),(3,4,1)]),(3,[(3,0,2),(1,4,3)]),(2,[(1,1,3)]),(8,[(1,0,3)]),(0,[(1,3,1),(3,0,4)]),(0,[(3,3,1),(1,4,0)]),(3,[(2,1,2),(1,4,0)]),(3,[(2,1,2),(1,2,3)]),(3,[(1,2,3),(3,0,4)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(0,2,4)]),(4,[(0,0,2)]),(0,[(3,0,1),(1,4,3)]),(0,[]),(1,[]),(2,[]),(0,[(3,3,2)]),(0,[(1,3,0)]),(3,[(3,0,2)]),(0,[(1,3,1)]),(0,[(3,3,1)]),(0,[(1,0,1)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(0,[(3,0,1)]),(3,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,6,8,9,10,11,13,15,17,18,19,21,23],[0,1,3,4,5,7,12,14,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,64,256,512,1024,2048,8192,32768,131072,262144,524288,2097152,8388608]
def s34_QM : List Nat := [1,2,8,16,32,128,4096,16384,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 81 81 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[6,8,3,1,5,21,51,0,16,33,12,69,4,19,13,32],[34,35,26,18,38,45,68,37,70,7,27,15,89,82,10,84],[85,87,90,40,76,83,86,88,44,47,57,81,30,92,94,42],[48,106,52,56,58,65,11,91,95,96,113,114,117,118,14,22],[28,93,99,102,104,105,111,112,61,24,25,36,39,98,101,103],[107,108,109,110,115,116,120,124,125,60,66,75,79,9,23,29],[41,43,97,100,50,53,119,54,121,122,123,126,127,62,129,130],[131,134,135,63,64,72,73,77,2,17,20,31,46,49,55,59],[128,132,133,136,137,138,67,71,74,78,80]]
def s34_d_4 : List (List Nat) := [[w179,w2,w26,w155,w62],[w16,w179,w148,w26,w62],[w16,w180,w179,w26,w62],[w176,w13,w26,w181,w62],[w176,w182,w13,w26,w62],[w183,w1,w26,w43,w62],[w113,w0,w183,w26,w62],[w184,w13,w185,w26,w62],[w176,w2,w26,w181,w135],[w186,w0,w1,w2,w26],[w187,w0,w1,w188,w26],[w113,w0,w189,w190,w62],[w187,w0,w1,w148,w26],[w179,w1,w191,w26,w62]]
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 3 [868151]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 14 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w2,w26,w155,w62,w140],[w192,w0,w2,w26,w155,w62],[w16,w2,w26,w193,w62],[w16,w179,w2,w26,w62,w140],[w16,w179,w2,w26,w62],[w16,w0,w148,w26,w62,w140],[w113,w13,w26,w43,w62],[w176,w13,w26,w43,w62],[w13,w1,w26,w43,w62,w140],[w192,w13,w1,w26,w43,w62],[w13,w1,w26,w181,w43,w62],[w13,w1,w26,w43,w62,w194],[w187,w13,w1,w26,w43,w62],[w182,w13,w1,w26,w43,w62],[w113,w13,w0,w26,w62,w140],[w113,w192,w13,w0,w26,w62],[w0,w1,w26,w195,w62],[w13,w1,w26,w193,w62],[w0,w183,w1,w26,w62,w140],[w0,w183,w1,w26,w62],[w13,w185,w1,w26,w62],[w113,w2,w26,w43,w62,w135],[w176,w2,w26,w43,w62,w135],[w1,w2,w26,w181,w43,w135],[w187,w1,w2,w26,w43,w135],[w113,w0,w2,w26,w62,w194],[w187,w113,w0,w2,w26,w62],[w176,w0,w2,w26,w181,w62],[w176,w0,w2,w26,w62,w194],[w187,w176,w0,w2,w26,w62],[w176,w182,w0,w2,w26,w62],[w179,w1,w2,w26,w43,w62],[w187,w0,w1,w2,w26,w140],[w196,w1,w2,w26,w43,w62],[w187,w192,w0,w1,w2,w26],[w0,w1,w2,w26,w181,w194],[w187,w0,w1,w2,w26,w194],[w179,w1,w2,w26,w62,w194],[w0,w1,w188,w26,w62,w194],[w187,w182,w0,w1,w2,w26],[w187,w0,w197,w2,w26,w62],[w0,w1,w198,w26,w62,w199],[w113,w133,w0,w2,w26,w62],[w179,w1,w2,w26,w62,w135],[w185,w1,w2,w26,w62,w135],[w113,w0,w2,w26,w190,w62],[w113,w0,w2,w190,w62],[w0,w1,w189,w26,w190,w62],[w113,w179,w0,w2,w26,w62],[w113,w0,w148,w26,w62,w140],[w113,w0,w196,w2,w26,w62],[w200,w2,w26,w193,w62],[w201,w1,w26,w193,w62],[w0,w1,w148,w26,w62,w194],[w179,w0,w1,w148,w26,w62],[w180,w179,w0,w1,w26,w62],[w0,w1,w191,w26,w62,w140],[w184,w0,w185,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 14) (nx := s34_x_4) (decHints s34_P 190 [2211514192442274002,3435186644190425795,3683447107496365010,14178230893381034767,14463094578637161397,6653940296003531700,4702026395185015867,8149408793131618536,16211777848324932019,4020739135806817071,12900477233639727240,17348922142155867343,2122258907185557328,8629411946430203127,3797432182217357172,8878762775056042797,1418942358962115040,14110970792748637711,224782680579034]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 58 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w0,w2,w26,w155,w62],[w16,w0,w2,w202,w26,w62],[w16,w0,w2,w26,w62,w140],[w65,w16,w0,w2,w26,w62],[w192,w16,w0,w2,w26,w62],[w13,w1,w26,w43,w62],[w113,w13,w0,w26,w62],[w13,w0,w1,w202,w26,w62],[w13,w0,w1,w26,w62,w140],[w65,w13,w0,w1,w26,w62],[w192,w13,w0,w1,w26,w62],[w1,w2,w26,w43,w62,w135],[w113,w0,w2,w26,w43,w62],[w176,w0,w2,w26,w43,w62],[w0,w1,w2,w26,w43,w62,w140],[w192,w0,w1,w2,w26,w43,w62],[w0,w1,w2,w26,w181,w43,w62],[w0,w1,w2,w26,w43,w62,w194],[w0,w1,w2,w26,w62,w194],[w187,w0,w1,w2,w26,w43,w62],[w187,w0,w1,w2,w26,w62],[w182,w0,w1,w2,w26,w43,w62],[w0,w1,w2,w26,w62,w199],[w113,w0,w2,w26,w62,w135],[w0,w1,w2,w26,w62,w135,w140],[w65,w0,w1,w2,w26,w62,w135],[w0,w1,w2,w26,w62,w135,w194],[w203,w0,w1,w2,w26,w62,w135],[w133,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w190,w62],[w113,w204,w0,w2,w26,w62],[w0,w162,w2,w26,w62],[w113,w0,w2,w26,w62,w140],[w113,w192,w0,w2,w26,w62],[w0,w1,w2,w26,w193,w62],[w1,w2,w26,w193,w62],[w0,w1,w2,w26,w62,w140,w194],[w179,w0,w1,w2,w26,w62,w140],[w179,w0,w1,w2,w26,w62],[w0,w1,w148,w26,w62,w140],[w0,w185,w1,w2,w26,w62],[w0,w196,w1,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 58) (nx := s34_x_5) (decHints s34_P 1020 [13011378827609264098,58716756058944577,6559696305805977900,1946122026266726624,72354481152570372,3844257244843543838,5096880389734348069,10511416992438465563,4907569662129647625,1011543764945133595,1964725235035609361,1157443873019125841,14428280365133821755,10104717653613654968,8698540524572281915,16318995059498857775,4422801864404769920,2991268263925708859,5565226184050967311,3806584931423370061,17117575956042233546,1276540791708914703,9304773414137946475,1261439444339726097,13452729183562829336,14220167985711135414,10049991275153937233,1985737483897373063,8752889055024225155,9866432323054066824,1951696573957269659,1490996147537391891,9304105117336789341,12949009544684475121,117359195132592675,2319917449004322817,217136207948196354,3709624118537621262,155671075502386507,17356926001375930914,17524930070554135105,1090375852265774945,3832517115093458700,80791848476606705,3421901252450947569,3249945246350139892,2239055130125335567,7900142843376767226,1965464098392553355,14988561200216064756,1222762464428822295,3418372548428053279,17307898191646406845,18109536720524391696,6125169409009720827,1031519966281813821,10191770065512387840,5247849456445889421,13851992364241060352,5450678964505782787,4552865240785320763,17308777032922701603,13974952357060776657,6169259821199595260,12988865898330788624,17506704779474240785,1072408001323984145,5425562905805582399,2167467388985233179,5416046959976525826,17311637971974730682,3797566046828448531,13514828545198602,15058031782993634211,15934850249021120542,5567561515545317603,5408268664669158267,6049211714657715376,1010129818080228171,1273394297956265291,2167322282163091179,4702241087704559840,16146285579637010715,13208889391988106491,17662578844358142750,4598680633092751136,4572267568605416363,1982983202837700856,157997739001771115,6633614632247420208,5745657663354526751,13454292494451464889,17639415698143050458,1089849556988983025,2301613985756060430,11886977440663334915,13055990302647629232,13218593775516975151,17307898607989703096,343988]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 42 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w16,w0,w2,w26,w62],[w13,w0,w1,w26,w62],[w0,w1,w2,w26,w43,w62],[w44,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w135],[w204,w0,w1,w2,w26,w62],[w113,w0,w2,w26,w62],[w0,w1,w2,w202,w26,w62],[w0,w1,w2,w26,w62,w140],[w65,w0,w1,w2,w26,w62],[w192,w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 42) (nx := s34_x_6) (decHints s34_P 668 [12743317313004746169,12829421174322337205,12732251331583746230,14610456106170084166,13167902534551123396,13343522196899608253,2355579125825059104,10866566118236008971,201954021435361756,804773116437565963,15038132692407467051,4543572029723052834,13420445807526940426,9009398302488508379,1020981082891954944,3453431676504498868,1094929067069808487,6570201769273131112,17356888523214438624,10169321610127925313,12826849882215068171,4579514239745526560,7064901018854492379,12732288622347141643,10853611748529955360,11354024427929270685,14338336806629104401,1639244734722892143,8139445991080857364,1204168515128460831,1462380245003864411,2334579979873334452,13125260767934855454,13142108521920334624,1081690947595506868,13020270893628559771,411441713754038548,6558854821351764091,11965790189843610528,12716893260248321952,1351889132812304871,10515941192115512335,135457636473676272,3099828967375420270,12974608706336130736,11242425055925428244,2065846283143924160,1221133393774796240,14630712150557087503,11243729467501822176,773687713656995931,13483614194971167659,3153633318611406013,15199685989109859840,16166565915157078240,14042395359635849280,2163925511851436468,14333832805045988763,2405453201267744878,1462380245005764017,3387003829905437876,14798008462352658177,1010126130420653776,15325756133307515183,432457714760986885]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 11 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 11) (nx := s34_x_7) (decHints s34_P 45 [5704665504985037659,13024615459151786687,13525069124555814336,13525923449553009589,12879647037166828469,14120808923837]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T := 3087264652482587352
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s35_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (255,3,[1,2,0],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(61680,4,[3,1,0],true),(43690,4,[1,3,2],false),(13107,4,[0,3,2],false),(52428,3,[0,2,3],false),(52275,5,[0,1,2],false),(255,3,[1,2,0],false),(43605,4,[0,2,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(1,[(0,0,2)]),(2,[(3,0,2)]),(3,[]),(0,[(0,2,1)]),(1,[(0,2,1)]),(2,[(2,2,1)]),(2,[]),(1,[]),(0,[]),(4,[]),(5,[]),(6,[]),(4,[(2,2,1)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,4,6,7,9,11,13],[0,1,2,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,16,64,128,512,2048,8192]
def s35_QM : List Nat := [1,2,4,32,256,1024,4096,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,3,2,7,8,11,9,4,14,5,12,15,16,17,6],[10,18,19,20,21,22,23,24,25,27,29,32,33,37,38,26],[28,30,31,34,35,36,39,40,41,13]]
def s35_d_3 : List (List Nat) := [[w0,w118,w26,w205],[w12,w122,w118,w26],[w129,w12,w2,w26],[w12,w206,w2,w26]]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 4 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w24,w0,w29,w2,w26],[w42,w24,w0,w2,w26],[w0,w1,w118,w2,w26],[w0,w1,w118,w26],[w0,w1,w2,w26,w205],[w12,w0,w117,w26],[w12,w0,w118,w2,w26],[w12,w0,w118,w26],[w12,w0,w2,w26,w205],[w12,w0,w207,w2,w26],[w12,w0,w29,w2,w26],[w42,w12,w0,w2,w26],[w0,w1,w2,w26,w208],[w42,w5,w0,w1,w26],[w209,w0,w1,w2,w26],[w42,w47,w0,w1,w2],[w0,w1,w210,w2,w26],[w0,w1,w210,w26],[w48,w0,w1,w29,w2],[w48,w42,w0,w1,w2],[w211,w0,w1,w2,w26],[w0,w1,w2,w26,w212],[w213,w0,w1,w2,w26],[w0,w1,w29,w2,w45],[w42,w0,w1,w2,w45],[w0,w1,w116,w2,w26],[w129,w0,w1,w2,w26],[w206,w0,w1,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 4) (nx := s35_x_3) (decHints s35_P 46 [108670369489031648,3103703278999835518,12691461511643675408,3877796]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 28 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w24,w0,w2,w26],[w12,w0,w1,w2,w26],[w12,w0,w2,w26],[w5,w0,w1,w2,w26],[w47,w0,w1,w2,w26],[w48,w0,w1,w2,w26],[w17,w0,w1,w2,w26],[w0,w1,w2,w26,w45],[w0,w1,w29,w2,w26],[w42,w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 28) (nx := s35_x_4) (decHints s35_P 232 [5873067972258968900,8080039594373452113,1455888801304619808,2370059041478279217,412970737436657584,3522055756164714782,6005581036983074,1567259482735962993,3612826963752064337,5843357572432661259,39425333405225317,4756649086116545075,13898728790464506916,13937718575533638594,8530594165015620124,3612973291838796000,12812661688513527926,7698439718068]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 10 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 10) (nx := s35_x_5) (decHints s35_P 26 [6248028955428894100,12347543843145991547,31671]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T := 202325678749568546
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (2863311530,7,[3,4,2,1],true) := mkSlice (w := 1) s36_B s12_B s12_L (by decide +kernel)
def s36_Z : List SliceD := [(2863311530,7,[3,4,2,1],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,5,9,10,11,14,15,17,18,19,22,23,25],[0,2,3,4,6,7,8,12,13,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,32,512,1024,2048,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s36_QM : List Nat := [1,4,8,16,64,128,256,4096,8192,65536,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_7 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [118752]) s36_cfg (LevelN_nil true s36_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T := 4395017349002837246
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s37_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s37_B s28_B s28_L (by decide +kernel)
def s37_Z : List SliceD := [(43690,4,[3,1,2],true),(21845,4,[1,2,3],false),(52275,4,[0,1,2],false),(61455,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,1,0)]),(1,[(0,0,2)]),(0,[(0,2,0)]),(1,[(0,1,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192]
def s37_QM : List Nat := [1,256,512,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 8 8 31 11 5 32 1162219258676257 36028797018963967 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,3,8,4,5,6,7,9,10,11,12,13,14,15]]
def s37_d_3 : List (List Nat) := [[w0,w7,w21,w26]]
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 1 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w0,w7,w1,w2,w26],[w0,w1,w2,w21,w26],[w8,w0,w1,w2,w26],[w17,w0,w1,w2,w26],[w0,w51,w1,w2,w26],[w0,w1,w2,w26,w45],[w0,w1,w29,w2,w26],[w0,w1,w2,w26,w114]]
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 1) (nx := s37_x_3) (decHints s37_P 26 [1162790935998825488,70985453669]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 8 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w0,w1,w2,w26]]
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 8) (nx := s37_x_4) (decHints s37_P 22 [12195768544517951968,14437941160647435]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T := 768696771322508708
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (855651072,4,[4,2,0],true) := mkSlice (w := 8) s38_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (3435973836,7,[3,4,2,0],true) := mkSlice (w := 2) s38_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (983055,4,[0,4,1],false) := mkSlice (w := 0) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s38_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (255,4,[0,2,1],false) := mkSlice (w := 0) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (4042264335,6,[1,0,2,3],false) := mkEqSlice (src := 2) (dst := 4) s38_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (2863289685,6,[1,0,3,2],false) := mkEqSlice (src := 0) (dst := 4) s38_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (2290649224,4,[2,4,3],false) := mkSlice (w := 3) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (2857740885,7,[0,1,2,4],false) := mkEqSlice (src := 0) (dst := 3) s38_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (4278190335,7,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s38_B s31_B s31_L (by decide +kernel)
def s38_Z : List SliceD := [(855651072,4,[4,2,0],true),(3435973836,7,[3,4,2,0],true),(808464432,3,[0,3,4],false),(983055,4,[0,4,1],false),(858993459,7,[0,2,3,4],false),(255,4,[0,2,1],false),(4042264335,6,[1,0,2,3],false),(2863289685,6,[1,0,3,2],false),(2290649224,4,[2,4,3],false),(2857740885,7,[0,1,2,4],false),(4278190335,7,[0,1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(0,[(0,2,1)]),(1,[(2,3,2),(1,4,0)]),(2,[]),(3,[]),(4,[(2,0,1),(3,4,2),(1,4,3)]),(1,[(2,3,2),(3,4,0)]),(1,[(2,3,2),(2,2,0),(1,5,4)]),(1,[(2,3,2),(2,2,0),(1,5,1)]),(5,[]),(6,[(2,1,2)]),(1,[(1,3,1),(2,2,0),(3,2,4)]),(1,[(2,3,1),(2,2,0),(1,4,5)]),(1,[(0,2,1),(2,3,4),(1,5,0)]),(1,[(0,3,2),(1,4,1)]),(4,[(0,0,1),(1,4,3)]),(7,[]),(1,[(0,3,1)]),(4,[(0,0,3)]),(8,[]),(4,[(0,0,1),(0,0,3)]),(9,[(0,0,2)]),(4,[(2,0,3)]),(4,[(0,0,1),(2,0,3)]),(1,[(0,3,2),(1,2,1)]),(4,[(0,0,1),(1,1,3)]),(4,[(1,0,1),(2,4,3)]),(9,[(1,0,2),(1,0,3)]),(1,[(1,0,1)]),(0,[]),(8,[(2,0,2)]),(4,[(2,0,1),(1,4,2)]),(4,[(2,0,1),(3,4,2)]),(1,[(2,3,2),(1,4,1)]),(4,[(2,0,1),(1,4,3)]),(1,[(2,3,2),(3,4,1)]),(4,[(2,0,1),(3,4,3)]),(9,[(0,0,3)]),(4,[(2,0,1),(0,0,3)]),(9,[(2,0,2)]),(9,[(2,0,3)]),(4,[(2,0,1),(2,0,3)]),(1,[(2,3,2),(1,2,0)]),(1,[(2,3,2),(2,2,0)]),(1,[(2,3,2),(1,2,1)]),(9,[(2,0,2),(1,2,3)]),(1,[(2,3,2),(2,2,1)]),(4,[(2,0,1),(2,1,3)]),(4,[(3,0,1),(1,4,3)]),(1,[(1,3,0),(0,2,0)]),(1,[(1,3,0),(0,0,1)]),(1,[(0,3,1),(1,4,2)]),(4,[(1,0,3)]),(4,[(1,0,3),(3,1,4)]),(1,[(2,3,1),(1,4,2)]),(6,[(1,1,2)]),(1,[(2,3,1),(2,2,0)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(4,[(3,0,3),(1,4,1)]),(1,[(0,2,0),(2,3,4)]),(4,[(0,1,2),(2,0,4)]),(1,[(2,2,0),(1,4,1)]),(1,[(3,2,0),(3,4,3)]),(4,[(3,1,2),(3,4,0)]),(1,[(0,2,1),(2,3,4)]),(4,[(0,1,3),(2,0,4)]),(1,[(1,2,1),(0,3,4)]),(4,[(1,1,3),(0,0,4)]),(4,[(1,1,3),(3,0,4)]),(1,[(1,2,1),(3,0,4)]),(1,[(2,2,1),(3,4,3)]),(4,[(2,1,3),(3,4,0)]),(1,[(3,2,1),(3,4,3)]),(4,[(3,1,3),(3,4,0)]),(1,[(3,2,1),(3,4,0)]),(4,[(3,1,3),(3,4,2)]),(1,[(0,0,1),(2,3,4)]),(4,[(0,2,3),(2,0,4)]),(1,[(3,2,3)]),(1,[(0,3,2)]),(4,[(0,0,1)]),(9,[(1,0,2)]),(4,[(1,0,1)]),(10,[(1,0,2)]),(4,[(2,0,1)]),(9,[]),(10,[(2,0,2)]),(4,[(3,0,1)]),(1,[(0,3,0)]),(4,[(0,0,2)]),(10,[]),(1,[(2,3,1)]),(4,[(3,0,3)]),(1,[(0,2,0)]),(4,[(0,1,2)]),(1,[(1,2,0)]),(1,[(2,2,0)]),(1,[(3,2,0)]),(4,[(3,1,2)]),(1,[(0,2,1)]),(4,[(0,1,3)]),(1,[(1,2,1)]),(4,[(1,1,3)]),(1,[(2,2,1)]),(4,[(2,1,3)]),(1,[(3,2,1)]),(4,[(3,1,3)]),(1,[(0,0,1)]),(4,[(0,2,3)]),(1,[]),(4,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,5,7,8,10,12,13,14,15,17,19,21,23,25,27],[0,1,3,4,6,9,11,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,32,128,256,1024,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s38_QM : List Nat := [1,2,8,16,64,512,2048,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 112 112 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[4,9,3,0,19,2,16,29,15,17,18,8,22,24,1,6],[14,39,46,47,60,113,28,31,34,52,79,86,102,112,21,33],[40,43,67,68,85,91,10,115,117,119,49,125,127,129,131,62],[73,103,114,26,116,118,42,121,122,126,128,130,61,63,65,66],[92,110,111,25,32,120,44,123,124,50,54,132,134,136,71,72],[74,75,81,83,97,30,36,48,55,57,59,133,135,64,70,77],[78,80,137,140,141,142,143,146,147,148,149,94,96,104,105,106],[107,5,7,11,12,13,20,23,27,35,37,38,41,45,51,53],[56,58,69,76,82,84,87,88,89,90,138,139,144,145,150,151],[152,93,95,153,154,155,156,157,98,99,100,101,158,159,160,161],[162,163,164,165,108,109,166]]
def s38_d_4 : List (List Nat) := [[w6,w214,w1,w26,w144],[w6,w215,w1,w26,w144]]
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [3]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 2 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w5,w0,w1,w216,w26,w62],[w5,w0,w1,w217,w26,w62],[w66,w0,w1,w26,w62,w86],[w0,w1,w2,w174,w62,w218],[w0,w1,w2,w219,w174,w62],[w110,w6,w0,w1,w174,w62],[w0,w1,w2,w220,w62,w218],[w6,w1,w26,w43,w62,w86],[w6,w221,w0,w1,w26,w62],[w6,w0,w1,w26,w62,w144],[w6,w0,w1,w26,w144],[w6,w222,w0,w1,w26,w62],[w0,w1,w2,w26,w62,w223],[w187,w0,w1,w2,w26,w86],[w0,w1,w2,w26,w224,w62],[w0,w1,w2,w26,w144,w135],[w0,w1,w2,w26,w225,w62],[w42,w226,w0,w1,w26,w62],[w227,w0,w1,w2,w26,w62],[w228,w0,w1,w2,w26,w144],[w214,w0,w1,w2,w26,w144],[w0,w1,w2,w26,w144,w229],[w230,w0,w1,w2,w26,w144],[w215,w0,w1,w2,w26,w144],[w231,w0,w1,w2,w232,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 2) (nx := s38_x_4) (decHints s38_P 91 [13132218483892108091,794673258144203300,3508356947226374195,1023780613501168654,13983172423775728465,219431678800051979,3678240241936511155,16395552371585200]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 25 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w0,w1,w2,w26,w62,w59],[w5,w108,w0,w1,w2,w26,w62],[w228,w5,w0,w1,w2,w26,w62],[w5,w0,w1,w26,w62,w86],[w233,w0,w1,w2,w26,w62],[w0,w1,w2,w20,w26,w62,w140],[w6,w0,w1,w2,w26,w174,w62],[w6,w0,w1,w2,w174,w62],[w6,w0,w1,w2,w220,w62],[w0,w1,w2,w220,w62],[w6,w0,w1,w2,w26,w62,w218],[w0,w1,w2,w26,w62,w218],[w6,w0,w1,w2,w219,w26,w62],[w6,w1,w2,w26,w43,w62],[w6,w108,w0,w1,w2,w26,w62],[w228,w6,w0,w1,w2,w26,w62],[w6,w0,w1,w26,w114,w62],[w42,w6,w0,w1,w26,w62],[w6,w0,w1,w26,w62,w86],[w110,w6,w0,w1,w26,w62],[w6,w0,w1,w2,w26,w62,w140],[w0,w1,w2,w26,w62,w234],[w0,w1,w29,w2,w43,w62],[w168,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w43,w62,w86],[w0,w1,w2,w202,w43,w62],[w187,w0,w1,w2,w26,w62],[w0,w1,w2,w216,w26,w62],[w0,w1,w2,w26,w114,w62,w135],[w42,w0,w1,w2,w26,w62,w135],[w0,w1,w2,w26,w62,w135,w86],[w110,w0,w1,w2,w26,w62,w135],[w226,w0,w1,w2,w26,w62],[w0,w1,w2,w217,w26,w62],[w228,w0,w1,w2,w26,w114,w62],[w228,w42,w0,w1,w2,w26,w62],[w228,w0,w1,w2,w26,w62,w86],[w228,w110,w0,w1,w2,w26,w62],[w0,w1,w2,w235,w26,w62],[w0,w1,w235,w26,w62],[w236,w0,w1,w26,w62],[w129,w0,w1,w2,w26,w62],[w129,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w144],[w0,w1,w2,w26,w144],[w237,w0,w1,w2,w26,w62],[w231,w0,w1,w2,w26,w62],[w238,w0,w1,w2,w26,w62,w86],[w238,w0,w1,w2,w26,w62],[w239,w0,w1,w2,w26,w62,w86],[w146,w0,w1,w2,w26,w62,w86],[w240,w0,w1,w2,w26,w62],[w107,w0,w1,w2,w26,w62],[w0,w1,w241,w2,w62],[w242,w0,w1,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 25) (nx := s38_x_5) (decHints s38_P 1443 [4060872479203027035,16149944411680363957,6563619463468429360,13284213796621255368,156569451230149642,12683341680573481262,38297343635456242,15052511065571081019,5639105086838933560,4304666236467860621,16357129050414723108,3611415219759370834,1019393706228190759,2676768906082986527,17357518437880807987,16306147410684748432,2644185891754476032,2452508106030187010,2306441281550554336,1009374425355956736,14761475895403221506,15802006164770726573,5538104671539826790,2315510856937133019,15470425742104342560,302902406870409753,3473487181530542131,2315698142052233246,355822103493343888,6636969304202223618,16366330788315459937,15903585785702318880,14645200462222990907,16387538029203214563,3705392680917533440,1216552639636976492,2460371408596835873,14637581881729290020,3459614165459546880,990945278420988875,13310302801687679246,4675621739436311355,13975828546469291012,2315096880284128339,481893939044954336,229990893547282539,5922269042526265607,17438559196587504142,4757810164606964432,86732495489540898,9083534218802311170,8277635318946316512,8134982037927965532,4841390917225160835,8174368885567472660,2747972255290167565,2387286186211353090,12979410561096818958,1287664662533389278,228842921175012163,4621258374900755270,13549281451394001734,3594579629901546005,2171898579212304951,17364686287361164367,2545188144947473074,945507634238132056,229687136461390387,12971271564515291572,1017534388903023569,13236118894579941920,2601750452121948664,2243426904950456868,1018131653195879215,2315170373066367265,4766463454833937986,1301858128767414770,1143947368313524750,4473165274662583872,2558907640106922976,11182966800037360133,12928477737381859102,86431638428385334,3593926443956548353,3674990085881725803,16149398164193095728,14773861971186016272,806672400704066001,9742778387955528913,16357921582993264133,62238986083815601,3544071155042349107,5551587053695664896,2463527133704620915,225324167462199539,153737155827532592,3527178331612713278,2445460234861342949,1094639559160902595,2499513263127076356,6323936288530375712,72954804661619726,8974684935550696464,4675405063039777932,3671329927168440143,2237817458264256547,17376594023490390068,3598904306440609585,9462609159983866911,2259963756294439456,2243884781493359141,2166269001868452070,2383002475213889538,3459327542123700241,9579173723919407,3405549118223823708,1013837754760171013,0]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 55 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w5,w0,w1,w2,w26,w62],[w0,w1,w2,w20,w26,w62],[w6,w0,w1,w2,w26,w62],[w13,w0,w1,w2,w26,w62],[w47,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w43,w62],[w108,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w135],[w228,w0,w1,w2,w26,w62],[w204,w0,w1,w2,w26,w62],[w0,w1,w29,w2,w26,w62],[w0,w1,w2,w26,w114,w62],[w42,w0,w1,w2,w26,w62],[w30,w0,w1,w2,w26,w62],[w0,w1,w109,w2,w26,w62],[w0,w1,w2,w26,w62,w86],[w110,w0,w1,w2,w26,w62],[w87,w0,w1,w2,w26,w62],[w0,w1,w2,w202,w26,w62],[w0,w1,w2,w26,w62,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 55) (nx := s38_x_6) (decHints s38_P 1305 [756610274984786688,6585095776075001022,323496897547366904,7130808230277482542,4777770298698854904,17358067051234607630,9378780464050749588,2243991437052122194,2328275555203695112,1441842657530748960,16187327788379395138,3065194694246619168,17310747110746686020,1108660654655197344,4630264037542416925,4743676920618603520,5933995865050668210,2331108666815136507,161285226618867965,671564385127170079,4687684467191087109,5323288032131080254,10745029935128923934,4904666404544315472,1360160621147213135,3521841160485724190,3476779809508700388,3676965083478568452,6027086874408073012,1010832793503478851,14055771752017167171,17600930954370805827,1247942528209916916,16213241099977818536,1507943613744603394,503868391504614446,4819245312638195684,1027135935106837278,1534118102605251051,4734121238385063983,1459216931415395904,7590368987281516352,1156970316059805285,5074079454742738528,1449393621081329422,1099354815937254852,1274999246646522293,3441578123562651457,2167443216526405917,17536754172816347541,12397864508171870533,7413345278747214305,18190161908288396865,865832453191745599,16145956484036986352,5809784876628450832,279537638280512992,85007014942343534,18240141936625152782,17365946357996598016,3473155128752353154,8310162224351216432,16149943658040734015,517917268802478112,217030402055876912,216226523563381653,4233680533805752078,8286672921355063799,216227564307288067,2266158351365731120,2522142707661412153,2976914728636392448,9288824021221413,1035583890727767841,153157718236127266,3315212349267378208,6859250578250399762,17312083288081248511,9263993357008887830,16148465971217060000,491502709319786515,1017569355485881036,4771267414307349233,12837178806142005090,1644407785496846786,1176185900029989506,4821495943533058,16173955693064228865,362911269221621827,12844120499695782528,17378832212013873335,12844120013348482994,4688843154340787192,1320281545624711442,84091615695344296,6720485351494283009,2441233641278297074,2310928397929432050,1153238172579205649,16211111345705189632,17429131700987799287,9263999954078195826,1179908184620421280,15854694802061656320,3761597534822203423,1374495584907112726,1745449631603691827,3459047090241471802,77426509584863287,14]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 20 = s38_d_7.length := rfl
def s38_d_8 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s38_l_8 : LevelN true s38_T 8 s38_d_8 := levelStep_fast (nl := 20) (nx := s38_x_7) (decHints s38_P 48 [9055380339510611866,1147482272339631564,17990034407179267290,8140925901831469664,15122754246627360217,189855757824735]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 9 := lowSearch s38_B s38_l_8 (by decide +kernel)

def s39_T := 49257313481981764
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,18,22),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (3435973836,6,[4,3,2,0],true) := mkSlice (w := 2) s39_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (13369548,4,[2,0,4],true) := mkSlice (w := 2) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) s39_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (15728880,4,[0,4,1],false) := mkSlice (w := 4) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) s39_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7 : SliceProp true s39_R s39_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s39_B s33_B s33_L (by decide +kernel)
def s39_Z : List SliceD := [(50529027,4,[0,3,4],false),(808464432,4,[0,3,4],false),(3435973836,6,[4,3,2,0],true),(13369548,4,[2,0,4],true),(84215045,3,[1,3,4],false),(15728880,4,[0,4,1],false),(252645135,6,[1,0,3,4],false),(4042322160,6,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(0,[(3,0,2),(1,3,1)]),(1,[(3,0,2),(1,3,1)]),(2,[(1,3,1)]),(1,[]),(0,[]),(3,[]),(4,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(3,0,2)]),(5,[]),(6,[(1,1,2),(0,4,3)]),(6,[(1,1,2),(2,4,3)]),(2,[(1,3,0),(3,1,4)]),(7,[(3,0,3),(1,4,2)]),(6,[(1,1,2)]),(6,[(2,1,2)]),(2,[(2,0,3)]),(2,[(0,3,0)]),(7,[(0,0,3)]),(2,[(1,3,0)]),(7,[(1,0,3)]),(6,[(1,1,3)]),(2,[(2,3,0)]),(7,[(2,0,3)]),(6,[(3,1,3)]),(7,[(3,0,3)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(2,[]),(7,[]),(6,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,6,8,9,10,11,12,13,14,15,17,18,19,21,23],[0,1,3,4,5,7,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,64,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s39_QM : List Nat := [1,2,8,16,32,128,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 37 37 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[10,1,11,2,7,8,9,4,15,3,38,37,13,39,43,47],[48,20,22,25,40,41,42,44,45,46,49,50,54,5,14,51],[26,27,72,30,31,81,34,0,52,53,55,56,21,32,33,35],[36,12,16,17,64,65,70,23,71,24,73,76,28,77,29,79],[6,18,19,57,58,59,60,61,62,63,66,67,68,69,74,75],[78,80,82]]
def s39_d_3 : List (List Nat) := [[w2,w155,w181,w62],[w182,w2,w155,w62],[w2,w155,w243,w62]]
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [204]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 3 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w0,w2,w155,w43,w62],[w2,w155,w43,w62],[w108,w2,w26,w155,w62],[w204,w2,w26,w155,w62],[w192,w0,w2,w155,w62],[w16,w2,w26,w181,w62],[w182,w16,w2,w26,w62],[w16,w2,w26,w244,w62],[w16,w2,w26,w243,w62],[w16,w2,w26,w190,w62],[w16,w179,w2,w26,w62],[w176,w48,w2,w43,w62],[w133,w1,w2,w43,w62],[w1,w2,w190,w43,w62],[w176,w2,w26,w181,w62],[w176,w182,w2,w26,w62],[w124,w2,w26,w244,w62],[w245,w1,w2,w26,w62],[w113,w0,w2,w190,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 3) (nx := s39_x_3) (decHints s39_P 30 [12190013499334799665,4976244679361212839,3035649280812]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 19 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w2,w26,w155,w62],[w16,w0,w2,w26,w43,w62],[w16,w2,w26,w43,w62],[w48,w16,w2,w26,w62],[w16,w108,w2,w26,w62],[w16,w0,w2,w26,w62,w135],[w16,w204,w0,w2,w26,w62],[w16,w204,w2,w26,w62],[w16,w0,w2,w26,w62,w140],[w192,w16,w0,w2,w26,w62],[w48,w1,w2,w43,w62],[w108,w1,w2,w26,w43,w62],[w1,w2,w26,w43,w62,w135],[w228,w1,w2,w26,w43,w62],[w204,w1,w2,w26,w43,w62],[w176,w0,w2,w26,w43,w62],[w0,w1,w2,w26,w181,w62],[w0,w1,w2,w26,w62,w194],[w187,w0,w1,w2,w26,w62],[w182,w0,w1,w2,w26,w62],[w176,w2,w26,w43,w62],[w1,w2,w26,w181,w43,w62],[w1,w2,w26,w43,w62,w194],[w187,w1,w2,w26,w43,w62],[w182,w1,w2,w26,w43,w62],[w0,w1,w2,w26,w62,w246],[w0,w1,w2,w26,w244,w62],[w48,w1,w2,w26,w62,w135],[w48,w204,w1,w2,w26,w62],[w48,w124,w2,w26,w62],[w48,w1,w2,w26,w62,w246],[w48,w1,w2,w26,w244,w62],[w0,w1,w2,w26,w243,w62],[w108,w1,w2,w26,w62,w135],[w113,w108,w0,w2,w26,w62],[w204,w1,w2,w26,w62,w135],[w113,w0,w2,w26,w62,w135],[w133,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w247,w62],[w228,w204,w1,w2,w26,w62],[w228,w113,w0,w2,w26,w62],[w0,w1,w2,w26,w190,w62],[w113,w204,w0,w2,w26,w62],[w179,w0,w1,w2,w26,w62],[w192,w0,w1,w2,w62,w140],[w0,w196,w1,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 19) (nx := s39_x_4) (decHints s39_P 285 [11181100885811923813,13018500339251373393,1016125633117491520,269004320980274708,12834703490473332256,10890507820537057937,12819254202258913570,4357553416482590329,770453851177953084,1477787999273025762,870093115245017393,4664376106810388592,1408836220426375953,86433794906710331,1404332861646720091,3520702286809601275,2306320685579046065,2428036163763446030,14056087576510655515,1151535025564520705,16947344953561923878,1135249137713790988,20007699]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 46 = s39_d_5.length := rfl
def s39_d_6 : List (List Nat) := [[w16,w0,w2,w26,w62],[w0,w1,w2,w26,w43,w62],[w1,w2,w26,w43,w62],[w48,w0,w1,w2,w26,w62],[w48,w1,w2,w26,w62],[w108,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w62,w135],[w228,w0,w1,w2,w26,w62],[w204,w0,w1,w2,w26,w62],[w113,w0,w2,w26,w62],[w0,w1,w2,w26,w62,w140],[w192,w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 46) (nx := s39_x_5) (decHints s39_P 491 [6129598178830651620,12838531510165524817,3824623963564847625,4749905282919916310,7725557380610202142,13893523146743153152,19663738496880196,17014747488696096787,1459469818583186460,1387461937953259840,3560994266938544176,18018780002657173633,3824134701900894128,1093546932454954258,15051734615377194510,16189642217391587841,2099383514937821219,5755620054891906224,1306572214557678880,446442481007070786,2498251125164089887,15986895566973772379,16120289394987815470,15053483822895250729,7797356886885667871,16299072529570206486,3608810695552811537,2360416766886420230,17442178509356142366,13926283125267046960,59988269153916472,5515956041255728930,4679494756192469677,5860608432797420700,3553679945566000401,1387374835727678982,10210469944527885877,4692194592546750509,6346440683366973505,968821479561674976,12408850831926969362,13872166436313412064,10]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 12 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 12) (nx := s39_x_6) (decHints s39_P 54 [6729870250127703109,13597418067429370784,16959364690009701469,6729887905833309268,6254730990949]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 8 := lowSearch s39_B s39_l_7 (by decide +kernel)

def s40_T := 274438025047375854
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s40_B s1_B s1_L (by decide +kernel)
def s40_Z : List SliceD := [(84215045,4,[1,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,4,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,16777216,33554432]
def s40_QM : List Nat := [1,16,65536,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [1504]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T := 1149262304407388154
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s37_B s37_L (by decide +kernel)
def s41_Z : List SliceD := [(3435973836,6,[0,2,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,22,23,24,25,26,27],[0,2,16,18,19,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s41_QM : List Nat := [1,4,65536,262144,524288,268435456,536870912,1073741824,2147483648]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_6 : List (List Nat) := [[w0,w1,w2,w26,w62]]
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [143328]) s41_cfg (LevelN_nil true s41_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 7 := lowSearch s41_B s41_l_6 (by decide +kernel)

def stop_T := 6913026176947605230
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,1,17),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (211930866303168,3,[3,5,0],true) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757170078986272768,4,[2,3,0],false) := mkSlice (w := 50) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (144680345676153346,4,[5,4,3],true) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (57421771422302208,4,[4,0,2],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4919131751843889152,4,[2,3,4],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,9,[0,3,2,5,4],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3435921408,4,[2,3,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681808895,7,[1,0,2,5,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (808464432,3,[4,0,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (858993459,7,[4,0,2,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689292519746568192,4,[2,3,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (855651072,3,[4,0,2],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (65280,3,[1,0,2],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17298308644996116495,8,[1,5,2,4,0],false) := mkEqSlice (src := 2) (dst := 3) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (572662306,4,[2,3,4],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12273903644374837845,9,[4,1,5,0,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13889313181676863488,3,[4,0,3],false) := mkSlice (w := 38) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395255531667456,7,[0,3,2,4],true) := mkSlice (w := 34) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (289360691352306692,4,[5,4,3],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,7,[4,2,0,3],false) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2459565876494606882,6,[3,2,5,4],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (19140590478557252,4,[5,4,2],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297735558912431445,8,[1,0,5,2,3],false) := mkEqSlice (src := 0) (dst := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (23925738092625920,4,[2,4,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446744069414584320,9,[4,1,2,0,3],false) := mkSlice (w := 32) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11936128518282651045,8,[4,1,5,0,3],false) := mkEqSlice (src := 0) (dst := 2) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (225176545447116,5,[3,5,2,0],true) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17361393124654452495,6,[1,2,5,0,3],false) := mkEqSlice (src := 2) (dst := 4) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374687579166474495,7,[1,5,0,3,2],false) := mkEqSlice (src := 3) (dst := 4) stop_B s41_B s41_L (by decide +kernel)
def stop_Z : List SliceD := [(211930866303168,3,[3,5,0],true),(5570645,3,[2,1,4],false),(14757170078986272768,4,[2,3,0],false),(144680345676153346,4,[5,4,3],true),(57421771422302208,4,[4,0,2],true),(4919131751843889152,4,[2,3,4],true),(14757395258967641292,9,[0,3,2,5,4],true),(3435921408,4,[2,3,0],false),(281470681808895,7,[1,0,2,5,3],false),(808464432,3,[4,0,3],false),(858993459,7,[4,0,2,3],false),(3689292519746568192,4,[2,3,0],false),(855651072,3,[4,0,2],false),(65280,3,[1,0,2],false),(17298308644996116495,8,[1,5,2,4,0],false),(572662306,4,[2,3,4],true),(12273903644374837845,9,[4,1,5,0,2],false),(13889313181676863488,3,[4,0,3],false),(14757395255531667456,7,[0,3,2,4],true),(289360691352306692,4,[5,4,3],true),(3689348813882916864,7,[4,2,0,3],false),(2459565876494606882,6,[3,2,5,4],true),(19140590478557252,4,[5,4,2],true),(12297735558912431445,8,[1,0,5,2,3],false),(23925738092625920,4,[2,4,1],false),(18446744069414584320,9,[4,1,2,0,3],false),(11936128518282651045,8,[4,1,5,0,3],false),(225176545447116,5,[3,5,2,0],true),(17361393124654452495,6,[1,2,5,0,3],false),(18374687579166474495,7,[1,5,0,3,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(3,1,0)]),(4,[]),(3,[(1,0,1)]),(2,[(0,2,0)]),(5,[]),(6,[(0,0,2),(1,5,4),(3,4,3),(1,7,5)]),(7,[]),(5,[(1,0,1)]),(8,[(0,1,2),(1,3,5)]),(3,[]),(3,[(0,2,0)]),(6,[(0,0,2),(1,2,1),(3,5,6),(0,7,3)]),(9,[]),(6,[(0,0,2),(1,2,1),(3,4,3),(1,7,5)]),(10,[(0,1,2),(1,2,3)]),(6,[(0,0,2),(2,2,1),(3,4,3),(1,7,5)]),(6,[(0,0,2),(1,2,4),(3,4,3),(1,7,5)]),(6,[(0,0,2),(1,1,4),(3,5,6),(3,4,3)]),(6,[(0,0,2),(1,1,4),(3,4,3),(1,7,5)]),(11,[]),(8,[(0,1,2),(3,5,3)]),(6,[(0,0,2),(3,1,4),(1,6,5),(3,7,3)]),(6,[(3,0,2),(1,5,1),(3,4,3),(3,7,6)]),(10,[(3,1,2),(1,4,3)]),(12,[]),(13,[]),(14,[(0,2,1)]),(6,[(3,0,2),(1,5,1),(1,2,4),(3,4,3)]),(6,[(3,0,2),(1,5,1),(0,6,3),(1,7,4)]),(15,[]),(16,[(1,4,3),(3,0,2),(3,6,5)]),(2,[(3,2,0)]),(6,[(3,0,2),(1,1,4),(3,5,6),(3,4,3)]),(6,[(3,0,2),(1,1,4),(3,2,6),(3,4,3)]),(6,[(3,0,2),(3,1,4),(1,6,5),(1,7,1)]),(10,[(0,1,3),(1,4,0)]),(2,[(0,2,1)]),(6,[(0,0,1),(1,2,4),(3,5,6),(3,4,3)]),(17,[]),(10,[(1,2,3),(0,4,0)]),(18,[(1,2,1),(0,3,4)]),(10,[(3,2,3),(3,4,1)]),(19,[]),(14,[(3,4,0),(1,5,3)]),(8,[(3,1,0)]),(10,[(1,2,3)]),(20,[(1,1,3)]),(20,[(1,1,3),(0,4,0)]),(8,[(1,0,1)]),(21,[(1,0,3),(3,1,4)]),(10,[(0,1,2),(3,4,0)]),(22,[]),(4,[(1,1,0)]),(10,[(0,1,2),(3,4,3)]),(16,[(3,3,0),(1,5,4)]),(16,[(1,3,0),(3,4,5)]),(8,[(0,1,2)]),(6,[(0,0,2),(1,5,4),(3,5,4)]),(6,[(0,0,2),(1,5,4),(3,4,3)]),(6,[(0,0,2),(1,5,4),(3,6,3)]),(23,[(1,0,1)]),(24,[]),(23,[(3,4,1)]),(25,[(0,3,2),(3,5,0)]),(6,[(0,0,2),(3,5,4),(3,4,3)]),(6,[(0,0,2),(3,5,4),(3,6,3)]),(26,[(1,4,0)]),(26,[(3,0,2)]),(6,[(0,0,2)]),(27,[]),(25,[(0,3,2),(2,1,0),(1,6,3)]),(10,[(0,1,2)]),(25,[(0,3,2),(2,1,0),(1,2,4)]),(6,[(0,0,2),(1,2,1),(3,5,6)]),(10,[(0,1,2),(3,2,0)]),(14,[(2,2,4)]),(6,[(0,0,2),(1,2,1),(0,6,3)]),(6,[(0,0,2),(1,2,1),(3,4,3)]),(6,[(0,0,2),(2,2,1),(3,4,3)]),(6,[(0,0,2),(1,2,4),(3,5,6)]),(8,[(3,1,2)]),(6,[(0,0,2),(1,2,4),(3,1,6)]),(6,[(0,0,2),(1,2,4),(3,4,3)]),(25,[(3,2,0),(1,5,4)]),(6,[(0,0,2),(3,2,4),(1,6,1)]),(16,[(3,4,0),(1,5,3)]),(6,[(0,0,2),(1,1,4),(3,4,3)]),(6,[(0,0,2),(3,1,4),(1,6,5)]),(6,[(0,0,2),(3,4,3),(1,6,5)]),(6,[(1,0,2),(1,1,4),(3,4,3)]),(19,[(3,1,0)]),(6,[(2,0,2),(1,1,4),(3,4,3)]),(25,[(3,3,2),(1,5,4)]),(21,[(1,0,3)]),(14,[(3,2,3)]),(14,[(1,2,3)]),(21,[(3,0,3)]),(14,[(3,3,1)]),(25,[(3,3,2),(1,5,4),(1,2,0)]),(6,[(3,0,2),(1,5,1),(0,6,4)]),(21,[(0,0,3)]),(21,[(2,0,3)]),(6,[(3,0,2),(1,5,1),(0,6,3)]),(6,[(3,0,2),(1,5,1),(3,4,3)]),(16,[(2,3,0),(3,0,2)]),(16,[(1,4,3),(1,5,0)]),(16,[(1,4,3),(2,5,0)]),(16,[(1,4,3),(0,5,2)]),(16,[(1,3,4),(3,0,2)]),(16,[(1,4,0),(3,3,5)]),(6,[(3,0,2),(1,2,4),(3,1,6)]),(16,[(1,4,0),(3,0,2)]),(6,[(3,0,2),(3,2,4),(1,6,1)]),(8,[(3,1,2),(3,5,4)]),(6,[(3,0,2),(1,1,4),(3,5,6)]),(25,[(3,3,2),(1,4,0),(3,5,6)]),(6,[(3,0,2),(1,1,4),(3,2,6)]),(25,[(3,3,2),(1,4,0),(3,2,6)]),(16,[(1,3,0),(3,0,2)]),(6,[(3,0,2),(1,1,4),(3,4,3)]),(6,[(3,0,2),(3,1,4),(1,6,5)]),(8,[(0,1,4),(3,5,0)]),(10,[(0,1,3),(3,4,0)]),(10,[(0,1,3),(3,4,2)]),(8,[(0,1,4)]),(25,[(0,3,4),(1,3,0),(1,2,4)]),(10,[(0,1,3)]),(21,[]),(10,[(0,1,3),(1,2,3)]),(25,[(0,3,4),(2,1,0),(1,2,4)]),(10,[(0,1,3),(3,2,3)]),(10,[(0,1,3),(3,3,0)]),(6,[(0,0,1),(1,2,1),(0,6,3)]),(19,[(0,2,0)]),(25,[(0,3,4),(1,2,0),(3,5,6)]),(8,[(3,1,4)]),(6,[(1,0,1),(1,2,4),(3,4,3)]),(25,[(1,3,0),(1,2,4),(0,2,5)]),(25,[(1,3,0),(1,2,4),(0,6,5)]),(6,[(1,0,4),(1,2,1),(0,6,5)]),(16,[(2,1,0),(1,5,3)]),(14,[(2,0,3)]),(10,[(1,2,3),(0,1,4)]),(8,[(0,2,4)]),(6,[(1,2,1),(0,0,5),(0,5,3)]),(25,[(3,2,0),(1,5,3)]),(10,[(3,2,0),(3,4,1)]),(25,[(3,4,0),(1,5,3)]),(25,[(1,2,4),(3,5,0),(1,6,3)]),(6,[(1,2,1),(3,4,3),(3,6,5)]),(6,[(3,2,1),(3,5,0),(3,4,3)]),(28,[]),(2,[(3,2,1)]),(25,[(3,3,0)]),(6,[(1,2,4),(3,1,5),(3,4,3)]),(29,[(0,4,3)]),(29,[(3,4,3)]),(6,[(1,1,4),(3,2,5),(3,4,3)]),(25,[(0,2,0)]),(25,[(3,3,1),(1,5,0)]),(10,[]),(6,[(2,0,2)]),(10,[(2,1,2)]),(6,[(2,0,1)]),(6,[(2,0,4)]),(6,[(0,0,4)]),(10,[(0,2,3)]),(6,[(1,2,1)]),(25,[(3,3,1),(2,2,4)]),(10,[(2,2,3)]),(10,[(3,2,3)]),(25,[(3,3,1),(0,2,0)]),(16,[(3,3,1)]),(23,[]),(8,[]),(6,[(0,0,2),(1,5,4)]),(25,[(0,3,2),(1,5,0)]),(16,[(3,3,0)]),(6,[(0,0,2),(3,5,4)]),(6,[(0,0,2),(3,5,3)]),(25,[(0,3,2),(1,3,2)]),(6,[(0,0,2),(1,0,4)]),(25,[(0,3,2),(1,3,0)]),(16,[(2,1,0)]),(25,[(0,3,2),(2,1,0)]),(6,[(0,0,2),(1,2,1)]),(6,[(0,0,2),(2,2,1)]),(16,[(1,4,0)]),(6,[(0,0,2),(1,2,4)]),(25,[(0,3,2),(1,2,0)]),(10,[(3,2,0)]),(6,[(0,0,2),(3,2,4)]),(6,[(0,0,2),(1,1,4)]),(10,[(3,3,0)]),(6,[(0,0,2),(3,1,4)]),(6,[(0,0,2),(3,4,3)]),(16,[(3,0,2)]),(25,[(1,3,2),(2,5,4)]),(6,[(1,0,2),(1,1,4)]),(25,[(1,3,2),(1,4,0)]),(6,[(1,0,2),(3,4,3)]),(25,[(2,3,2),(2,1,0)]),(14,[]),(6,[(2,0,2),(3,4,3)]),(6,[(3,0,2),(1,5,1)]),(16,[(2,3,0)]),(25,[(3,3,2),(2,3,0)]),(16,[(1,4,3)]),(6,[(3,0,2),(1,2,1)]),(25,[(3,3,2),(1,2,4)]),(6,[(3,0,2),(3,2,1)]),(6,[(3,0,2),(1,2,4)]),(25,[(3,3,2),(1,2,0)]),(16,[(3,4,0)]),(6,[(3,0,2),(3,2,4)]),(25,[(3,3,2),(3,2,0)]),(6,[(3,0,2),(0,1,4)]),(16,[(1,3,0)]),(6,[(3,0,2),(1,1,4)]),(25,[(3,3,2),(1,4,0)]),(6,[(3,0,2),(2,1,4)]),(6,[(3,0,2),(3,1,4)]),(6,[(3,0,2),(3,4,3)]),(25,[(0,3,4),(1,5,2)]),(25,[(0,3,4),(3,5,2)]),(6,[(0,0,1),(1,0,4)]),(25,[(0,3,4),(1,3,0)]),(25,[(0,3,4),(2,1,0)]),(25,[(0,3,4),(1,2,4)]),(25,[(0,3,4),(1,2,0)]),(6,[(0,0,1),(3,4,3)]),(6,[(1,0,1),(1,2,4)]),(25,[(1,3,4),(1,2,0)]),(6,[(1,0,1),(3,4,3)]),(10,[(0,1,0)]),(6,[(1,0,4),(1,2,1)]),(25,[(1,3,0),(1,2,4)]),(25,[(1,3,0),(0,2,5)]),(6,[(1,0,4),(3,2,5)]),(25,[(1,3,0),(3,2,5)]),(6,[(1,0,4),(3,1,5)]),(25,[(1,3,0),(3,4,5)]),(25,[(2,3,0),(1,5,2)]),(25,[(2,3,0),(3,5,2)]),(25,[(3,3,0),(3,5,2)]),(25,[(2,1,0),(1,5,3)]),(25,[(2,1,0),(0,2,4)]),(16,[(2,1,0),(1,4,3)]),(25,[(2,1,0),(2,2,4)]),(16,[(2,1,0),(3,4,3)]),(25,[(2,1,0),(3,2,4)]),(16,[(2,1,0),(1,4,0)]),(25,[(0,2,4),(1,2,4)]),(25,[(0,2,4),(1,2,0)]),(6,[(0,2,1),(3,4,3)]),(6,[(1,2,1),(0,0,5)]),(25,[(1,2,4),(1,3,5)]),(6,[(1,2,1),(3,0,5)]),(16,[(1,4,3),(3,3,5)]),(25,[(1,2,4),(3,3,5)]),(10,[(0,2,0)]),(10,[(0,3,0)]),(6,[(1,2,1),(1,1,4)]),(25,[(1,2,4),(0,5,0)]),(6,[(1,1,4),(3,2,5)]),(25,[(1,2,0),(3,4,5)]),(25,[(1,2,4),(3,5,0)]),(6,[(1,2,1),(0,5,3)]),(6,[(1,2,1),(3,4,3)]),(25,[(2,2,4),(1,2,0)]),(6,[(2,2,1),(1,1,4)]),(6,[(2,2,1),(3,1,4)]),(6,[(2,2,1),(3,4,3)]),(6,[(3,2,1),(3,5,0)]),(6,[(3,2,1),(3,4,3)]),(16,[(2,3,4),(3,0,2)]),(6,[(0,2,4),(1,5,1)]),(25,[(0,2,0),(1,5,4)]),(6,[(1,2,4),(0,0,5)]),(6,[(1,2,4),(3,1,5)]),(6,[(1,2,4),(3,4,3)]),(6,[(2,2,4),(1,5,1)]),(25,[(2,2,0),(1,5,4)]),(6,[(3,2,4),(3,5,0)]),(6,[(3,2,4),(1,5,1)]),(6,[(0,1,4),(1,2,5)]),(29,[]),(25,[(1,4,0),(0,2,5)]),(25,[(1,4,0),(3,2,5)]),(6,[(1,1,4),(3,4,3)]),(6,[(2,1,4),(1,5,2)]),(25,[(2,4,0),(1,5,2)]),(25,[(2,4,0),(3,5,2)]),(6,[(3,1,4),(1,5,2)]),(25,[(3,4,0),(3,5,2)]),(25,[(3,3,1)]),(26,[]),(16,[]),(25,[(0,3,2)]),(6,[(1,0,2)]),(25,[(1,3,2)]),(25,[(2,3,2)]),(6,[(3,0,2)]),(25,[(3,3,2)]),(6,[(0,0,1)]),(25,[(0,3,4)]),(6,[(1,0,1)]),(25,[(1,3,4)]),(6,[(1,0,4)]),(25,[(1,3,0)]),(25,[(2,3,0)]),(25,[(2,1,0)]),(6,[(0,2,1)]),(25,[(0,2,4)]),(25,[(1,2,4)]),(6,[(2,2,1)]),(25,[(2,2,4)]),(6,[(3,2,1)]),(16,[(3,4,3)]),(25,[(3,2,4)]),(6,[(0,2,4)]),(25,[(3,0,2)]),(6,[(1,2,4)]),(25,[(1,2,0)]),(6,[(2,2,4)]),(6,[(3,2,4)]),(6,[(0,1,4)]),(25,[(3,0,4)]),(6,[(1,1,4)]),(25,[(1,4,0)]),(6,[(2,1,4)]),(6,[(3,1,4)]),(6,[(3,4,3)]),(6,[]),(25,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,9,10,11,14,20,21,22,23,24,25,26,27,28,30,33,34,35,37,39,52,53,54,55,56,57,58,59,60,62],[0,4,8,12,13,15,16,17,18,19,29,31,32,36,38,40,41,42,43,44,45,46,47,48,49,50,51,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,1073741824,8589934592,17179869184,34359738368,137438953472,549755813888,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,16,256,4096,8192,32768,65536,131072,262144,524288,536870912,2147483648,4294967296,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 338 338 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,12,3,7,4,27,54,45,9,28,47,15,177,22],[32,48,130,10,26,49,71,6,13,72,64,17,205,83,163,127],[59,29,146,93,100,39,95,129,170,69,96,156,34,74,99,173],[52,63,176,86,131,193,196,300,41,53,70,98,150,169,172,5],[161,97,104,210,199,175,25,144,171,341,345,348,165,183,344,346],[349,51,66,88,112,180,339,343,351,357,190,198,340,342,358,359],[369,397,110,414,437,465,338,23,347,42,57,352,355,361,362,365],[367,370,373,385,386,387,388,394,399,407,409,410,412,413,415,418],[421,424,430,433,436,441,445,154,468,267,58,350,353,354,356,360],[368,371,372,375,377,379,382,390,393,396,103,398,107,402,405,411],[417,425,426,432,434,439,440,443,446,447,148,462,464,469,470,471],[164,167,168,178,529,268,11,38,61,363,364,374,376,378,380,381],[383,384,392,395,401,406,408,126,420,427,429,435,442,444,143,448],[449,450,452,453,454,456,457,461,463,466,467,389,186,484,499,506],[507,508,509,510,511,512,516,517,518,519,520,521,523,557,558,564],[264,299,46,366,91,111,116,416,422,423,136,431,438,458,460,181],[400,404,419,428,474,216,476,220,480,481,482]]
def stop_d_5 : List (List Nat) := [[w0,w1,w2,w26,w248,w59],[w0,w1,w2,w26,w249,w59],[w250,w1,w26,w114,w62,w135],[w251,w0,w1,w252,w62,w253],[w254,w0,w1,w2,w26,w62],[w254,w0,w1,w26,w114,w62],[w251,w0,w1,w26,w248,w62],[w5,w0,w1,w26,w255,w256],[w0,w1,w2,w26,w248,w257],[w47,w0,w1,w2,w255,w256],[w258,w1,w2,w26,w62,w135],[w0,w1,w2,w26,w248,w259]]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [224]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 12 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w260,w0,w1,w2,w26,w62],[w261,w97,w1,w2,w26,w62,w135],[w262,w0,w1,w2,w26,w62,w253],[w146,w97,w0,w1,w2,w62,w253],[w263,w0,w1,w2,w26,w62,w253],[w97,w0,w1,w2,w252,w62,w253],[w264,w83,w0,w1,w2,w26,w59],[w250,w0,w1,w2,w26,w62,w59],[w250,w0,w1,w2,w26,w59],[w264,w83,w0,w1,w2,w26],[w87,w0,w1,w26,w114,w59,w253],[w261,w0,w1,w2,w26,w114,w59],[w0,w1,w2,w26,w252,w59,w253],[w0,w1,w2,w265,w26,w59,w253],[w266,w0,w1,w2,w114,w59,w253],[w0,w1,w2,w26,w267,w59,w253],[w0,w1,w2,w26,w268,w114,w59],[w264,w0,w1,w2,w26,w114,w59],[w251,w1,w26,w114,w62,w135,w253],[w5,w1,w26,w268,w114,w62,w135],[w261,w5,w1,w26,w114,w62,w135],[w250,w1,w2,w26,w62,w135],[w228,w250,w1,w2,w26,w62],[w5,w269,w26,w114,w62,w253],[w5,w269,w2,w26,w62,w140,w253],[w99,w251,w0,w26,w114,w62,w253],[w99,w270,w0,w2,w26,w62,w253],[w251,w0,w1,w2,w26,w268,w62],[w271,w251,w0,w1,w2,w26,w62],[w87,w251,w0,w1,w26,w62,w253],[w261,w251,w0,w1,w2,w26,w62],[w146,w5,w0,w1,w114,w62,w253],[w5,w0,w1,w252,w114,w62,w253],[w272,w0,w1,w2,w26,w62,w253],[w250,w0,w1,w2,w26,w114,w62],[w5,w0,w1,w2,w26,w248,w62],[w271,w251,w0,w1,w26,w114,w62],[w251,w0,w1,w26,w255,w62,w253],[w273,w251,w0,w1,w26,w62,w253],[w251,w0,w1,w26,w268,w114,w62],[w261,w251,w0,w1,w26,w114,w62],[w5,w0,w1,w26,w255,w268,w62],[w272,w0,w1,w26,w114,w62,w253],[w274,w0,w1,w26,w114,w62,w253],[w273,w5,w0,w1,w26,w268,w62],[w5,w0,w1,w26,w114,w62,w256],[w250,w0,w1,w26,w114,w62],[w5,w0,w1,w26,w248,w114,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 12) (nx := stop_x_5) (decHints stop_P 181 [1090506783811822098,2387265473223999732,17586030034845705419,16304477755500822541,12894547775821463792,12822331023121533106,17358222394024718338,14647081167962039314,16155259600868942539,15785137425741963331,298066667558011103,298066612006555394,17477063547508697899,2288374028854943757,1081104707658231811,2391233470749616319,225111760657453279]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w42,w250,w0,w1,w26,w62],[w250,w0,w1,w2,w26,w62,w86],[w261,w270,w0,w1,w2,w26,w62],[w0,w275,w1,w2,w26,w62,w253],[w250,w0,w1,w2,w26,w62,w140],[w276,w277,w0,w2,w26,w62,w253],[w278,w277,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w279,w62],[w0,w1,w2,w280,w281,w86,w253],[w282,w0,w1,w2,w281,w86,w253],[w0,w1,w2,w283,w281,w62,w86],[w261,w0,w1,w2,w281,w62,w86],[w0,w1,w2,w281,w62,w284],[w0,w1,w2,w279,w281,w62],[w149,w13,w0,w1,w26,w62,w253],[w13,w0,w1,w2,w26,w248,w62],[w30,w13,w0,w1,w252,w62,w253],[w285,w0,w1,w2,w26,w62,w253],[w0,w286,w1,w2,w26,w62,w253],[w261,w0,w183,w1,w2,w26,w62],[w149,w272,w0,w1,w26,w62,w253],[w261,w149,w13,w0,w1,w26,w62],[w287,w0,w1,w2,w62,w288,w253],[w149,w209,w0,w1,w26,w62,w253],[w209,w0,w1,w265,w26,w62,w253],[w289,w0,w2,w26,w62,w257,w253],[w261,w0,w1,w2,w26,w114,w257],[w47,w1,w2,w268,w114,w62,w135],[w261,w47,w1,w2,w114,w62,w135],[w261,w30,w47,w1,w2,w62,w135],[w99,w290,w0,w2,w26,w62,w253],[w149,w47,w0,w1,w114,w62,w253],[w47,w0,w1,w265,w114,w62,w253],[w291,w0,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w248,w62],[w47,w0,w1,w2,w255,w268,w62],[w291,w0,w1,w2,w114,w62,w253],[w292,w0,w1,w2,w114,w62,w253],[w273,w47,w0,w1,w2,w268,w62],[w47,w0,w1,w2,w114,w62,w256],[w47,w0,w1,w2,w248,w114,w62],[w261,w290,w0,w1,w2,w26,w62],[w0,w293,w1,w2,w26,w62,w253],[w294,w0,w295,w2,w26,w62,w253],[w131,w1,w2,w26,w268,w62,w135],[w296,w0,w1,w26,w114,w62,w253],[w0,w1,w297,w26,w268,w114,w62],[w261,w0,w1,w297,w26,w114,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 12) (nx := stop_x_5) (decHints stop_P 118 [17600648844288074786,14636770317283897613,3391972155624591583,17994993783048121260,17828696564899421104,13093575721922584845,13382640771965958576,16842072116535472377,81310467313077104,734665022736829967,1522462020314537223,12692309366146008336,491734298322289138,2150187622643851180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w2,w26,w298,w268,w62],[w261,w0,w1,w2,w26,w298,w62],[w0,w1,w2,w26,w248,w62,w135],[w261,w237,w1,w2,w26,w62,w135],[w299,w0,w1,w2,w138,w26,w62],[w261,w0,w1,w2,w138,w26,w62],[w133,w30,w0,w1,w2,w300,w62],[w261,w133,w30,w0,w1,w2,w62],[w99,w0,w2,w26,w301,w62,w253],[w0,w1,w2,w26,w301,w268,w62],[w261,w0,w1,w2,w26,w301,w62],[w228,w0,w1,w2,w26,w248,w62],[w237,w269,w2,w26,w62,w253],[w146,w0,w269,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w248,w62],[w0,w1,w2,w26,w255,w259,w253],[w261,w0,w1,w2,w26,w114,w259],[w302,w0,w1,w2,w26,w62,w253],[w131,w0,w1,w2,w26,w62,w256],[w131,w0,w1,w2,w26,w248,w62],[w0,w1,w2,w26,w255,w303,w253],[w149,w154,w0,w1,w26,w62,w253],[w154,w0,w1,w2,w26,w248,w62],[w304,w0,w1,w2,w26,w253],[w0,w1,w2,w26,w255,w256],[w305,w0,w1,w2,w26,w248,w62],[w306,w0,w1,w2,w26,w248,w62],[w258,w0,w1,w2,w26,w62],[w307,w0,w1,w2,w308,w26,w253],[w146,w307,w0,w1,w2,w26,w253],[w146,w309,w0,w1,w2,w62,w253],[w0,w1,w2,w308,w310,w62,w253],[w146,w311,w0,w1,w26,w62,w253],[w0,w1,w312,w26,w252,w62,w253],[w149,w313,w0,w1,w26,w62,w253],[w149,w314,w0,w1,w26,w62,w253],[w315,w149,w0,w1,w2,w62,w253],[w0,w1,w2,w265,w310,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 12) (nx := stop_x_5) (decHints stop_P 81 [8746272005729712,3316103980704521121,1010247922307227733,8072456063454740492,15199913716876489184,17487524692220764171,16289837471238238733,3989169371218416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 134 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w2,w26,w114,w62,w316,w253],[w16,w0,w2,w26,w59,w253],[w16,w83,w0,w2,w26,w253],[w16,w0,w2,w26,w255,w114,w62,w253],[w136,w16,w0,w2,w26,w114,w62,w253],[w0,w2,w317,w26,w62,w253],[w16,w0,w2,w26,w318,w62,w253],[w146,w16,w0,w2,w26,w62,w253],[w16,w0,w2,w26,w147,w62,w253],[w319,w0,w2,w26,w62,w253],[w16,w107,w2,w26,w62,w253],[w16,w0,w2,w26,w252,w62,w253],[w0,w2,w26,w320,w62,w253],[w16,w0,w2,w26,w321,w62,w253],[w149,w16,w0,w2,w26,w62,w253],[w16,w0,w2,w92,w26,w62,w253],[w322,w0,w2,w26,w62,w253],[w16,w0,w2,w265,w26,w62,w253],[w23,w0,w2,w26,w59,w253],[w23,w83,w0,w2,w26,w62,w253],[w23,w83,w0,w2,w26,w253],[w261,w323,w0,w1,w2,w26,w62],[w97,w1,w2,w26,w62,w135,w253],[w99,w97,w0,w2,w26,w62,w253],[w97,w0,w1,w2,w26,w62,w86,w253],[w87,w97,w0,w1,w2,w26,w62,w253],[w261,w97,w0,w1,w2,w26,w62],[w83,w0,w1,w2,w26,w59,w253],[w261,w5,w0,w1,w2,w26,w62,w59],[w261,w5,w0,w1,w2,w26,w59],[w264,w5,w0,w1,w2,w26,w62,w59],[w324,w0,w1,w2,w26,w59],[w264,w5,w0,w1,w2,w26,w59],[w99,w0,w2,w26,w59,w253],[w0,w1,w2,w26,w114,w62,w59,w253],[w87,w0,w1,w2,w26,w59,w253],[w192,w0,w1,w2,w26,w59,w253],[w261,w0,w1,w2,w26,w59],[w325,w0,w2,w26,w59,w253],[w0,w1,w2,w26,w114,w59,w253],[w266,w0,w1,w2,w26,w59,w253],[w264,w0,w1,w2,w26,w59],[w83,w324,w0,w1,w2,w26,w62],[w261,w83,w5,w0,w1,w2,w26],[w83,w5,w326,w0,w1,w2,w26],[w83,w324,w0,w1,w2,w26],[w83,w0,w1,w2,w26,w114,w253],[w5,w1,w2,w20,w26,w62,w140,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 1709 [17551425010373303947,1809058483844938107,12336380940319878033,2167397255785537899,2603412792356770085,2387489594770866990,3770995794641085003,2469417650999285061,2457587863953679412,2609521808312574181,17357641184170615890,12802374619456659426,4991471990184231330,4846791580067382597,4991417843599099205,16364794968183976373,3595038126224262465,1309177375373345825,3117128814934039329,16222267266055606827,3460089127386657457,3595038136114431299,12757615047797236004,2010031385687565588,3112747290542990613,16508871645006287539,5886738136407364022,6135401199359370578,6134662640539185890,1954814224575372066,12980543024321028599,2393411474639889074,7125348074501837092,16512891009472025889,2676583375716436881,7084533114850095691,4806097273692185126,2171900563429635397,2499812456490216219,1316216939708789265,9308749229635361,11607794243725241131,1532704583414101178,4837394994344234529,2671392194664010050,16507130679841336139,2186861882134466623,6052868059910851355,13190527922192718676,1234568056130314929,2181190557045535154,4766024814606689362,3757183936489513538,5972418676826329652,5766036067363107342,5932440436206527813,3373729513550791476,2892229346417918476,6000295456210543912,2469417235200103746,9810022260372939333,3954796277998347554,2455072229313237540,154284313961045542,2613816362635763986,16393962480029893646,2266170371116058688,451842131845189659,6224280353826419808,9995720176460931,3607188748349161263,445332112468472674,2475644988512272866,3521641950033871376,1532672006542213672,5900428150298592014,5819510469448548577,6126036802588528645,801836463992341300,1089607146017857106,5526018045141729524,1307203937443795010,2644776338625662754,1021612612386565668,17586539992687198756,5529346334066520384,2676304958673146434,2684800846060138020,4775261343151170596,3038322547069658197,2382934446425895466,4822565695231511362,2617227056079843551,5900849100136582674,10398777678954894420,6634185388776698627,2501276801689456732,2383269716453573443,1885352457004236895,5626174744699080931,3551983399516456386,11664620045104632308,2390884813928444322,2369211030487245089,1302352016471429649,1316492705037095470,143577334120845854,16227652935995380196,4910094267468427343,140471562003517761,2735304629050144836,16078202492514447778,3551983399516455232,11664620045104632308,16222291330159915426,16221439334008565282,1360722889914061088,4701515985827540498,3183796799413558802,4846750971488125729,17441968441227945130,6072298379376192962,3395910056323265550,3373802085188636460,1004340101458956892,1004353449842974772,1126564072532353076,15051718184027890724,17096231812117700622,9574825874088514,4982164463475904994,3183775711681003749,4779495837323765054,2469417234324530213,11462065722884675,17086661982062521860,247485696]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w261,w5,w1,w2,w20,w26,w62],[w5,w1,w26,w114,w62,w135,w253],[w261,w5,w1,w2,w26,w62,w135],[w228,w99,w5,w2,w26,w62,w253],[w228,w261,w5,w1,w2,w26,w62],[w327,w0,w2,w26,w62,w253],[w5,w269,w2,w26,w62,w253],[w99,w5,w0,w26,w114,w62,w253],[w99,w5,w0,w2,w26,w62,w140,w253],[w251,w0,w1,w2,w26,w114,w62,w253],[w251,w0,w1,w2,w26,w62,w253],[w5,w0,w1,w26,w114,w62,w86,w253],[w87,w5,w0,w1,w26,w114,w62,w253],[w5,w0,w1,w2,w26,w62,w143,w253],[w136,w5,w0,w1,w2,w26,w62,w253],[w5,w0,w1,w2,w26,w268,w114,w62],[w261,w5,w0,w1,w2,w26,w114,w62],[w251,w0,w1,w26,w114,w62,w253],[w5,w0,w1,w26,w255,w114,w62,w253],[w5,w0,w1,w26,w114,w62,w143,w253],[w136,w5,w0,w1,w26,w114,w62,w253],[w273,w5,w0,w1,w26,w114,w62,w253],[w5,w0,w1,w26,w268,w114,w62],[w261,w5,w0,w1,w26,w114,w62],[w261,w42,w5,w0,w1,w26,w62],[w66,w0,w1,w2,w26,w62,w86,w253],[w66,w0,w1,w2,w26,w62,w253],[w146,w5,w0,w1,w2,w26,w62,w253],[w261,w5,w0,w1,w2,w26,w62,w86],[w5,w0,w1,w2,w26,w252,w62,w253],[w270,w0,w1,w2,w26,w62,w140,w253],[w270,w0,w1,w2,w26,w62,w253],[w149,w5,w0,w1,w2,w26,w62,w253],[w261,w5,w0,w1,w2,w26,w62,w140],[w277,w0,w1,w2,w26,w62,w253],[w5,w0,w1,w2,w265,w26,w62,w253],[w5,w250,w0,w1,w2,w26,w62],[w250,w0,w1,w2,w26,w62],[w146,w0,w1,w2,w20,w26,w62,w253],[w0,w1,w2,w20,w26,w252,w62,w253],[w261,w166,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w328,w62,w253],[w0,w1,w148,w20,w26,w62,w140,w253],[w149,w0,w1,w20,w26,w62,w140,w253],[w149,w0,w1,w20,w26,w62,w253],[w0,w1,w2,w329,w26,w62,w140,w253],[w261,w0,w1,w2,w20,w26,w62,w140],[w65,w261,w0,w1,w2,w20,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 1022 [7927739437771916612,3674993602746135603,18150055379021082680,12989559231713639202,1946752071959331068,4841093450005007104,842396478764417038,5525930692866067403,9598802253762704644,2507321060495482032,2449995638650306587,6561230845347492388,4829022959127633954,3463291263389019649,5998870867386565636,4630509933519196395,16956066156463581952,235105497031553216,239875242057978163,229889211380204318,4630509881436160053,17654327489910226688,2590417727453697037,16713813022770694915,17349071053933556195,4548267060704031757,4837044086069529363,70724935261119154,1022565607259767844,2283785207965352516,12691182285464994593,13060213829862504632,2532482180756755967,2257414517634102155,6845800244502793680,5405764315457391126,3160924247849738497,8499940805977699391,2257979355461579307,10080197199536459269,882950756629016802,4503467917671184568,10375162787999483379,11957773036246042098,10306684057931416463,112353278917390900,17297808708622879583,16072834832121525261,17462981002193325888,9507347753746522021,17297801217663043762,5827415128384996621,4679489137888469184,17626565634729073444,16159285857296192781,5949551993089098256,1514097270843523076,3469194413242130452,14034416645137282048,1113709768569990946,4562978000666168094,1004307126762516506,18396966073291762517,2756050199822273285,19140582169436683,2382969494940288804,9869630662579674504,1572513292218268450,1300155668344277520,6640928047661560818,5152644644214988852,153430259463880771,1004454619412045746,2488340534851043493,13677662908902825052,2493855228921777666,4755536491121484500,4675370773202566946,5630715878146189759,1303038798919967781,2509676793782467455,17456783584679699892,15320108222407435333,17593662991586685522,556180010998166691,801203617787936800,1216007102016005186,12745310864964803329,6773851462378203028,73198963881214114,8349776148428620302,630587858056251904,11534849]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w261,w0,w1,w2,w220,w26,w62],[w330,w0,w2,w26,w62,w253],[w99,w6,w0,w26,w114,w62,w253],[w99,w6,w0,w2,w26,w62,w140,w253],[w6,w154,w1,w26,w114,w62,w253],[w6,w0,w1,w26,w268,w114,w62],[w261,w6,w0,w1,w26,w114,w62],[w261,w42,w6,w0,w1,w26,w62],[w146,w6,w0,w1,w2,w26,w62,w253],[w6,w0,w1,w2,w26,w252,w62,w253],[w0,w1,w2,w331,w26,w62,w140,w253],[w261,w6,w0,w1,w2,w26,w62,w140],[w0,w1,w2,w26,w281,w62,w86,w253],[w0,w1,w2,w202,w281,w62,w253],[w0,w1,w2,w281,w62,w140,w253],[w65,w0,w1,w2,w281,w62,w253],[w192,w0,w1,w2,w281,w62,w253],[w0,w1,w2,w26,w283,w281,w62],[w261,w0,w1,w2,w26,w281,w62],[w0,w1,w2,w281,w62,w86,w253],[w87,w0,w1,w2,w281,w62,w253],[w0,w1,w2,w280,w281,w62,w253],[w0,w1,w2,w281,w62,w288,w253],[w282,w0,w1,w2,w281,w62,w253],[w332,w0,w1,w2,w281,w62,w253],[w0,w1,w2,w283,w281,w62],[w261,w0,w1,w2,w281,w62],[w0,w1,w2,w26,w114,w62,w234,w253],[w30,w0,w1,w2,w26,w62,w234,w253],[w333,w0,w1,w2,w26,w62,w253],[w228,w261,w13,w1,w2,w26,w62],[w13,w0,w1,w2,w26,w62,w143,w253],[w136,w13,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w26,w268,w114,w62],[w261,w13,w0,w1,w2,w26,w114,w62],[w13,w0,w1,w2,w26,w62,w137,w253],[w30,w87,w13,w0,w1,w26,w62,w253],[w261,w30,w13,w0,w1,w2,w26,w62],[w0,w334,w1,w2,w26,w62,w86,w253],[w146,w13,w0,w1,w2,w26,w62,w253],[w261,w13,w0,w1,w2,w26,w62,w86],[w13,w0,w1,w2,w26,w252,w62,w253],[w0,w1,w2,w26,w195,w62,w253],[w13,w0,w1,w2,w26,w321,w62,w253],[w0,w183,w1,w2,w26,w62,w140,w253],[w0,w183,w1,w2,w26,w62,w253],[w13,w0,w1,w148,w26,w62,w140,w253],[w149,w13,w0,w1,w2,w26,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 1103 [12826891671813907170,3476815325098410565,3463286668515270676,311965808592958723,4630509933519196244,16956100241844136704,1009666147744658096,16158985869208002054,10030607292922076850,2162341358256524802,144150381038805100,2513043785269784066,2368928592160993760,6782422010624413216,570554936589550732,4616201801551709188,486678397163819231,12990831634822994544,14126397348623192248,13585965463238478662,18166970117112138635,5238936187271952519,531696751819846795,824360425426744071,5238892229043993015,8120188504287513483,12732283668504558007,11004339499674152960,5116357682893785972,14463199201769649940,8122390626636101819,12837992010572306199,11230811085099204021,11172214318673337307,16839560154902804443,12788453876658400688,1851611234300901808,13092168339767800475,12750889022545834537,14156110000346673396,1226962002170093641,12986490940767346224,18176258924900289352,6200891947927170184,10055301442360631108,813334088206486427,13218261767034550667,12734134417022891072,12973519275051334073,17753435188663202624,10428283161536040693,812552334504308916,14461262601010592831,13189648551118944443,5238966116235067872,1100909419321575179,824356536719904630,13383511408308362103,7785391746967974984,13310874342313210036,795763229736028336,8697260908880115855,5155382111435977780,13230180487041912643,15264737200533191624,13670407799821988019,13670040849402934717,13095827515979445693,11186619711998385021,11230741463289289627,13382936371600006107,15811253724824582589,13383512517032918623,11200653531387987705,16840167437410540356,5461100245624462144,12996056308576961972,5408610146589558597,17993188990228843279,795806928076043440,3175495273739481271,5954149403508752,1301857024691273793,747842737021378891,12745843484280488027,16101971549668451765,144495300474698848,17807234945491449243,3080306671494693490,17714293412313786048,3009916585917215315,4945304304113168608,1661257751076174111,18115622953940527,8133362338947528588,306807872931309299,2591244479927339012,14966043341127953480,3152309049004289058,2594145755024310308,2378476470154478592,18140495274897969440,2094579782580756411,16833603592029]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w149,w13,w0,w1,w26,w62,w140,w253],[w149,w13,w0,w1,w26,w62,w253],[w261,w13,w0,w1,w2,w26,w62,w140],[w335,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w92,w26,w62,w253],[w65,w261,w13,w0,w1,w2,w26,w62],[w287,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w265,w26,w62,w253],[w127,w336,w0,w2,w26,w62,w253],[w99,w0,w2,w337,w26,w62,w253],[w0,w1,w2,w337,w26,w62,w140,w253],[w261,w0,w1,w2,w337,w26,w62],[w209,w0,w1,w2,w26,w62,w140,w253],[w192,w209,w0,w1,w2,w26,w62,w253],[w261,w209,w0,w1,w2,w26,w62],[w99,w47,w0,w2,w26,w62,w257,w253],[w338,w47,w0,w2,w26,w62,w257,w253],[w261,w47,w0,w1,w2,w26,w62,w257],[w261,w47,w0,w1,w2,w26,w257],[w0,w1,w2,w26,w114,w62,w257,w253],[w87,w0,w1,w2,w26,w257,w253],[w339,w0,w1,w2,w26,w62,w253],[w261,w0,w1,w2,w26,w257],[w261,w336,w47,w0,w1,w2,w26],[w47,w1,w2,w26,w114,w62,w135,w253],[w47,w1,w2,w114,w62,w135,w253],[w30,w47,w1,w2,w62,w135,w253],[w47,w1,w2,w26,w135,w86,w253],[w87,w47,w1,w2,w26,w135,w253],[w261,w47,w1,w2,w26,w62,w135],[w228,w99,w47,w2,w26,w62,w253],[w228,w261,w47,w1,w2,w26,w62],[w47,w289,w0,w2,w26,w62,w253],[w289,w0,w2,w26,w62,w253],[w99,w47,w0,w2,w26,w114,w62,w253],[w99,w47,w0,w2,w114,w62,w253],[w99,w30,w47,w0,w2,w62,w253],[w99,w47,w0,w2,w26,w62,w86,w253],[w99,w47,w0,w2,w26,w62,w140,w253],[w47,w0,w1,w2,w114,w62,w140,w253],[w192,w47,w0,w1,w2,w114,w62,w253],[w47,w0,w1,w2,w26,w62,w143,w253],[w136,w47,w0,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w268,w114,w62],[w261,w47,w0,w1,w2,w26,w114,w62],[w47,w0,w1,w2,w255,w114,w62,w253],[w47,w0,w1,w2,w114,w62,w143,w253],[w136,w47,w0,w1,w2,w114,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 900 [12682741121262883188,12254678822698734258,17424943524600475741,17862393710748989197,16077038366592636685,4899989238000339568,76561967615779328,802353359220744715,4758938778998612574,19459998836969995,442427104708132932,824403939311034385,17505508640980467773,16595871542570008800,12877007756427682768,14343386358895501890,16096114216359764162,377742775008832624,733528213224964101,9763667600150017,6774539877492983339,7502733397828305410,5712345813669180404,14480247695245637184,292210609355761252,10106680371354907204,76105201052034188,6039624399815439669,3080545855294177107,2384623410006155867,13024659213962595170,3470248360377335329,1509163341552836662,2419032322609419458,4612039030726566561,8133554665945047043,3317185556010688544,2387225759486840841,5409404936160095777,1310004413930940610,2441277283733070113,7083056432079577377,16096444167758901471,4839335376411700592,1029271024909531011,16079242529058558731,4048463446129815680,4126304658337055758,12408814662586609209,6540602889612107331,10719908052065686722,14219471178410171971,800238627641509306,12408815754300599307,5886738124143111244,1031428446201206608,1955314688905773907,10092044557676241410,7004831121775140898,2188859846913359973,7590730200301463125,16154520577912102086,364428794157600784,7281957669238552112,7975881550799767126,7137842230896631392,3991893759392900928,7391326779569227334,7394145387986083741,3906419979745093171,76658010659964516,13137911740044668934,3694345225359421240,7102724926813895126,2499499214927757570,156233520545693104,11341023405235246324,476653500996777295]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w273,w47,w0,w1,w2,w114,w62,w253],[w47,w0,w1,w2,w268,w114,w62],[w261,w47,w0,w1,w2,w114,w62],[w261,w30,w47,w0,w1,w2,w62],[w290,w0,w1,w2,w26,w62,w86,w253],[w290,w0,w1,w2,w26,w62,w253],[w146,w47,w0,w1,w2,w26,w62,w253],[w261,w47,w0,w1,w2,w26,w62,w86],[w0,w295,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w252,w62,w253],[w340,w0,w1,w2,w26,w62,w140,w253],[w149,w47,w0,w1,w2,w26,w62,w253],[w261,w47,w0,w1,w2,w26,w62,w140],[w47,w0,w1,w2,w265,w26,w62,w253],[w261,w0,w1,w341,w2,w26,w62],[w261,w168,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w224,w62,w86,w253],[w261,w0,w1,w2,w26,w43,w62,w86],[w149,w0,w1,w2,w26,w43,w62,w253],[w0,w1,w2,w265,w26,w43,w62,w253],[w0,w1,w2,w342,w26,w62,w253],[w343,w0,w1,w2,w26,w62,w253],[w131,w1,w2,w26,w114,w62,w135,w253],[w0,w1,w297,w26,w114,w62,w253],[w226,w0,w1,w26,w114,w62,w253],[w133,w0,w1,w2,w114,w62,w253],[w0,w1,w2,w26,w298,w114,w62,w253],[w0,w1,w2,w26,w298,w62,w253],[w344,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w268,w114,w62,w135],[w261,w0,w1,w2,w26,w114,w62,w135],[w237,w1,w2,w26,w62,w135,w253],[w0,w1,w2,w138,w26,w62,w253],[w133,w30,w0,w1,w2,w62,w253],[w261,w30,w0,w1,w2,w26,w62,w135],[w107,w1,w2,w26,w135,w253],[w261,w0,w1,w297,w2,w26,w62],[w261,w226,w0,w1,w2,w26,w62],[w133,w0,w1,w2,w345,w26,w62,w253],[w0,w1,w2,w345,w26,w62,w253],[w133,w0,w1,w2,w26,w300,w62],[w261,w133,w0,w1,w2,w26,w62],[w99,w0,w2,w217,w26,w62,w253],[w261,w0,w1,w2,w217,w26,w62],[w261,w0,w1,w346,w2,w26,w62],[w99,w0,w2,w347,w26,w62,w253],[w261,w0,w1,w2,w347,w26,w62],[w228,w99,w0,w2,w26,w114,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 1050 [5736851791720169151,15793475857651988342,18283965954973032206,11346834627913301796,15442655079297934882,10127600944015857865,3405884732793045570,2716275367531301064,7076546868626492494,297521988694802655,1297335901615031360,16112133415098947873,12703278376327641472,17593534932834066450,10718761424173867905,8232582545371304084,14525455842049921056,2337995481738556612,193692382256890487,9286153140163772223,9094072222513866,135742354991937823,3980389060444642,144678276038795297,1009054815520686670,145245486759075650,288318475108106279,2585189473650372097,175081842385424394,12693677097745530372,5692673092338190520,4126479526584791895,17371582106105488420,18194788426566314630,3463796028818382980,16188784813837385742,3536525773817460913,3678108512000292721,6931891998092325143,18634351503306516,9286144479046196996,148691571074728254,3747005874365735186,292174384507781632,16281040627402019134,17331807057391972943,3428630241746032498,9579913186843263731,6125177651554921456,244605114799632612,3920716979333238328,9237799279811101731,2378482386158489619,8069221402548501280,13186456436009542730,18425214788336579044,18045643338682660004,6063475855900979252,2180272413258957394,2651252612808199346,3621497505224860722,6778635700042154722,55184557657293860,5693711979681096673,1009088899881951560,54289558612739508,4890979582020289550,3472682947310727648,3314933000665317378,2871990185448308994,12876562851614007722,9060599760525340189,2770033598448759274,72359342791665377,1162211364253516107,79463293964797771,288260084675722753,1360210649883545089,2499498961456455696,2801256835316719840,4891227103979118816,8134082572996198912,72365530878644260,1157710995884687377,279788468381802753,2378481291487219969,1275461526201827632,26]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w1,w2,w26,w301,w114,w62,w253],[w0,w1,w2,w26,w301,w62,w253],[w228,w154,w1,w2,w26,w114,w62,w253],[w228,w0,w1,w2,w26,w268,w114,w62],[w228,w261,w0,w1,w2,w26,w114,w62],[w0,w1,w235,w26,w114,w62,w253],[w0,w1,w2,w26,w348,w62,w253],[w236,w0,w1,w26,w114,w62,w253],[w0,w1,w2,w190,w114,w62,w253],[w30,w0,w1,w2,w190,w62,w253],[w349,w0,w1,w2,w26,w190,w62,w253],[w349,w0,w1,w2,w26,w62,w253],[w350,w0,w1,w2,w26,w62,w253],[w351,w0,w1,w2,w26,w62,w253],[w204,w0,w1,w2,w308,w26,w86,w253],[w146,w204,w0,w1,w2,w26,w86,w253],[w0,w269,w2,w26,w114,w62,w253],[w30,w0,w269,w2,w26,w62,w253],[w0,w269,w2,w26,w62,w86,w253],[w0,w269,w2,w26,w62,w140,w253],[w65,w0,w269,w2,w26,w62,w253],[w99,w0,w29,w26,w114,w62,w253],[w99,w0,w29,w2,w26,w62,w140,w253],[w99,w131,w0,w2,w26,w114,w62,w253],[w99,w237,w0,w2,w26,w62,w253],[w99,w30,w0,w2,w26,w62,w140,w253],[w99,w238,w0,w2,w26,w62,w253],[w99,w0,w2,w308,w26,w62,w253],[w99,w146,w0,w2,w26,w62,w253],[w99,w0,w2,w26,w147,w62,w253],[w99,w0,w2,w352,w26,w62,w253],[w99,w149,w0,w2,w26,w62,w253],[w99,w353,w0,w2,w26,w62,w253],[w99,w0,w2,w92,w26,w62,w253],[w261,w129,w0,w1,w2,w26,w62],[w261,w0,w1,w29,w2,w26,w62,w142],[w0,w1,w2,w26,w114,w62,w142,w253],[w0,w1,w29,w26,w114,w62,w86,w253],[w0,w1,w29,w2,w114,w62,w140,w253],[w0,w1,w29,w2,w26,w62,w143,w253],[w136,w0,w1,w29,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w268,w114,w62],[w261,w0,w1,w29,w2,w26,w114,w62],[w0,w1,w29,w114,w62,w86,w253],[w0,w1,w29,w2,w268,w114,w62],[w261,w0,w1,w29,w2,w114,w62],[w0,w1,w29,w114,w62,w140,w253],[w0,w1,w29,w26,w268,w114,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 827 [628448039861514018,2310946527998133280,18424807854948229920,3102898446724554793,12688244320365899778,12865705854373920802,2162306181487403781,5035041985080082438,2306421356893971424,3882175310196520160,224620390147208707,153982223106989571,2320726137123112030,144168927514071776,1225157485883715073,145080567898964736,229124127196315950,16308313750912771,13420168466570019588,8020914522118885381,3521878685345140237,4522154154757635,17296318473449794821,18173133972661461222,295549859707032849,5856615815704878849,17896759578584854529,3535433395228238192,4954231581853290083,3472328572283588199,13042795678500155460,28716868416050462,16236885201480728580,17669985646367778128,3965753782747661,6297158453866534613,1155759541959385350,6080158633126073358,74556788596293700,16158920222987656815,16145472902595150096,11627732653783929651,3892593182094921984,16147339873624265952,1158234621563916354,7876814302798611920,7295901783037378785,279617494939926800,2163416945960435201,1009105426976882785,147565459890398434,2468221094286204992,13942021854195491909,4615951024284893446,1594309521820749632,20763861117155008,2945407142777077987,986303367994071808,16150717928976072923,13853143785160310880,33343937908710921,533644077877904247,820261903923595040,28850]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w261,w0,w1,w29,w26,w114,w62],[w354,w0,w1,w2,w26,w62,w86,w253],[w354,w0,w1,w2,w26,w62,w253],[w146,w0,w1,w29,w2,w26,w62,w253],[w261,w0,w1,w29,w2,w26,w62,w86],[w0,w1,w2,w26,w355,w62,w253],[w0,w1,w29,w2,w26,w252,w62,w253],[w356,w0,w1,w2,w26,w62,w140,w253],[w356,w0,w1,w2,w26,w62,w253],[w149,w0,w1,w29,w2,w26,w62,w253],[w261,w0,w1,w29,w2,w26,w62,w140],[w0,w1,w2,w357,w26,w62,w253],[w0,w1,w29,w2,w265,w26,w62,w253],[w0,w1,w2,w26,w114,w62,w259,w253],[w131,w0,w1,w2,w26,w255,w62,w253],[w131,w0,w1,w2,w26,w62,w143,w253],[w136,w131,w0,w1,w2,w26,w62,w253],[w273,w131,w0,w1,w2,w26,w62,w253],[w131,w0,w1,w2,w26,w268,w114,w62],[w131,w0,w1,w2,w26,w268,w62],[w261,w131,w0,w1,w2,w26,w114,w62],[w0,w1,w2,w26,w114,w62,w303,w253],[w154,w0,w1,w2,w26,w255,w62,w253],[w154,w0,w1,w2,w26,w62,w143,w253],[w136,w154,w0,w1,w2,w26,w62,w253],[w273,w154,w0,w1,w2,w26,w62,w253],[w154,w0,w1,w2,w26,w268,w114,w62],[w261,w154,w0,w1,w2,w26,w114,w62],[w358,w0,w1,w2,w26,w62,w253],[w146,w0,w1,w2,w114,w62,w253],[w0,w1,w2,w26,w359,w62,w253],[w360,w1,w2,w26,w114,w62,w253],[w107,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w252,w114,w62,w253],[w136,w87,w0,w1,w2,w26,w253],[w361,w0,w1,w2,w26,w62,w253],[w149,w0,w1,w26,w114,w62,w253],[w0,w1,w2,w26,w362,w62,w253],[w196,w1,w2,w26,w114,w62,w253],[w0,w1,w265,w26,w114,w62,w253],[w136,w192,w0,w1,w2,w26,w253],[w0,w1,w2,w26,w255,w143,w253],[w0,w1,w2,w26,w255,w268,w62],[w149,w0,w1,w2,w26,w62,w253],[w146,w0,w1,w2,w26,w62,w253],[w136,w273,w0,w1,w2,w26,w253],[w363,w1,w2,w26,w114,w62,w253],[w273,w0,w1,w2,w26,w268,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 802 [14348476538383659746,18652269906129961,1234004998455689284,795804526768833330,16439303229068308512,8233710425380291585,35039378590011616,2312281887820750887,9113716593267424,4630866072789452551,1215992128702872672,1009219484031980034,17410933963563163699,3460346720463024233,5912673390254248786,7854300497657594114,17303586243902518563,2450046188298951538,6786273736369316000,2306409879918740128,1805380221686730526,5242228107883194271,655730045001689588,43329661613120002,15051150284019157396,1132005358011659701,6627972179058229515,12684107043812016240,504447993977107903,730673924540481568,628452121933512976,16164248850583838832,4458603217326836391,1022373250669297154,3115932519137936384,156251663712845915,5621158654305799051,14627789506132968331,16180178945204493829,8637933634947506288,16158958207595885024,148058586546702883,3098791012781399558,12267250260531770735,6935618347797602784,1181704580161937931,1022373193561739777,13203995684447847424,5693160286816530437,10234148754997436532,2162484607495273986,11961049535152590343,45563958082098416,2841209174590423052,12682453255938170992,526360422887116544,3316285583764041218,4683763696283947015,5409404931848143360,8566050931767050257,288245976328745184,25661768237712206,25855213622583083,1009018387535262450,5695750792263314183,33015648661622]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w1,w2,w26,w114,w62,w256],[w0,w1,w2,w26,w248,w114,w62],[w0,w1,w2,w26,w248,w62],[w192,w0,w1,w2,w26,w144,w253],[w0,w1,w2,w26,w355,w62,w86,w253],[w261,w42,w0,w1,w2,w26,w62,w86],[w261,w237,w0,w1,w2,w26,w62],[w87,w0,w1,w2,w26,w137,w253],[w30,w360,w1,w2,w26,w62,w253],[w0,w1,w2,w357,w26,w62,w140,w253],[w261,w30,w0,w1,w2,w26,w62,w140],[w30,w196,w1,w2,w26,w62,w253],[w307,w0,w1,w2,w26,w86,w253],[w307,w0,w1,w2,w26,w253],[w0,w1,w109,w2,w308,w26,w86,w253],[w146,w0,w1,w109,w2,w26,w86,w253],[w309,w0,w1,w2,w26,w62,w86,w253],[w146,w238,w0,w1,w2,w26,w62,w253],[w261,w238,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w310,w62,w86,w253],[w239,w0,w1,w2,w308,w26,w62,w253],[w146,w239,w0,w1,w2,w26,w62,w253],[w146,w0,w1,w2,w308,w26,w62,w253],[w261,w0,w1,w2,w308,w26,w62],[w146,w0,w364,w1,w2,w26,w62,w253],[w146,w365,w0,w1,w2,w26,w62,w253],[w146,w0,w1,w2,w265,w26,w62,w253],[w261,w146,w0,w1,w2,w26,w62],[w261,w240,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w366,w147,w62],[w261,w0,w1,w2,w26,w147,w62],[w261,w0,w1,w2,w352,w26,w62],[w367,w107,w2,w26,w62,w253],[w368,w0,w1,w2,w26,w252,w62,w253],[w369,w0,w1,w2,w26,w252,w62,w253],[w149,w0,w1,w2,w26,w252,w62,w253],[w370,w0,w1,w2,w26,w321,w62,w253],[w0,w1,w148,w2,w202,w26,w140,w253],[w149,w0,w1,w2,w202,w26,w140,w253],[w0,w1,w2,w371,w26,w62,w140,w253],[w313,w0,w1,w2,w26,w62,w140,w253],[w149,w372,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w312,w26,w62,w140,w253],[w314,w0,w1,w2,w26,w62,w140,w253],[w149,w179,w0,w1,w2,w26,w62,w253],[w149,w0,w1,w148,w2,w26,w62,w253],[w261,w0,w1,w148,w2,w26,w62],[w149,w0,w373,w1,w2,w26,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 721 [549170216309421744,801078539822433712,12324944877710012640,17330962629501391104,526369884474046326,12961377504560284336,522253914369744642,16073925376653367536,5734472370109987777,193702074522480139,8091262548043685646,516554354651234992,4847844670957420727,338228567475505943,2506799523418620930,883269585556872737,1004338043041234946,1005755374197809305,16146164289837736642,3099236169882284097,467285708149624368,518159345881318148,5621633641684722439,15704052447142215731,5696014962649137409,4612869105890953740,1171008334537048899,18019359575743938576,13334581253627551495,9184160304604518386,1306362806381158673,2594109399204110848,9024929451286558,2308394400965796370,2974980678290280986,2399891798301309250,149709778670587982,12786368739313600289,4910297026142412916,1157721980967911442,5023728506286411,16145651092200497169,5621105871073181888,1864667108192287735,1153205268265308384,16158918180724539744,153157580328656921,2689298049643765794,16308187520910340581,3112606036349232466,3324133829586002611,18419484190809202917,7404488434469257857,718621002545700354,959071836562260233,5570674219691221228,2879067907572109376,2387155364161536128,16213241294263305185,2306146956013864739,3848105480416]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w149,w374,w0,w1,w2,w26,w62,w253],[w261,w149,w0,w1,w2,w26,w62],[w261,w353,w0,w1,w2,w26,w62],[w375,w0,w1,w2,w92,w26,w62,w253],[w0,w1,w2,w376,w92,w26,w62],[w261,w0,w1,w2,w92,w26,w62],[w261,w0,w1,w76,w2,w26,w62],[w377,w0,w1,w2,w265,w26,w62,w253],[w378,w0,w1,w2,w265,w26,w62,w253]]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 134) (nx := stop_x_6) (decHints stop_P 188 [1011638752170937860,526360422653104161,16081793397885185538,2453632902706888864,2360202933315903009,2386380178673763328,1132006458606624785,94023661765394987,4469543354481303584,3098499697816375329,4620939670962831874,2468608405059740384,76600776655438081,3160696941397938466,247334088679648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 393 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w2,w26,w62,w316,w253],[w16,w5,w0,w2,w26,w62,w253],[w6,w16,w0,w2,w26,w62,w253],[w16,w47,w0,w2,w26,w62,w253],[w16,w108,w0,w2,w26,w62,w253],[w228,w16,w0,w2,w26,w62,w253],[w16,w0,w29,w2,w26,w62,w253],[w16,w0,w2,w26,w114,w62,w253],[w42,w16,w0,w2,w26,w62,w253],[w30,w16,w0,w2,w26,w62,w253],[w16,w0,w109,w2,w26,w62,w253],[w16,w0,w2,w26,w62,w86,w253],[w110,w16,w0,w2,w26,w62,w253],[w87,w16,w0,w2,w26,w62,w253],[w16,w0,w2,w202,w26,w62,w253],[w16,w0,w2,w26,w62,w140,w253],[w65,w16,w0,w2,w26,w62,w253],[w192,w16,w0,w2,w26,w62,w253],[w23,w5,w0,w2,w26,w62,w253],[w323,w0,w1,w2,w26,w62,w253],[w97,w0,w1,w2,w26,w62,w253],[w5,w0,w1,w2,w26,w62,w59,w253],[w5,w0,w1,w2,w26,w59,w253],[w0,w1,w2,w26,w62,w59,w253],[w0,w1,w2,w26,w59,w253],[w83,w5,w0,w1,w2,w26,w62,w253],[w83,w5,w0,w1,w2,w26,w253],[w83,w0,w1,w2,w26,w253],[w324,w5,w0,w1,w2,w26,w62],[w5,w1,w2,w20,w26,w62,w253],[w5,w1,w2,w26,w62,w135,w253],[w228,w5,w1,w2,w26,w62,w253],[w99,w5,w0,w2,w26,w62,w253],[w5,w0,w1,w2,w26,w114,w62,w253],[w5,w0,w1,w26,w114,w62,w253],[w42,w5,w0,w1,w26,w62,w253],[w5,w0,w1,w2,w26,w62,w86,w253],[w87,w5,w0,w1,w2,w26,w62,w253],[w5,w0,w1,w2,w26,w62,w140,w253],[w192,w5,w0,w1,w2,w26,w62,w253],[w261,w5,w0,w1,w2,w26,w62],[w0,w1,w2,w20,w26,w114,w62,w253],[w30,w0,w1,w2,w20,w26,w62,w253],[w0,w1,w2,w20,w26,w62,w86,w253],[w87,w0,w1,w2,w20,w26,w62,w253],[w166,w0,w1,w2,w26,w62,w253],[w233,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w20,w202,w26,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 393) (nx := stop_x_7) (decHints stop_P 4413 [15109993557169378709,3428665776890687830,11608750526515222683,12799540757721190683,16229866029456627382,2442282872854238529,6134541668526146117,12746638460394480468,2675471446885708276,5923718629459929941,5202469306138550868,16321751092053685283,4995260911574978130,5923449785979916853,2181242307076051508,5918946327870579794,9452532405708739668,2893600440925241908,11591999707452335406,14708283958632975974,3842297612948629029,2675619018690601810,5931950053783840037,4117302907820473170,6209945089031416121,6135280826971442214,5932685833220595282,6161577959874712213,2789226059241170211,16289047385749726501,5413983337518932882,17358310166867354034,2676076239598735991,5931894172231935272,2674598478740345057,2886285270596264465,1239115717827159317,5849653313227788875,4981901767511132961,2621714322583466526,4819487403319374418,5418718972730270274,3678355837088281394,2891951027991552840,14317823865969323560,4139818743674352445,12948685885396964019,11040631124957246358,10633901604813224307,3135265343941456563,16369233015713477512,2008872303524808576,12876269298782260011,13453847664398872774,5094335041554788546,4990906776817059139,4734185130883985891,4914626984190231859,4846791517068804931,3761688987579987011,3761688988783665988,1116819108948506744,3617043831109890851,5440825757602949970,875146525219194034,4076762863662674150,10531987837390563661,13777499391141290786,2893600582649719607,6067530968656229934,4840882819426468339,4847354530103595843,4846791580148712261,4049654291219297347,879139447040590259,3750993036611695723,13736224171800337204,5412002166637196468,3797461572564097867,1896775296174305761,3680308081999340449,3114821484947903819,12877113716775269043,9562462611393586353,1878474999812789425,1517925602580697395,3769851886995311637,3680601099694527537,16216359538512933656,11606956983206489664,4904881862980415972,13407573092173300547,12760018369770729748,12921598291811152692,10608144376732019505,1957741249238791451,12746173970596044571,12877246724345868482,4120290219808698561,12910470694606424889,12913143089932607026,12876691504687696690,13020384480298578740,13020665961876992436,9563476333861975217,12804660654446549810,5412002163326461222,3626104145488005915,3666522891066946130,12864569384806194971,5425467998145393841,2678152056543514139,1966706036235242523,12745498270917386779,12904241521403762404,9761829886802074196,3797962842935333195,5425449192190943514,13407673759363582739,1271336372429474692,13928245286683757338,13052921773326406928,6866637385467318836,13020218007233448737,5408278629309352996,2644142169097810462,16306163357950943761,12835560526604609666,1491023686881987348,13074617472780645554,8625267515589341620,1437127092932293043,14343431611426648503,872419920683578544,5441676883676543083,5412001957815219383,5412068327713658926,1983686603523431243,1953283182910196555,13021959635017928267,4808530767841112500,4775260244413823829,2545753295048488021,3887926876595103781,13065595847920520786,2685591598281336106,4770582139493299246,16514181036452946755,1349697003858308384,1217702952509552228,12781886698433155709,4779487171258491178,2180272481196237378,7071885493400773730,7071885291235206243,3630537857004921442,1036503092119622242,1612963937245880939,7360607067241035282,17519655824176392290,7090391935573262917,7142253976055070494,2747871072538017586,16221507907452546598,1321006425523402064,16236914114918571089,6004929463089210704,4374161118629508133,16520667161895918770,2540948570941764416,10084092889625274408,5921430175522903026,6869468448810157349,4563697088295220547,1313659046428045812,4983372991847134546,4981899152646616389,6000294593514324450,5923416736038790226,7201834503269155364,1518649116699439841,1765391345097446190,1635054859320712974,8354987861500883774,10317210382496882993,12745079305511245328,12889771822976806419,6004242918284980566,3544672730241651539,3666238997303189809,9948916941151811935,4255322317202296593,2685063613295255313,2918969399982548293,12706062117602714910,181563812667675918,16533262773023366229,2666224458544789744,9598086584294777652,2720707610543342403,5927654640601486479,5920124935328763476,14939923365475250702,9390626735694103844,5931928957662429778,4991436234917304565,2617187618954433077,3324872736394847314,4266381450667047733,5888486453460186035,17677982402320619295,3833096774557709586,6140718080581776693,3326670642540309997,5967926112882598949,4982864510986822994,2892762475627047765,10320263413081546981,6076572416978801701,2514224876045550883,4770582101107229253,3693866695487136579,4829040789555168052,289444259504018485,4631195769997822222,10390050837916304096,13065699568174256176,4847161769503880450,12917554309008405556,4374177503920731196,16126067230116823892,4849166598439913648,4842675764689423173,5527100106202104779,14653363276504353667,12745129544659983307,2471549082510605497,3149525435370584917,12817823237305162933,5949788533218485084,2457651642474070242,12852344023112045093,14684880147346840764,14639456137331837218,14653783973483455179,1474961808351872498,3761764574710417075,3693872264399565540,4773590487241278260,4877876895634362595,3694845281446859610,4661035696331764788,3761687996163966277,14218081489680610388,12679961900961984,8314827347543834675,8499152725260591924,3939351385044367711,2320212186821258027,10032106974851150720,2536707755964975283,2934290900154774286,2994713831680203844,9809526062820865325,10025690836487014578,2919045194842081378,3220319511113114242,2536134285815089336,4085576542833291827,13645687566558792498,16321750997033257768,10317253791223606513,2936268557513177275,3757729729943449407,2540953999155340099,3630521575653188163,3612768929110450978,3324574813449564994,3788444567853109812,1079507285692269347,3797431756936709362,220134336454663950,11749350061396915003,12983881234614448186,4869605208417946428,2721120043825034565,3390099962238807359,10679216129756517672,5702502932409586770,15158006207316501955,1025364072234954754,12696056304278958859,1004367425712231329,10607264874717458476,15280136516949706483,13022173820051020892,13262564389912243332,14697516217763636144,16126135345125827951,14684981110363698112,17620426265128878658,2476000965602637011,17896269189235593211,9526340426451878104,14217656515500016722,2720426358469057605,13640137643366481965,581121685281268424,17333187838735387163,6667680953290218509,3251921937334911624,2509185783733943743,1031854563497616686,211953904662863826,17463652339230626834,1958924180264120898,10330152011769837759,215468007846293940,18242181426836723698,16484848865769301428,17461251814438618402,14160148598012985126,220116938027159333,3497573083467285811,3461313222308094688,289922189008831744,4818888937443109694,432398368133173251,16150755645008658576,27599956147908656,1009705581216456857,1143967356939469827,10439362492934164624,36047089285726464,234433815548659279,368735578307299664,16177043044909121552,16155262553323347793,795223847293960240,8133519208842563808,10512271343627083317,12786013560487949689,3716378376420356528,3509209229310507321,4148786623311198009,10635595163033078651,12963342631147483315,3463680391847349744,10380814802264018961,1179962794528813072,3796817064925990942,1369341692198072329,1157443658762543134,1159958451505344528,9228158280194330880,3461401165253053954,12692833218315970784,2256831728666684928,3163339010050]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w20,w26,w62,w140,w253],[w65,w0,w1,w2,w20,w26,w62,w253],[w192,w0,w1,w2,w20,w26,w62,w253],[w261,w0,w1,w2,w20,w26,w62],[w0,w1,w2,w220,w26,w62,w253],[w0,w1,w2,w26,w62,w218,w253],[w99,w6,w0,w2,w26,w62,w253],[w6,w0,w1,w2,w26,w114,w62,w253],[w6,w0,w1,w26,w114,w62,w253],[w42,w6,w0,w1,w26,w62,w253],[w6,w0,w1,w2,w26,w62,w86,w253],[w6,w87,w0,w1,w2,w26,w62,w253],[w6,w0,w1,w2,w26,w62,w140,w253],[w192,w6,w0,w1,w2,w26,w62,w253],[w261,w6,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w281,w62,w253],[w0,w1,w2,w281,w62,w253],[w0,w1,w2,w26,w62,w234,w253],[w228,w13,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w26,w114,w62,w253],[w30,w13,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w26,w62,w86,w253],[w87,w13,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w202,w26,w62,w253],[w13,w0,w1,w2,w26,w62,w140,w253],[w65,w13,w0,w1,w2,w26,w62,w253],[w192,w13,w0,w1,w2,w26,w62,w253],[w261,w13,w0,w1,w2,w26,w62],[w127,w47,w0,w2,w26,w62,w253],[w0,w1,w2,w337,w26,w62,w253],[w209,w0,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w62,w257,w253],[w0,w1,w2,w26,w62,w257,w253],[w336,w47,w0,w1,w2,w26,w62,w253],[w47,w1,w2,w26,w62,w135,w253],[w228,w47,w1,w2,w26,w62,w253],[w99,w47,w0,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w114,w62,w253],[w47,w0,w1,w2,w114,w62,w253],[w30,w47,w0,w1,w2,w62,w253],[w47,w0,w1,w2,w26,w62,w86,w253],[w87,w47,w0,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w62,w140,w253],[w192,w47,w0,w1,w2,w26,w62,w253],[w261,w47,w0,w1,w2,w26,w62],[w0,w1,w2,w26,w43,w114,w62,w253],[w0,w1,w341,w2,w26,w62,w253],[w168,w0,w1,w2,w26,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 393) (nx := stop_x_7) (decHints stop_P 4015 [6075618442297801980,359333653979534516,18414941814637496324,934790565489768052,9948913354583642377,13290030201397371008,19140595915339090,689245365941770532,17474679223844863104,8140279078179633264,1300151656917283042,234196320230342689,665973153713752400,17662572108317917232,13898253380971331617,1009098984310337026,306249564693401096,3103080203838767195,4764542715513482075,6559843993485837744,6575332095598216628,289373919801033696,6628454617598451470,6582865241891013636,6557523639193503599,4770479970341324528,2675809303036846658,7211496785420894786,2621767087062016530,7161394536016917602,2765813125360149092,7066730977873174886,114544984146993762,5784105386071306497,16149366212593189089,1225260642624081937,4629718082249625787,1369376874144207072,11668859714356183056,1013328612420551137,12902823872504532496,18087929225167622,13902668138543318101,72340925316722740,3693799736827005443,5693751991646307653,617819998943839049,3102066308706686251,482132395861147935,13517396857860894,577076686632267781,16154482253639682819,290675848392147752,9809086644090958398,6945430451074893824,2450571757824966704,9378942111862796416,207730938479849520,3497891774587227651,12029710548095631374,13182616345169082544,5202535264235561780,3756919301542716227,2540841913999745634,3757183936489513524,12890008578952409929,1009103197728350447,3521833463670956107,11533771426549990656,3476784418545401904,2162184119065261280,3459046195040486658,3522005184491348016,45053798379479088,16154658501343445044,2242798463641241328,3593929540884235009,5425571882180575456,6341262960676532168,9948912452421878036,289517871019781166,18096041654514615432,3459609282387192655,364234254915208448,17438031344653173518,16194115291354005521,576602177303240816,1302087925875345438,2171861074921271248,17437094157653713125,6582862636802641922,12724624965774553040,1063094712195416321,3446859393022431732,16072788527540224030,5713782606649036480,12913987475974602250,10608637088373094455,12942000835507090230,3681467944897302069,12901541071281951511,3947056741999680313,809925787532880755,17863229614535163827,8771242545270164297,12786195128813078460,8555216541584570128,13550095057158257777,4013612935789124363,12939848416416772987,13897989237139266361,14059175580310010687,17992931891945709366,17992671858979208221,1061894702422080541,10633530107233554331,936206861182643731,16227280008072382963,18310966680251929010,10807528571385473283,5828666810892391829,11038579082898264862,5988541884749647352,12940307606961206709,6140994351680138839,13093465717893879899,3459186018988646229,1108784664945943296,3654217015581771832,4986332524658363888,9476756936726975301,13807804365977627716,16112679164315653561,4991218050101736656,11181455459045573717,7795979650815007573,2765776453791527788,1022352450206621443,5188062654656693145,3713778021701780224,17510298898113101599,15050752470164540701,311906380152845062,3189469124897312851,17602831376580575939,3659655569189338381,6438257790032236879,5200739606121857859,412557403218954676,14930446448735748144,11608594374254177530,3693004690209955587,1005220552353462601,2643618135273554861,592306705834926146,443617649805451046,9276586134078562321,5200612506229604866,15933159528757479813,11206570336527851140,13821198503856228443,14360281481585406228,14117730061133860718,2161395630852882718,15983520397423352573,6075868127083401153,15921443306657877492,4476014873174909683,18361421456235856584,8138199426290522922,6072316894833402335,13900439887665186132,12760026439612717502,2885498876659174948,16077149254857068726,2097976423041064912,9087700766309249272,12880451193575490368,5283501041220010689,14547153751359460652,6612740674392173634,9820943734540049196,1198509719700861910,14991935535040240129,16341360184280514691,5311349358069133632,11194641648986047924,5458615334153598388,12973816375062846299,12987527687942390485,4709458204697882853,2165657156597167537,15399033380823319988,9177029020634269119,16203770339239083585,17602306864070744897,14403038458862027932,2442680591611268706,6206635553289298534,5433072203730163298,7089336939402098274,2861235083557360210,7103183088177570389,6683920614838919718,217671760149565584,389086735332762421,10439449906023301934,136797252621311472,3940761849957320195,732709055504123395,2188869136267477345,5612011986505228128,4846226431208014661,5167377221218952294,11751042221803127091,4991753396759577412,5063803302555767621,3910028576942339222,7989912831405540166,16203789346249105887,16241763729085861731,1325789374488819296,7302130593403004097,5943533602861662734,3395136764285679118,2742174548871255756,7083913665085574694,1610152699178967334,13476456818307051029,7592820440210780385,2158034773897769697,1275329459303670143,13985449659874795470,14728110975887965012,2648651073037941139,16275839791615334092,5648160858521010282,7587550876351391317,6169682941021577881,3329729504424026335,13411573572507976117,16092297510870261335,16535871708246783200,12409298801967542066,6581217251465901999,2268468081477733064,1005810208912790970,5918668187225142622,5932689119629189365,16319653421441688146,2905548697135031634,5917256991974432997,16799083180315501861,12403569961210779936,1589821186107433602,1382655603056307148,3876534622786841548,17679837126675187230,13904509935497411385,1590318083977983539,3834153271575321420,17688790468444650254,7190836485789471658,7329154622712397231,16203781799049719727,7353745312878189414,229936700632490603,13128601142900945375,17791070858156075368,13790974399927953082,17419725577203670880,16630717014331932717,7594926647647532577,7595710975355086486,12937587842566490910,17549177045937502392,7161721104987949914,10619044471224099683,85004355796099987,7139014225295178111,9083187180288740854,7096377935160801750,1036499038942667362,7360679038142522921,7125365734412258914,4118171539402298918,10603270595923567074,5849597634614289043,16357131792430437273,1195303533366089984,1905354652256276738,8861609870444698017,10823907678240318380,16078342309406325049,2959673706348230674,10421661561463636582,3830654201271560475,3310872283241516649,2648369795576253617,12482023993778047948,10479627781255606275,3678045862704030128,3802051064603651916,5433045489855808713,1217922561712463350,6995957175187103921,2861811805419628678,17537227086424400727,5504738374225621787,15441759428473124386,5489436219218807847,2759638735650766022,12710977617461896718,7421402152695588366,5480432722920210704,2648796091416055400,3225160951089381862,7053354090282821166,1006004904501113358,2787953320420110750,17928780493012649007,17559283320916938525,16090255974579916573,5953211108242340337,17478740300207076044,206929941007544854,7328031858613401009,16153833987435520223,17925754641489072863,14042555631807533357,2632108680345166644,2607784597088374324,5275723430279783204,12899211276508759844,12859759839653800704,3756919565963716453,16299691719385035346,16434255251586040386,4774698738658722593,1302440115112665651,3783914433700045235,3325952452433494850,6931690746767609595,2739085981357453394,11542743506309489923,216792919600926738,135673413265142324,288796659234898462,180148392503232514,81873076003602914]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w26,w43,w62,w86,w253],[w87,w0,w1,w2,w26,w43,w62,w253],[w0,w1,w2,w26,w43,w62,w140,w253],[w192,w0,w1,w2,w26,w43,w62,w253],[w187,w0,w1,w2,w26,w62,w253],[w261,w0,w1,w2,w26,w43,w62],[w0,w1,w2,w216,w26,w62,w253],[w379,w0,w1,w2,w26,w62,w253],[w100,w0,w1,w2,w26,w62,w253],[w108,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w26,w114,w62,w135,w253],[w30,w0,w1,w2,w26,w62,w135,w253],[w0,w1,w2,w26,w135,w86,w253],[w87,w0,w1,w2,w26,w135,w253],[w0,w1,w297,w2,w26,w62,w253],[w226,w0,w1,w2,w26,w62,w253],[w133,w0,w1,w2,w26,w62,w253],[w261,w0,w1,w2,w26,w62,w135],[w0,w1,w2,w217,w26,w62,w253],[w0,w1,w346,w2,w26,w62,w253],[w0,w1,w2,w347,w26,w62,w253],[w228,w99,w0,w2,w26,w62,w253],[w228,w0,w1,w2,w26,w114,w62,w253],[w228,w261,w0,w1,w2,w26,w62],[w0,w1,w2,w235,w26,w62,w253],[w236,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w190,w62,w253],[w204,w0,w1,w2,w26,w114,w62,w253],[w30,w204,w0,w1,w2,w26,w62,w253],[w204,w0,w1,w2,w26,w86,w253],[w0,w269,w2,w26,w62,w253],[w99,w0,w29,w2,w26,w62,w253],[w99,w0,w2,w26,w114,w62,w253],[w99,w42,w0,w2,w26,w62,w253],[w99,w30,w0,w2,w26,w62,w253],[w99,w0,w2,w26,w62,w86,w253],[w99,w110,w0,w2,w26,w62,w253],[w99,w0,w2,w26,w62,w140,w253],[w99,w65,w0,w2,w26,w62,w253],[w129,w0,w1,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w62,w142,w253],[w0,w1,w2,w26,w62,w142,w253],[w380,w0,w1,w2,w26,w62,w253],[w381,w0,w1,w29,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w114,w62,w253],[w0,w1,w29,w2,w114,w62,w253],[w0,w1,w29,w26,w114,w62,w253],[w0,w1,w29,w2,w26,w62,w86,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 393) (nx := stop_x_7) (decHints stop_P 4089 [3757167854549594339,3474041419059818544,515419786743333696,1162215135815606289,16122339058898805556,9370657405293437730,2842387861312397492,4936520459572419360,12746131566455644338,3473131845200387632,1270033799689014080,9737035791128899770,7237479537212355620,8593481566926633060,8147601111942373554,11608651742116399218,2829183203987098402,8440554131699558216,2893338465604339572,8540942219878295310,506778860554334438,581546750044697207,2675458278930751770,2748003987308486881,1301001674019644177,2532343646084272658,2171599310218471459,12835560470783009249,9304738238371336752,6566911408549532386,6566580464469033586,2716848932611535378,6568798415619368372,8227586422020449714,17704795878943932964,16078491825479142925,4693559114706141218,8240205172031300319,650026056513860210,3679494038081262997,3315182796438254901,12722915444906983683,648571351875257603,11061105018668260110,5839527352267214944,5776804590342834689,361206067829583931,4737897124279156995,1199113091913287171,4972066570982694932,16160398744242636101,4629770994270093377,12683266964827865152,12947914147690283139,6998987605650120995,7360678626697438758,7089248633599254817,9377939605830141478,2765806526911971899,803437500531192294,1973251884670040379,15856621249494934242,22524626043580640,2163736487153109007,13308182007624239798,16154939800224464936,16361020062794047267,5995891215317574641,3462762702315201247,3473381481282355424,2177552281328366556,4945565862557459167,1995708108562239286,1225752313602186001,1922793908089323795,18437982313064161503,6360001124252713773,1275718828956922591,16084624765471621553,3705046520892072498,5562898830209188354,9382741862170970176,7360218776361709043,5165403433968283154,4846136950057538371,16248146320891450131,4986293288035370298,12804773538795099057,1374789349922191667,3761784365863154740,16231326280590664500,3536244088579895600,2169065562598674756,4914645677095785236,4691133512848454723,3751897832633864500,6778789412379824961,9012568471527080804,11608785816265634577,1455587518693272483,1251061789248130579,17370648603632147036,5999647594845856557,1183095406699032624,1160528217015272961,217479070942769168,1171851672825115700,289359575403010561,288512963557515022,11817728056893252319,16073524203144388624,4013647845120869104,17356612614275740539,16083316581241830163,16227379816858253362,1004771524158233456,7758069244161077583,4188208992502250259,11608644937497654131,17356606964501779219,9489697904556866323,837979640503153375,17356610911047676385,4949754927505076500,6577981537655868223,215633694484534708,229107511713468463,1599586093368429556,10444194079992635182,5805228849984565985,3475535747820328281,5981115670477747024,3472560090562561297,4522030102778080,720858517018284817,3485954890653040865,720823376157872144,1179676956301565969,4847354521213285087,1248715717856281413,4702060656168538452,3910779454441472321,11825100089907688476,3594233366654394849,1270325346470338068,2743504909479899359,7089319139790197382,2405311301465285922,17393203444258857238,3899103673898365741,1344339817930318434,7069350834821206561,1360756832089543186,3322445829623378454,16267896791584412011,17522926574778769712,789539500489890785,16247638606835331923,18309438448357007666,246353335850041348,180408493111998000,3112889139385786257,13373642677386029926,555142180460925576,3616745503736279091,6065770015946387682,2757012191589675426,17429249077549277473,15217083777363612162,1337835252263809298,2387490684883185138,1234233817420603681,1726482139399211794,2166819594559303154,3310776923388567899,217318551043869796,3769530841945015348,3666004051775996739,3475386947857297424,5134911734284304448,450430613621583875,72342393374393055,12698808488457996869,12875857155072056786,72342389045527875,361980400985453315,4686636561158115347,3693004759841655297,2162911104277414964,289360687141880836,12898362315560796895,1005903860226605121,12698808470048137087,4043730758298448821,9442697492793144179,3563252440586630003,8319005560460030323,3725653335894843251,3313596952247283191,1024357478469710804,12732211726594284299,12040118136285999473,13898161481917378743,16173602674374807053,46212435070430704,37205205791572214,48239839546306563,18020115164457771,412710503799021059,1099686451783666960,3315861009100636256,16162590056870251009,7358325575867621251,3738022878898344448,16154464652821926368,4872948712347807792,374982066925944880,3315779752615322704,73213386984521985,11608614276545139423,1024444905406267649,7888958679975951227,8878761879941788525,8888763979924726259,3311031030331717043,4229832172496614197,17749494638356864859,16117076140755737441,4914610559052855536,4748556723084673857,5052549788126626630,17537918850291680067,4713652197388399808,3762252216601360993,7477810663745938484,1090142272818150430,229127997535154226,14317060867562147843,17551917587991900221,3311182625564831674,17510896534189879189,3310395775668720685,869125393367446389,3098677758067409694,3106077471837006711,11577376621862500971,1455811030063689904,10440262295870456884,2176421918745572404,4700141398506288235,3761688987580975665,3761843738188723252,16072008349029970996,1219069236789427184,3316007451008974512,4327678180155458310,7402808424504722179,1630332756233924659,16105957443309381136,244151139815156976,27076439143824399,17356697172492112607,77778211325160205,72356665513476366,16929875630643806465,16074192461449072115,217050274282409042,4522407306002736,16073629701798563857,2166250117028257362,76578854840307216,1153204147832357139,3531667713922437134,445275898098085905,4845877666052578832,72128245729923139,135390632045777665,792094030138576913,14375402034922769471,16077308808345366047,16227280575645841490,1963028146581548530,3485752461286764513,3904041301798940897,9732147820174061793,12733468445204244239,4982778400087925088,2541480124961962773,2397364317590004549,4779485928767169345,2604784991443502373,3771274606953111076,4846756416983287334,2762446171445282339,2604283671051789023,2766167048099815780,6995809292297245286,7088914527267589731,12889625812305573410,16235814075361533492,1600575429118255410,16240790713104805395,3607950641230700898,6999488900944253458,1301858193460240609,16221439334226863139,2621694295317549345,16225942933651661281,3595641794072879392,2172531911029062708,5058496079279407590,8962198457391538276,7477701906855378530,2604264084923102051,7233911317199872100,7124420586318607926,17519673267128787046,16070042376767501869,17970171187340273762,7065914044023875117,4845926303685108254,288287756969587779,3501795276910506036,4829766186445062208,964578463015388736,12817524974826828803,6922015994485812722,7363212626413744351,2491095473543587938,7359557089420845859,7072448460743466594,3918662062974987294,6981250563148275554,2370607739965585163,2613181966219087458,231449686851990564,5129023225341153550,4423343482701127962,2982191265149109056,8277334768782504671,157222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w87,w0,w1,w29,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w62,w140,w253],[w192,w0,w1,w29,w2,w26,w62,w253],[w261,w0,w1,w29,w2,w26,w62],[w131,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w26,w114,w173,w62,w253],[w154,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w109,w2,w26,w114,w62,w253],[w0,w1,w2,w26,w114,w62,w86,w253],[w110,w0,w1,w2,w26,w114,w62,w253],[w87,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w202,w26,w114,w62,w253],[w0,w1,w2,w26,w114,w62,w140,w253],[w65,w0,w1,w2,w26,w114,w62,w253],[w192,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w26,w255,w114,w62,w253],[w0,w1,w2,w26,w114,w62,w143,w253],[w0,w1,w2,w26,w62,w143,w253],[w136,w0,w1,w2,w26,w114,w62,w253],[w136,w0,w1,w2,w26,w62,w253],[w273,w0,w1,w2,w26,w114,w62,w253],[w0,w1,w2,w26,w268,w114,w62],[w261,w0,w1,w2,w26,w114,w62],[w0,w1,w2,w26,w62,w144,w253],[w42,w0,w1,w2,w26,w62,w86,w253],[w42,w87,w0,w1,w2,w26,w62,w253],[w42,w0,w1,w2,w202,w26,w62,w253],[w42,w0,w1,w2,w26,w62,w140,w253],[w65,w42,w0,w1,w2,w26,w62,w253],[w42,w192,w0,w1,w2,w26,w62,w253],[w261,w42,w0,w1,w2,w26,w62],[w237,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w62,w137,w253],[w30,w0,w1,w109,w2,w26,w62,w253],[w30,w0,w1,w2,w26,w62,w86,w253],[w110,w30,w0,w1,w2,w26,w62,w253],[w30,w87,w0,w1,w2,w26,w62,w253],[w30,w0,w1,w2,w26,w62,w140,w253],[w192,w30,w0,w1,w2,w26,w62,w253],[w261,w30,w0,w1,w2,w26,w62],[w231,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w318,w62,w253],[w105,w0,w1,w2,w26,w62,w253],[w0,w1,w109,w2,w26,w86,w253],[w238,w0,w1,w2,w26,w62,w86,w253],[w238,w0,w1,w2,w26,w62,w253],[w239,w0,w1,w2,w26,w62,w86,w253],[w110,w0,w1,w2,w26,w86,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 393) (nx := stop_x_7) (decHints stop_P 3502 [3760759214643098674,8277373657612678012,17472856493094348744,16398503651779666720,219280077673795072,9693572120167270340,9596596955719549544,16096059754366264420,7124519885445396850,5288034405845229416,7072839976327279327,9526375598980362975,3311971140840088722,16314224215906448599,7531854902889029216,6922329527213753862,8943694195263407633,17443040530819867362,4759849480577151520,12845095310562755039,16303666560254533413,16434211464627241538,2374540624402728481,16076489241359326278,18186343554414155106,5314982319459661357,14035237283213767391,9450438302831816711,3905618655424241696,3127234313057071118,10052069728790372105,16083764397032962231,2564006111725459490,1742313075743329827,2630910564719821535,3314563933126623967,290498672448450664,650493635627442227,2157980709983281232,16189138867397582896,3928036196829298738,8659841924508889543,3476811829810193155,5773041937696097027,4818628408462487619,4054158032223028036,3312822897481741384,6583075380150853544,6584295639323107323,229737286038061535,12686007794751562499,16206253768009285126,3954213709672393569,5832443473960779268,3674953309232476640,3312224763254079632,17325349692253921494,12745205500707141677,47852601483464707,5621340084238475281,6931040457330656006,3696896742402306816,3314948438606497248,16152492086012751347,10583302858026651072,1945572656981762051,7722266722138332160,229693526261559984,121843698360126302,15060228056710045454,147317597298761224,188595587610894464,12349398326854026798,414091336361620992,13801414107021051408,5410146361562069104,16098225578003624113,17799072107328860274,12733661890454448429,1238789218335004435,821521102645173104,6919230398987133623,8536905080526352390,1621871050929373926,819903670704453142,7035197710064617056,38612593510408721,16171034339237200121,3460736766570999280,13122928288377864448,11542145882744074250,16172954460727607431,761916538229940320,16208982897250581920,17335200211066095311,15856620696198187053,12711284606979042048,12685151540425393920,121844275883280050,11537642459308941067,17798557712082186720,216341569479907373,17325478139676985230,16145417389557741613,12876882123212587440,4560756708827947014,14271334862125461517,135443408860807440,1157426208275759390,507045142989967376,17366179234617118526,12889584777027576231,7412978386159657222,30165161665945648,13366413828941679286,5623450979017436656,17294137059504807947,1228920916728150317,1157442765413421360,6922344893184541120,76749339278126608,3314261199699620097,1157721288920992704,1157443658762543134,75999002414149648,17297780815279238640,3459063654029306157,15856620200951587551,16100537090429071584,3098664980490224530,17807564914239385707,526370863163914285,17955272134713280286,134873793283617456,12876037753840274957,18419624550884940022,3419067140737585197,16089160189371863735,13583665110854600066,12889394690065096453,30165561114635010,16149327764573429772,16133633272820205232,12106407934194034,7814510006679661676,773131164621434988,3310153090688278283,7722294770669756617,481932623815076651,13164350957480012587,17555839948820605702,2157272236745771565,17298114130333577456,8363993611917676470,652855017681693687,3310246710160117851,193702260650467075,134826582765273280,18402517069656517391,705306593071671085,121597976082237214,4115785052348678401,18308027578242175755,16227280009754096396,3320865564509737394,1022320289460918911,8277451385713266912,4126215643445465511,3509487188259857508,3310165376741307915,16377109081782380410,11608592161491005442,3933343733532341299,17729392204073601844,811807037484742352,806341423779217459,6967673356582355467,7066464547942929119,7365154944197091880,7425980588362220555,16576451769784930062,7371004231223636146,1672880212855886311,1287925153865863489,7369655954004609137,1114094756365205751,7383382647054404454,7208930831583087463,9376044785743213638,1228181641647710731,801840993067405835,17830599796603282982,5442386233201333415,6498115304468925184,10899634112774123633,1081135778901878601,7858613633024214896,8122390504268828535,1472878772875583494,8398162694910718199,16659083796656747591,5022811339216711857,883058748372874331,800311122512116164,4913741603349246273,5243497235124011791,16088906526638738247,14126438481531892048,12732936384270998649,3148392526409829232,7076653190768954961,2428867456822039090,6207848500481955109,6136526493943143926,6134240102196503138,7288621234573944354,4076362816856186709,2893600582759166572,1157452192041817646,76676119070246987,1157952998983459152,1225261677429133536,3310146885871755280,72590788727419034,16220560550394913120,1156879819499114753,16143484864747814926,3459380449176117312,488042755963019278,220118731784068610,1009736542075093790,72075211997646337,145128023136469936,27061042760048688,1010497494365177359,16154452408677597919,3315861000510529568,458807708156627457,649364626714191088,1949506283829592910,9367674339257786384,17298077699786432736,5557448957621305344,51193508676960944,7354774463983921950,16121248350896983655,7143597862793866610,3891380971843048159,11736207047289479216,17510179166958544428,15051136472042232365,347340559851335172,7495679926990669832,2653202784782265864,3098514682988895233,2715770836216603106,54060856635859679,72532724690348956,5560543739233049345,16078502877446270978,432959101579830801,13879003666818653966,6133951770519273961,1327248253585019986,5936397635177173556,4778902024491373076,3522468242458301477,2617187601772454994,3757183120715236692,16514173934185501236,3599281077097806624,3851481014345503203,3978717211265675443,809297428534735219,7742592396452655987,1287801564801952787,1977281563193128760,8194036401326567911,13189700854169563514,6998987605650122275,7360678626702614822,7089248633599254817,3614457981085845030,12818975592215077426,3725359861448729187,3324138275947831819,4845930386611183846,1891515430921569328,3315779821317062721,3310993462485057793,4630720974443175914,3146733831959296,1215989603541037791,2275162463065014529,1382659928085421983,1154240987717578259,16227561482950284062,1305502600952619408,16506461283489485345,2893038659304761008,2545961492781803045,5847560530292315429,6136526492606209521,5859713445189194466,2433401688134144289,2454788425727418897,338578256195102753,3869400440004214800,3320581199049543455,76582367333986320,1255147435083252961,1432163581206967007,72340628372983827,1153276935699443969,4616210371606339630,4472075533803520064,16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w2,w308,w26,w62,w86,w253],[w0,w1,w2,w308,w26,w62,w253],[w146,w0,w1,w2,w26,w62,w86,w253],[w146,w0,w1,w2,w26,w62,w253],[w261,w0,w1,w2,w26,w62,w86],[w240,w0,w1,w2,w26,w62,w253],[w110,w0,w1,w2,w26,w147,w62,w253],[w0,w1,w2,w26,w147,w62,w253],[w110,w0,w1,w2,w352,w26,w62,w253],[w0,w1,w2,w352,w26,w62,w253],[w110,w87,w0,w1,w2,w26,w253],[w110,w261,w0,w1,w2,w26,w62],[w360,w1,w2,w26,w62,w253],[w107,w0,w1,w2,w26,w62,w253],[w107,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w252,w62,w253],[w0,w1,w241,w2,w26,w62,w253],[w242,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w321,w62,w253],[w382,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w202,w26,w140,w253],[w372,w0,w1,w2,w26,w62,w140,w253],[w179,w0,w1,w2,w26,w62,w140,w253],[w0,w1,w148,w2,w26,w62,w140,w253],[w0,w1,w148,w2,w26,w62,w253],[w149,w0,w1,w2,w26,w62,w140,w253],[w149,w0,w1,w2,w26,w62,w253],[w65,w0,w1,w2,w26,w140,w253],[w261,w0,w1,w2,w26,w62,w140],[w353,w0,w1,w2,w26,w62,w253],[w65,w0,w1,w2,w92,w26,w62,w253],[w0,w1,w2,w92,w26,w62,w253],[w65,w0,w1,w76,w2,w26,w62,w253],[w0,w1,w76,w2,w26,w62,w253],[w65,w261,w0,w1,w2,w26,w62],[w196,w1,w2,w26,w62,w253],[w0,w1,w2,w265,w26,w62,w253],[w0,w1,w383,w2,w26,w62,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 393) (nx := stop_x_7) (decHints stop_P 3105 [2386998920565986481,217085445754237663,1009224191359246094,351746901775609873,2383035428633514017,5922904772620723730,2405311301465334370,17393203444258857238,3907829398176388397,2864596977794703970,2429148914881995281,2748904487419715878,3718199638778521102,17298623049757687833,5971514389434567469,4474241425952419313,17357166593916985088,16093487993087691565,1390305733781174962,13203370130785127198,2166714166874156529,2157588890508764683,11485571374860513697,10518007477203443185,1491056106935095563,16076181469564023115,9430385280968171090,1876612410298994559,1272849268438272929,1153732786045131391,72586463574819073,10461292176913659057,175885744298205919,1157507764927004897,16073643942538511793,17366162741940783889,88665142420596525,12889038323776684289,1301836829184557321,483380567800612097,442763600160162565,2675420912110600453,1161404511779373136,1009934544341696801,157067443657900805,16077939738241273857,16145687332565032626,288263567675818080,3521833603008692702,10592523632141999600,1225881810669639481,1166435615412720032,5971504901811867696,12695650855106445583,63333012724908806,12686658157508428257,2157523751182458785,1211782695832170961,1297536833304969951,234239961509925120,2440968671290384435,370181388703916128,16149380639946319398,436292819835949154,481990717573456607,2310384955215455747,82755498848313361,436882286945830433,18027342300473732594,72340388609987329,1166442201560072193,11584649176671866625,3761631877600922703,72343484744602020,1157883712269190148,12889021851217301518,77037286511935758,16213454396561867487,12754484282655838212,16145691139662676036,18084836256256018,4013604542510465281,15211813410378233779,4518213503604185910,3869536773934889963,12914980827618710239,1962227051331022641,18406030652630593371,1217420309386959862,5848299215782220475,1301792244304979491,2675456097088641877,2314602074804711909,2892762475727759701,1949586205904711909,16511693967726891602,10633882255750222769,2370351501144106322,3183470295996388667,5993714640054752661,6365936312583958965,3312729938124322075,1005808066764572969,2016299273808452441,16135117313641763765,17757470083145187089,2267475748460814278,5489313397071425016,8614697177420378291,8175002488122816491,8277368109530561515,16069107419612110712,16498307073899456626,13220555124264090379,2193735753286070705,8176975002799119115,7359927476292385393,2893604701530892386,1325771754262177838,7360635642669572582,7360678625355261474,7089248633599254817,7359079375468635676,12830301111686686242,1031653830302000675,5922816480173707883,2388352238966100578,2977535922428847393,5900308502238596646,7089709620765533782,2891986206557049382,16069603999197880859,16104881669683216417,3311556423267675601,16153116823502127980,12682421328532234337,6947935336129379075,433103887413216864,6945588799548600422,732709055503642654,6069492217750880609,6931057488239277104,1157478293988639046,4625278186556113328,3473405835675173699,218721467315913828,12745240135413793796,13115016504313659457,9404226469975767811,6998982368950359778,7070952810315063822,3310453326828954150,1305470363783729804,2427693234502312415,16106193104374206766,2168051571045140930,1234797150331605784,1302310147768008216,18357764038245556760,1618883274811952173,1734298496293738526,4399481288649675934,14955608601774045153,17429325792593318301,6780012979052215341,13898526461802824415,6067567180610039319,4689165592941511732,4698399226578878746,7232239049934902291,4734160701427499955,16231874777720692250,1908419569225147441,949680156625015201,2168051541495238600,18415020062602674911,16279437266613624828,16217395046510952706,5791084725381377524,3482077317938926303,6642235509868335120,1160528712797630605,17306112979093172240,526644418840801508,3313825650843713231,11608592161842351938,1009562965293139120,16069126050900020815,436674301020539762,76737187097411854,3310430645105238298,1590353487237145149,2892631616287566606,1234515292397317672,2441274675915005458,1144232145315041809,17487394857218274481,4264373869742645549,2440843339090727153,14568572483488685588,4408446658668262113,5913545036422583217,10759780168977068369,1248168151907186002,6134231108534023442,16312691313858646635,1522534580301664864,1324866521975362069,797430844052611346,2400750794326548754,2377918955832791775,5624999280645308945,1288660716729983563,2441411289162342942,12705250416117483024,6372063473773843954,6967268965829529648,3463324053804810512,16070288087238182416,794429105641685858,7350122024951414880,12686657950260967088,2157523751033560993,437236265130832226,1447857660717309425,1300151754091061515,1306240164616345102,16289838578071036478,6067495574831513104,4847636009123599412,1239634713561940243,6778789412379825172,12906774775124636516,1469936428012935745,1252195407172289310,2941658772648358166,17443104504607220001,17370962183429705005,1950776817062411565,1306361793088463073,9579801898339393826,1310004413930020338,1305500780624863521,2177405996667845406,12923983835992404859,12915175010954067509,4076566034459079095,3535098878371930847,17370202460307266395,6564859509353437968,1437405303979125563,6472481484684920143,18379998472991363120,266751360654856749,3463324051837934891,265777309375539984,16658236342177804331,1945556070077902320,16658234664232792288,1947255432870228230,11534476252884766736,15000326925866742704,6067477914682327997,4630618784094507056,16145457510210552579,18084975842705473,73753046366053427,2018914541007805185,12683266964827865140,4268007172670948275,242608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 230 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w16,w0,w2,w26,w62,w253],[w5,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w20,w26,w62,w253],[w6,w0,w1,w2,w26,w62,w253],[w13,w0,w1,w2,w26,w62,w253],[w47,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w43,w62,w253],[w108,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w26,w62,w135,w253],[w228,w0,w1,w2,w26,w62,w253],[w204,w0,w1,w2,w26,w62,w253],[w99,w0,w2,w26,w62,w253],[w0,w1,w29,w2,w26,w62,w253],[w0,w1,w2,w26,w114,w62,w253],[w42,w0,w1,w2,w26,w62,w253],[w30,w0,w1,w2,w26,w62,w253],[w0,w1,w109,w2,w26,w62,w253],[w0,w1,w2,w26,w62,w86,w253],[w110,w0,w1,w2,w26,w62,w253],[w87,w0,w1,w2,w26,w62,w253],[w0,w1,w2,w202,w26,w62,w253],[w0,w1,w2,w26,w62,w140,w253],[w65,w0,w1,w2,w26,w62,w253],[w192,w0,w1,w2,w26,w62,w253],[w261,w0,w1,w2,w26,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 230) (nx := stop_x_8) (decHints stop_P 2527 [4353639896056532667,14107168694336175211,17848099006558889651,2268445284685020128,1094927466284627900,429283432886911487,6846587140390173983,13167041754391586289,17671117422798437046,13497547247651749739,2258475718590281205,17560998365434858894,9186590345556942658,2158749605976340478,14319405411530025938,12948400588532200787,6004239156337005559,6004176071437932019,3667447370034139987,3499077506147153503,10806414760067020895,3268806147592664408,4574311089398035087,4123462702980102965,12928495555660429625,2159820414278396731,6337509386844877794,17530528975471113083,10931306763397493685,7564212511230866831,12946542344722036659,17706816333431145462,2440706862257151777,6608679856473055743,13788814502031521131,14785816185772689078,9358255406502355189,12347380800960036183,13785851977952220853,6004234394875951926,9174768483229179475,4341423806239706933,17677581762033846415,18425731117878802449,3877337548206241041,7726967202342206331,2808433135002040243,16103600393926272947,13093850034682409873,16103600353368058682,4013687172081856817,7852442911000620268,16110382555418277299,8013508316363436337,13563592200267927347,12776508665820870067,2530455392228199365,7642039086429985724,13505094285910828726,3817330606865089270,17561359567013515718,7738230686542483286,3683370922551241398,17711948739358101334,13064763914856150688,16099457063567320663,5758964721382114097,7631623857965037206,14708316094768049350,8877567919484247542,4015184998144637747,6572356608716157819,3941699942493684707,6573139124547453883,8878968952488670643,3503582184966404019,5730749852913349627,3726829364436348809,12337248029816715387,7142145739998866267,7734509586420292603,7726870421781051381,11887597955321148732,1952865283644162997,13046271966908349307,17678738866328779610,4286155283775198498,6366217535120062421,10584932381720124248,16092929068233170031,13814044307225689568,12904978092869892945,4435899926432800567,4013687017419813755,1374463286306306939,12784331187589078798,1995442610677462971,2120935617409446686,4013124071465054011,15542961437269927327,11608707502160575260,17372690396722456561,7717676259831004189,13526138266297300949,17977547031741315867,2078548772741697913,1635223908353280527,17660442718747931051,6121919086681322945,7888925376084047960,12775327519671915790,3321336414108323348,9948913032871127545,1815477391617309457,13237041616821402097,8877657782774086587,8879904254747421939,8870909821267988347,12902157053789419391,12913987491466819002,12932960680972852791,4518204832065054423,3869466720804451307,15705093172307293019,12948330184292151731,15048133500950917555,7716908850593771952,4353639896056560444,13132248483593141355,8870674810393032951,13454142936675482427,13641396668323788474,13455267719649634291,13165069347267802038,12367761964333972154,3599338389144550507,8892869695862202870,7162574519475069411,16588511932138108523,3667798114105685554,18000671526672014364,7187131339231378717,17086083825733908075,17517984144418656735,2158949313982297068,2158949294691513918,17133581814093379267,18041268333301528240,14944349560736858069,2160838186829250800,13322175055188163454,13167574962793334519,14320820908493028026,13167326596714841789,16858870946608168390,18239014243265309660,16275901429839941071,13454148615123377658,16275971798517008058,13454135489707515390,17506018671583950522,17428753665215291194,12338855272796042166,12747070248842288910,4103306389048466938,3941719737997408783,12906737928733701051,11465586049193614364,4232556177901339075,3738865046079606699,10633993723337192479,10634005750794654611,14092769972753150431,3868368531978895585,10013665170360843535,17514447261167319471,3529995219782930224,3312533211331717807,2047848888142312976,14102656224349051932,7738224030563446257,296664208927058614,8028387080953212806,9190526901861349510,5561493461443241600,2035184268980002294,12662700495963319310,17792304090169858812,5576091716363085562,3467546537032364223,16391759052754367291,7724680047915930513,12915263163140914099,4123946754409836091,4268062529386395961,12807114598129545663,984969956966478771,2158135077694929587,13619693668426183582,5833094947973839667,17415953087062555419,17387056005232529232,5255858347301753885,18383578193427955295,16130191485545036785,16104053895552957954,12775327557359218706,2878174124438539028,2169522719093254929,4304021429283585743,11737429009300783839,16078182669360544273,17587364806517527314,9170487664860352813,1590578884202328345,12933518657213608299,13481157634240510743,13614752156135136177,3310640030379676383,6061274997820940193,16074309257409533617,10634003549395294017,16226805019890000657,16083164849683832304,4294166006444538849,12759746754194969311,16073703440451768739,16225897371592146194,3314388600748735259,1998396725696076546,16085515624767024059,1950672113319916865,5833201321022274363,12329463433946557211,4746771661547322171,3437926980995702456,12464502560533756150,15768142105906461467,13465405401664772312,12951987209971350238,16276005749293759185,3310677553625127676,4259188696087870401,10167911407197952827,7584588886231948091,9491041513421407224,13152876743959115899,17752063515106706353,7740478003367077467,12949567596020513851,12980182521525199806,18294148780709260787,7375754568865527402,12948335195747739071,13162720828354620259,13131197088030508723,4279464298522325427,1582084756268469051,17928554072295862671,16085469442623721364,2512904076109076258,1491055504029493176,1245229577889964363,16077318168579387755,4317535527774319585,17411529657422920465,12403722280099758394,3166377305881950737,13809195281051954747,7715720669641437458,1709253595010636465,12806854918886258811,3310201662646348571,7148020900778066195,7717834813200218939,4746535307169176241,7237155131582532381,12775481901998769800,16077078671052379668,7543527305506592977,13768549288847806779,1252306614348542898,13406964628686782943,4286049514440602547,13491635953978953019,1962561442728844219,17560574768143350587,12806902392385401645,984945887554941875,16986799800764312347,17969103010726298079,2275161751773069235,1134092622375920122,13685240712893632753,4317610548736540139,16080945455909551387,12948888790463344881,16407101424062757841,1220774279408393713,12948888738948127677,14318001936455349190,14317190415587198643,17478255110129982963,1127860675997454090,4303738932928680185,4353639896056544363,17565101496421268587,12736086257413611037,17560587260802444787,62177083]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w26,w62,w253]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 66 [12894874116240161596,18167277896405809951,18243873179238780209,4376157691535244289,16121546065978277051,989451318369435729,6851646565009874875,940474838338704370,4333575956442853180,15083081874978639117,3404736]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11533717896761946385
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [17, 7]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 26) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127369__k13

theorem PEqualNP.Outside.V_meta_127369__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533717896761946385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11533717896761946385 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127369__k13.upper, PEqualNP.Outside.V_meta_127369__k13.lower⟩
