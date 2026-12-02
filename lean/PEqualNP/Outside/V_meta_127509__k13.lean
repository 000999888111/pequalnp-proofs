import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127509__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18216212550151634124
def w2 : Nat := 18378344610675883788
def w3 : Nat := 17072280789786094828
def w4 : Nat := 16782920098433788136
def w5 : Nat := 18374966859414961920
def w6 : Nat := 66992066674950382
def w7 : Nat := 17940362863843014904
def w8 : Nat := 18226345803934399728
def w9 : Nat := 17068903038525172960
def w10 : Nat := 768438411859724970
def w11 : Nat := 14468034567615334600
def w12 : Nat := 2497847057451721386
def w13 : Nat := 17361641481138401520
def w14 : Nat := 931696389470948590
def w15 : Nat := 14757395258967641292
def w16 : Nat := 9866974391696263406
def w17 : Nat := 14754017507706719424
def w18 : Nat := 9857404096456984780
def w19 : Nat := 12288259087233755784
def w20 : Nat := 11719107999768421026
def w21 : Nat := 12295014589755599520
def w22 : Nat := 57421771435671756
def w23 : Nat := 11718545041224934048
def w24 : Nat := 19140590478557252
def w25 : Nat := 2449995581255328256
def w26 : Nat := 17940925822386501882
def w27 : Nat := 2488276762212442760
def w28 : Nat := 25333134456914010
def w29 : Nat := 723401728380766730
def w30 : Nat := 65866149587976426
def w31 : Nat := 18229723555195321596
def w32 : Nat := 9404222468949967490
def w33 : Nat := 13889313184910721216
def w34 : Nat := 18391855615719571260
def w35 : Nat := 191968863329059498
def w36 : Nat := 17364456273855836410
def w37 : Nat := 3674993371882992384
def w38 : Nat := 18410996206198128512
def w39 : Nat := 3074316605982386858
def w40 : Nat := 18413248040372076424
def w41 : Nat := 12249977906276641280
def w42 : Nat := 17197820544983690922
def w43 : Nat := 47851476196393130
def w44 : Nat := 18085043209519168250
def w45 : Nat := 18442521884633399280
def w46 : Nat := 18377218693588909832
def w47 : Nat := 9991951188350372522
def w48 : Nat := 922126094231669964
def w49 : Nat := 8574984534393648896
def w50 : Nat := 17316604797659443280
def w51 : Nat := 1148435428713435120
def w52 : Nat := 9838263505978427528
def w53 : Nat := 16204198715729174752
def w54 : Nat := 790956753599204090
def w55 : Nat := 14699973487531969536
def w56 : Nat := 17348130476094714048
def w57 : Nat := 12442509728149187756
def w58 : Nat := 13455272147882261178
def w59 : Nat := 18388477864458649392
def w60 : Nat := 1084258154755919628
def w61 : Nat := 3688504376926679856
def w62 : Nat := 18422818335611355050
def w63 : Nat := 18432388630850633676
def w64 : Nat := 12307399677712313036
def w65 : Nat := 1012762419733073422
def w66 : Nat := 17149969068787297792
def w67 : Nat := 12297266423929547432
def w68 : Nat := 71495735022846206
def w69 : Nat := 14766965554206919918
def w70 : Nat := 18376092776501935876
def w71 : Nat := 12288822045777242762
def w72 : Nat := 9856278179370010824
def w73 : Nat := 57984729979158734
def w74 : Nat := 17577817561837401072
def w75 : Nat := 2459565876494606882
def w76 : Nat := 54044020174749888
def w77 : Nat := 1080880403494997760
def w78 : Nat := 18414373957459050380
def w79 : Nat := 633891319966337228
def w80 : Nat := 9847833801217706154
def w81 : Nat := 17510262536618963712
def w82 : Nat := 3732415143318664140
def w83 : Nat := 16927600444109941482
def w84 : Nat := 12286007253059807872
def w85 : Nat := 4340410370284600380
def w86 : Nat := 12153149036796881064
def w87 : Nat := 18422255377067868072
def w88 : Nat := 17721934948970067440
def w89 : Nat := 11596945995831746800
def w90 : Nat := 9259542123273814144
def w91 : Nat := 38281180957114504
def w92 : Nat := 17294086455919964160
def w93 : Nat := 17216961135462248174
def w94 : Nat := 18374403900871474942
def w95 : Nat := 2814792717434890
def w96 : Nat := 12316969972951591662
def w97 : Nat := 12252792698994076170
def w98 : Nat := 12658122850304700330
def w99 : Nat := 3038287259199220266
def w100 : Nat := 70932776479359228
def w101 : Nat := 12587190073825341102
def w102 : Nat := 14719114078010526788
def w103 : Nat := 6124988953138320640
def w104 : Nat := 18446462603027742720
def w105 : Nat := 17506321826814554866
def w106 : Nat := 12731870419501494448
def w107 : Nat := 3617008641903833650
def w108 : Nat := 5787213827046133840
def w109 : Nat := 11574427654092267680
def w110 : Nat := 3472328296227680304
def w111 : Nat := 71495674893304048
def w112 : Nat := 17216848547189524616
def w113 : Nat := 3526372316402430192
def w114 : Nat := 14757245141270676548
def w115 : Nat := 17216698429492559872
def w116 : Nat := 14757170082422194176
def w117 : Nat := 17216773488341042244
def w118 : Nat := 18442240478376099840
def w119 : Nat := 4919131752989213764
def w120 : Nat := 18062513142518968320
def w121 : Nat := 17215572529585455104
def w122 : Nat := 14753980029822085802
def w123 : Nat := 18216203169943057476
def w124 : Nat := 17216886076613765802
def w125 : Nat := 18212834798890712256
def w126 : Nat := 2459715994191571626
def w127 : Nat := 18368494034460737536
def w128 : Nat := 280280975867626
def w129 : Nat := 70932724939751664
def w130 : Nat := 18369807581489048234
def w131 : Nat := 153872984441006762
def w132 : Nat := 262688789819114
def w133 : Nat := 18374388447579140336
def w134 : Nat := 66991044472733696
def w135 : Nat := 9866973953609599112
def w136 : Nat := 17908837185407744136
def w137 : Nat := 4971767573646361668
def w138 : Nat := 18446650250148948650
def w139 : Nat := 14771675569963632810
def w140 : Nat := 18369883817158569984
def w141 : Nat := 18429010879589711808
def w142 : Nat := 18229445395933298688
def w143 : Nat := 14771525306237779968
def w144 : Nat := 18438017529090735936
def w145 : Nat := 1220670044140253424
def w146 : Nat := 17357137125595738176
def w147 : Nat := 71495692073173236
def w148 : Nat := 187647121205930
def w149 : Nat := 3472480621537835706
def w150 : Nat := 3741984416355726080
def w151 : Nat := 4203355644554990
def w152 : Nat := 12297641735351828480
def w153 : Nat := 6148820867675914240
def w154 : Nat := 17601461820663854148
def w155 : Nat := 17215835218375274218
def w156 : Nat := 2461817710668554794
def w157 : Nat := 17649885051496758512
def w158 : Nat := 18394108034009071564
def w159 : Nat := 13021098654062361660
def w160 : Nat := 17601471200872430796
def w161 : Nat := 4919281870686178508
def w162 : Nat := 6076759957906455804
def w163 : Nat := 6072256152119606476
def w164 : Nat := 3602876266761420
def w165 : Nat := 3746713415867891712
def w166 : Nat := 3746751529407685290
def w167 : Nat := 18226341405887887600
def w168 : Nat := 18432388338792857480
def w169 : Nat := 3732489618051594120
def w170 : Nat := 18216207860047345800
def w171 : Nat := 14757320200119158920
def w172 : Nat := 18442428082547632800
def w173 : Nat := 3692670220326862848
def w174 : Nat := 3692707784110842410
def w175 : Nat := 3452792929535052
def w176 : Nat := 18226337007841375472
def w177 : Nat := 18432388046735081284
def w178 : Nat := 3732564092784524100
def w179 : Nat := 3732414559203111748
def w180 : Nat := 18158781982622938112
def w181 : Nat := 3612504973555937826
def w182 : Nat := 13889359544787725034
def w183 : Nat := 18158790778715962368
def w184 : Nat := 14757357729543400106
def w185 : Nat := 13889288901165623978
def w186 : Nat := 18429010054955990784
def w187 : Nat := 3526583422635012336
def w188 : Nat := 17348129651460993024
def w189 : Nat := 17294098181180684970
def w190 : Nat := 14753792382700879872
def w191 : Nat := 18442334280461866320
def w192 : Nat := 14754055071490698986
def w193 : Nat := 225176545447116
def w194 : Nat := 18368774315436605162
def w195 : Nat := 155939516545892906
def w196 : Nat := 18446740504591727808
def w197 : Nat := 233905705701015552
def w198 : Nat := 3732414267145335552
def w199 : Nat := 18158777584576425984
def w200 : Nat := 16204128072107073696
def w201 : Nat := 18229710309516177648
def w202 : Nat := 18446687779573189836
def w203 : Nat := 17578618951195413708
def w204 : Nat := 57420895262343168
def w205 : Nat := 16141088715375159978
def w206 : Nat := 17212945383989226144
def w207 : Nat := 18212820780117454848
def w208 : Nat := 12297791853048793224
def w209 : Nat := 3689517697150995660
def w210 : Nat := 12316932151469574280
def w211 : Nat := 12316969680893815466
def w212 : Nat := 5859557311303996500
def w213 : Nat := 18375811335884898060
def w214 : Nat := 18216198479838769152
def w215 : Nat := 17294100526232829132
def w216 : Nat := 18442296759627559728
def w217 : Nat := 12144141700101089416
def w218 : Nat := 6072070850050544708
def w219 : Nat := 18212556897326727168
def w220 : Nat := 18215934597048041472
def w221 : Nat := 277953103592652
def w222 : Nat := 18442243983069414192
def w223 : Nat := 3655652824906956
def w224 : Nat := 18446687728033582272
def w225 : Nat := 17297478225954143436
def w226 : Nat := 7378697629483820646
def w227 : Nat := 17795682518166861558
def w228 : Nat := 28710885717835878
def w229 : Nat := 71776119077928960
def w230 : Nat := 18229630835441313960
def w231 : Nat := 1229951820656388778
def w232 : Nat := 1075813776603614958
def w233 : Nat := 1152640029898506240
def w234 : Nat := 16204022106673922112
def w235 : Nat := 18374392862805521652
def w236 : Nat := 66991336530509892
def w237 : Nat := 1157619374464479408
def w238 : Nat := 67555025218437360
def w239 : Nat := 18229538115687306324
def w240 : Nat := 262705969688302
def w241 : Nat := 18374176516712837168
def w242 : Nat := 16204214169021509358
def w243 : Nat := 17213020425657839328
def w244 : Nat := 13889326430589865164
def w245 : Nat := 17216923606038006988
def w246 : Nat := 18438017254212828928
def w247 : Nat := 1220740412884447472
def w248 : Nat := 17357136850717831168
def w249 : Nat := 17651002172490708212
def w250 : Nat := 15983518966682279376
def w251 : Nat := 17650732843681447936
def w252 : Nat := 4971692514797879296
def w253 : Nat := 4919056694140731392
def w254 : Nat := 17601457130559565824
def w255 : Nat := 13527405908887011328
def w256 : Nat := 18139355811178868736
def w257 : Nat := 16927554084232937664
def w258 : Nat := 3689292520605548544
def w259 : Nat := 18374686483949813760
def w260 : Nat := 18443441437131686980
def w261 : Nat := 15914683491453522000
def w262 : Nat := 18392982082562359232
def w263 : Nat := 12749744355404689648
def w264 : Nat := 4629912348881109184
def w265 : Nat := 17651011002943470844
def w266 : Nat := 19141174594109644
def w267 : Nat := 13474826163322893056
def w268 : Nat := 307384744952466636
def w269 : Nat := 13522676909374845696
def w270 : Nat := 4919244341261937322
def w271 : Nat := 14450010514015174656
def w272 : Nat := 17215797654591294656
def w273 : Nat := 13527180715161695024
def w274 : Nat := 18429010604711804800
def w275 : Nat := 3526442685146624240
def w276 : Nat := 13889242541288620160
def w277 : Nat := 18229719139968940280
def w278 : Nat := 17348130201216807040
def w279 : Nat := 70932759299490040
def w280 : Nat := 57421479377895560
def w281 : Nat := 3675068138673698560
def w282 : Nat := 922121404127381640
def w283 : Nat := 18216119899117103240
def w284 : Nat := 14758164633639422090
def w285 : Nat := 14757432788391882478
def w286 : Nat := 18429010329833897792
def w287 : Nat := 3526513053890818288
def w288 : Nat := 13889171897666519104
def w289 : Nat := 18229714724742558964
def w290 : Nat := 17348129926338900032
def w291 : Nat := 70932742119620852
def w292 : Nat := 57421187320119364
def w293 : Nat := 3675142905464404736
def w294 : Nat := 18062524867779689130
def w295 : Nat := 922116714023093316
def w296 : Nat := 13889101254044418048
def w297 : Nat := 3472540227093983472
def w298 : Nat := 16927529800487840426
def w299 : Nat := 57608542383549098
def w300 : Nat := 3688729501932519408
def w301 : Nat := 18216027248082572356
def w302 : Nat := 3688654503213579194
def w303 : Nat := 14758014507352522752
def w304 : Nat := 6148895926524396612
def w305 : Nat := 18428785754583872256
def w306 : Nat := 13527593556008217258
def w307 : Nat := 1244138381106221380
def w308 : Nat := 3732358192052305920
def w309 : Nat := 56951266358220
def w310 : Nat := 2516987355872502442
def w311 : Nat := 57646071807790284
def w312 : Nat := 16348808417783227042
def w313 : Nat := 18229498378649874480
def w314 : Nat := 66991774617174186
def w315 : Nat := 1075809086499326634
def w316 : Nat := 2517136889453914794
def w317 : Nat := 16348817248235989674
def w318 : Nat := 57496538226377932
def w319 : Nat := 13889317600137102532
def w320 : Nat := 18229670572478745804
def w321 : Nat := 67178691593939626
def w322 : Nat := 14771750482783227084
def w323 : Nat := 16204139110173026986
def w324 : Nat := 18226332609794863344
def w325 : Nat := 18432387754677305088
def w326 : Nat := 3732638567517454080
def w327 : Nat := 1229839232383665220
def w328 : Nat := 17578671933911989500
def w329 : Nat := 14356099988914380
def w330 : Nat := 3612725459997096618
def w331 : Nat := 18442465603381939392
def w332 : Nat := 18375811284345290496
def w333 : Nat := 17348130682253144304
def w334 : Nat := 845281080519625386
def w335 : Nat := 13455254486976735914
def w336 : Nat := 17578658688232845552
def w337 : Nat := 14106383374721741040
def w338 : Nat := 12302614457078229674
def w339 : Nat := 14700029562624999168
def w340 : Nat := 13889366167627297008
def w341 : Nat := 18158794077250846464
def w342 : Nat := 14450075015834041002
def w343 : Nat := 14754073788958179312
def w344 : Nat := 307595851185048780
def w345 : Nat := 12605200057112636074
def w346 : Nat := 11683088033193831082
def w347 : Nat := 18445242875265067690
def w348 : Nat := 18445843354642861260
def w349 : Nat := 4918155970779073740
def w350 : Nat := 16927604859336322798
def w351 : Nat := 18429010931129319372
def w352 : Nat := 16927342153366634496
def w353 : Nat := 8391460049216894068
def w354 : Nat := 13310591802206107832
def w355 : Nat := 8606510212828919664
def w356 : Nat := 2516987647930278638
def w357 : Nat := 16348879061405328098
def w358 : Nat := 1296755218007916544
def w359 : Nat := 17361376567555522560
def w360 : Nat := 16203951463051821056
def w361 : Nat := 1157690018086580464
def w362 : Nat := 67253750442421998
def w363 : Nat := 6076574518398440532
def w364 : Nat := 17447774138291909154
def w365 : Nat := 13474975696904305408
def w366 : Nat := 17578393774649966592
def w367 : Nat := 13524516048731159472
def w368 : Nat := 17650807902529930308
def w369 : Nat := 14467813806296268800
def w370 : Nat := 3708432819026329600
def w371 : Nat := 14738254668489084040
def w372 : Nat := 3616953451574067200
def w373 : Nat := 14829509151453675520
def w374 : Nat := 14761955157027389440
def w375 : Nat := 3617229403222899450
def w376 : Nat := 18084767257870336000
def w377 : Nat := 14468089757945101050
def w378 : Nat := 18374348710541708492
def w379 : Nat := 19365474966228172
def w380 : Nat := 18422537230001766400
def w381 : Nat := 15914838024376868060
def w382 : Nat := 15914595186925895680
def w383 : Nat := 2464313421675560960
def w384 : Nat := 9857253686702243840
def w385 : Nat := 8318992938620354560
def w386 : Nat := 17221708680643202252
def w387 : Nat := 4629925594560253132
def w388 : Nat := 12321567108377804800
def w389 : Nat := 8319081243147980880
def w390 : Nat := 12731729132257292336
def w391 : Nat := 12316782909945938124
def w392 : Nat := 13455119822572105776
def w393 : Nat := 6147694899049332720
def w394 : Nat := 17578572591318409890
def w395 : Nat := 3472398939849781360
def w396 : Nat := 3689330050029789730
def w397 : Nat := 1152651755159227050
def w398 : Nat := 3472469583471882416
def w399 : Nat := 57608834441325294
def w400 : Nat := 3746714292041220300
def w401 : Nat := 17578605705516269760
def w402 : Nat := 12302426809957023744
def w403 : Nat := 3472553472773127420
def w404 : Nat := 18374311181117467306
def w405 : Nat := 12316782033772609536
def w406 : Nat := 18157293974023023274
def w407 : Nat := 13455066839855529984
def w408 : Nat := 1157513409031327824
def w409 : Nat := 6076570103172059216
def w410 : Nat := 3675217672255110912
def w411 : Nat := 922112023918804992
def w412 : Nat := 6147507294877799760
def w413 : Nat := 1152654100211371212
def w414 : Nat := 3472275313511104512
def w415 : Nat := 14355223815585792
def w416 : Nat := 17524614461899665408
def w417 : Nat := 230528005979701248
def w418 : Nat := 3688448095675219968
def w419 : Nat := 14450019894223751304
def w420 : Nat := 18062249259728240640
def w421 : Nat := 614750729487779976
def w422 : Nat := 307375364743889988
def w423 : Nat := 14070312864972
def w424 : Nat := 17524350579108937728
def w425 : Nat := 14987923264947342540
def w426 : Nat := 13835283235048836300
def w427 : Nat := 15986896717943201244
def w428 : Nat := 9839389423065401484
def w429 : Nat := 12299049110235709440
def w430 : Nat := 13527330841448594362
def w431 : Nat := 9838826464521914506
def w432 : Nat := 18446518884279202608
def w433 : Nat := 14467963923993233544
def w434 : Nat := 3616990980998308386
def w435 : Nat := 6076556857492915268
def w436 : Nat := 19215357269263428
def w437 : Nat := 9857403804399208584
def w438 : Nat := 2464350951099802146
def w439 : Nat := 4923916827594409028
def w440 : Nat := 1229764173535182848
def w441 : Nat := 4957412933946328268
def w442 : Nat := 14178673876263027908
def w443 : Nat := 18374967735588290508
def w444 : Nat := 17361429550272098352
def w445 : Nat := 18084954904991541930
def w446 : Nat := 14757382013288497344
def w447 : Nat := 3689345503322124336
def w448 : Nat := 17361640450346250240
def w449 : Nat := 71777149870080240
def w450 : Nat := 14757448241684217084
def w451 : Nat := 14757170958595522764
def w452 : Nat := 12321754755499010730
def w453 : Nat := 18446727516610621680
def w454 : Nat := 264913582878960
def w455 : Nat := 18446744069414584320

def s0_T : Nat := 162132060524249664
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0,2],[0,1,2,1,0],[1,2,0],[1],[0,1,2,0,1,0],[0,2,1],[1,2,0,1]],[6,9],[0,1,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [64,512]
def s0_QM : List Nat := [1,2,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 16383 2 14 16384 16385 268435455 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[2,10,42,0,3,37,38,15,16,50,26,5,6,135,11,131],[14,33,62,20,22,23,24,464,19,43,142,195,315,63,103,8],[4,12,163,166,18,44,21,71,278,287,200,476,41,230,233,31],[246,65,614,70,76,86,162,91,36,75,107,7,105,134,101,183],[139,165,17,72,73,74,1,648,106,194,369,28,29,215,32,40],[48,49,234,51,326,314,52,55,140,427,705,111,64,433,158,68],[46,341,437,259,77,172,169,156,295,84,269,83,272,45,47,168],[180,181,120,121,13,197,25,110,129,34,136,125,185,556,190,652],[102,564,565,109,662,479,482,117,671,380,486,381,481,490,668,193],[126,587,588,393,407,317,596,229,507,604,580,676,408,237,54,686],[56,379,333,610,152,527,122,621,69,494,164,395,718,712,61,535],[262,79,340,353,173,174,175,359,431,454,87,403,404,178,365,495],[608,274,717,483,624,549,273,459,244,66,428,429,364,307,308,309],[191,316,137,78,436,199,201,85,446,141,82,27,390,212,453,394],[99,460,35,104,211,182,224,225,253,336,133,313,276,338,88,226],[223,377,388,292,113,266,176,177,114,356,357,118,279,258,39,59],[179,254,277,9]]
def s0_d_2_0 : List (List Nat) := [[w0,w1,w2],[w0,w3,w2],[w0,w4,w5],[w6,w0,w7],[w6,w0,w8],[w0,w9,w5],[w10,w11,w5],[w6,w12,w13],[w14,w0,w13],[w10,w15,w2],[w16,w0,w13],[w10,w17,w5],[w18,w19,w13],[w6,w20,w13],[w18,w21,w13],[w22,w23,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_0 : LevelN true s0_T 2 s0_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_d_2_1 : List (List Nat) := [[w24,w25,w13],[w22,w0,w26],[w22,w27,w13],[w28,w29,w15],[w30,w0,w31],[w32,w33,w5],[w0,w31,w34],[w35,w33,w5],[w18,w0,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_1 : LevelN true s0_T 2 s0_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_d_2 : List (List Nat) := (s0_d_2_0 ++ s0_d_2_1)
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := (LevelN_append s0_l_2_0 s0_l_2_1)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 25 = s0_d_2.length := rfl
def s0_d_3_0 : List (List Nat) := [[w0,w15,w13,w5],[w22,w12,w13,w5],[w22,w0,w8,w5],[w22,w37,w0,w13],[w10,w15,w13,w5],[w0,w15,w13,w38],[w39,w15,w13,w5],[w0,w15,w7,w40],[w10,w13,w1,w5],[w41,w15,w42,w13],[w43,w15,w42,w13],[w19,w15,w13,w5],[w0,w3,w44,w5],[w0,w3,w5,w45],[w22,w0,w7,w5],[w19,w15,w13,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_0 : LevelN true s0_T 3 s0_d_3_0 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 6 [812809718509]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_1 : List (List Nat) := [[w18,w0,w13,w5],[w0,w15,w13,w46],[w47,w15,w13,w5],[w0,w15,w13,w40],[w10,w48,w13,w5],[w10,w15,w44,w5],[w22,w49,w0,w13],[w10,w15,w50,w5],[w10,w33,w15,w5],[w43,w48,w0,w13],[w10,w15,w5,w45],[w51,w0,w15,w13],[w52,w0,w53,w5],[w6,w52,w0,w13],[w54,w0,w15,w5],[w6,w0,w55,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_1 : LevelN true s0_T 3 s0_d_3_1 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 12 [4540669379495132443,1543566367]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_2 : List (List Nat) := [[w52,w0,w56,w5],[w22,w52,w41,w13],[w0,w57,w15,w5],[w52,w58,w13,w5],[w52,w0,w13,w59],[w22,w19,w15,w13],[w22,w60,w0,w15],[w0,w15,w13,w2],[w22,w21,w15,w13],[w22,w0,w31,w45],[w22,w61,w0,w13],[w19,w15,w13,w62],[w6,w0,w13,w31],[w18,w0,w13,w63],[w0,w64,w15,w13],[w18,w0,w13,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_2 : LevelN true s0_T 3 s0_d_3_2 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 10 [1094640855772606735,391932004036]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_3 : List (List Nat) := [[w43,w65,w15,w5],[w43,w15,w66,w13],[w6,w0,w15,w13],[w19,w15,w56,w5],[w6,w0,w15,w53],[w67,w15,w13,w5],[w68,w0,w15,w13],[w6,w65,w0,w15],[w6,w0,w69,w13],[w0,w15,w13,w70],[w71,w15,w13,w5],[w72,w0,w13,w5],[w73,w0,w15,w13],[w22,w0,w13,w74],[w24,w75,w13,w5],[w24,w41,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_3 : LevelN true s0_T 3 s0_d_3_3 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 9 [9733675240297838187,8]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_4 : List (List Nat) := [[w76,w0,w31,w5],[w76,w77,w0,w15],[w0,w15,w13,w78],[w79,w0,w13,w5],[w22,w80,w0,w13],[w43,w22,w75,w13],[w22,w0,w69,w13],[w22,w0,w15,w36],[w22,w20,w13,w5],[w22,w0,w13,w81],[w22,w82,w0,w13],[w18,w41,w0,w13],[w41,w15,w13,w62],[w0,w83,w31,w5],[w84,w15,w13,w5],[w30,w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_4 : LevelN true s0_T 3 s0_d_3_4 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 10 [10019042177827638412,139]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_5 : List (List Nat) := [[w85,w0,w15,w5],[w85,w0,w33,w5],[w85,w0,w31,w5],[w86,w0,w33,w5],[w0,w15,w13,w87],[w35,w15,w13,w5],[w0,w15,w36,w62],[w0,w69,w36,w5],[w18,w0,w88,w5],[w43,w15,w88,w5],[w18,w89,w0,w5],[w43,w18,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_5 : LevelN true s0_T 3 s0_d_3_5 := levelStep_fast (nl := 25) (nx := s0_x_2) (decHints s0_P 11 [18066487914590620860,196160416]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3 : List (List Nat) := ((s0_d_3_0 ++ (s0_d_3_1 ++ s0_d_3_2)) ++ (s0_d_3_3 ++ (s0_d_3_4 ++ s0_d_3_5)))
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := (LevelN_append (LevelN_append s0_l_3_0 (LevelN_append s0_l_3_1 s0_l_3_2)) (LevelN_append s0_l_3_3 (LevelN_append s0_l_3_4 s0_l_3_5)))
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 92 = s0_d_3.length := by decide +kernel
def s0_d_4_0 : List (List Nat) := [[w22,w0,w55,w13,w5],[w22,w0,w15,w13,w5],[w90,w0,w15,w13,w5],[w52,w0,w15,w13,w40],[w0,w15,w3,w13,w5],[w0,w15,w13,w40],[w91,w0,w15,w13,w5],[w10,w15,w92,w13,w5],[w10,w0,w15,w13,w5],[w10,w15,w13,w5],[w52,w0,w93,w13,w5],[w52,w0,w13,w5,w63],[w22,w52,w0,w13,w5],[w52,w41,w15,w13,w5],[w43,w0,w55,w15,w13],[w22,w0,w15,w13,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4_0 : LevelN true s0_T 4 s0_d_4_0 := levelStep_fast (nl := 92) (nx := s0_x_3) (decHints s0_P 66 [17346756516115427571,17514440972812934196,9011550012694326356,11888862342512889359,13597769980733000524,5752503066839464875,1580867999854753022,7753891802169602655,7346883281464549179,6894368266079]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_d_4_1 : List (List Nat) := [[w22,w0,w15,w13,w45],[w0,w15,w13,w62,w63],[w43,w15,w93,w13,w5],[w19,w15,w13,w5,w63],[w19,w0,w15,w13,w5],[w19,w15,w13,w5],[w0,w15,w13,w94,w5],[w6,w0,w15,w93,w13],[w6,w0,w15,w13,w5],[w6,w0,w15,w13],[w95,w0,w15,w13,w5],[w0,w96,w15,w13,w5],[w24,w0,w15,w13,w5],[w97,w0,w15,w13,w5],[w52,w0,w15,w13,w5],[w76,w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4_1 : LevelN true s0_T 4 s0_d_4_1 := levelStep_fast (nl := 92) (nx := s0_x_3) (decHints s0_P 62 [6911800512421689695,2256863473520999867,16050184646333264374,2240242225795513715,2279367608600297401,5572910347789844987,8027381698316595487,2276974102936520439,13671819074178566079,29296104188]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_d_4_2 : List (List Nat) := [[w0,w98,w15,w13,w5],[w80,w0,w15,w13,w5],[w0,w15,w93,w13,w5],[w22,w77,w0,w15,w13],[w22,w41,w0,w15,w13],[w43,w22,w0,w15,w13],[w22,w0,w13,w31,w5],[w43,w29,w15,w13,w5],[w22,w37,w0,w15,w13],[w22,w37,w0,w13],[w43,w41,w15,w13,w5],[w43,w0,w15,w13,w5],[w0,w15,w83,w13,w5],[w99,w0,w15,w13,w5],[w41,w0,w15,w13,w62],[w41,w15,w13,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4_2 : LevelN true s0_T 4 s0_d_4_2 := levelStep_fast (nl := 92) (nx := s0_x_3) (decHints s0_P 64 [13746164514367418140,3442711467347906767,15491477654382768837,18406031894528848175,2240534282105204576,17595391062814422495,13963925763761863991,17690117977233478847,3424978169474199399,18194310188293396476,215]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_d_4_3 : List (List Nat) := [[w86,w0,w15,w13,w5],[w100,w0,w15,w13,w5],[w43,w0,w15,w13,w62],[w41,w0,w15,w13,w5],[w43,w0,w15,w36,w5],[w0,w101,w15,w13,w5],[w0,w15,w13,w2],[w43,w0,w102,w13,w5],[w18,w0,w15,w13,w5],[w18,w0,w13,w5],[w0,w15,w13,w31,w5],[w43,w103,w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4_3 : LevelN true s0_T 4 s0_d_4_3 := levelStep_fast (nl := 92) (nx := s0_x_3) (decHints s0_P 42 [15005979656946122031,15078042729830017017,17852708709244402384,2054474375787417384,4573671777404252479,4582680076212865266,905168244486152948]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_d_4 : List (List Nat) := ((s0_d_4_0 ++ s0_d_4_1) ++ (s0_d_4_2 ++ s0_d_4_3))
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := (LevelN_append (LevelN_append s0_l_4_0 s0_l_4_1) (LevelN_append s0_l_4_2 s0_l_4_3))
def s0_x_4 := toC16 s0_d_4
theorem s0_n_4 : 60 = s0_d_4.length := rfl
def s0_d_5 : List (List Nat) := [[w52,w0,w15,w13,w5],[w0,w15,w93,w13,w5],[w22,w0,w15,w13,w5],[w41,w0,w15,w13,w5],[w0,w15,w13,w31,w5],[w43,w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelN true s0_T 5 s0_d_5 := levelStep_fast (nl := 60) (nx := s0_x_4) (decHints s0_P 171 [17492126050650682687,720452666203794904,4175574743025054843,1138412302988285087,14104728198181786616,6481445395184258326,11813159799103288991,13402653802909448351,1142221744152526747,4592453335241445877,4552859881536459259,12642641737244004783,17813336753170413252,8929274320943230785,15830059167556237487,12664959153190324988,18145622992182307581,3673317835309833722,3403588499715914031,13775882338749632763,14321380791835357909,9363682872285414397,2282189351326105371,13780366104352242684,13893499022108077997,17640479055902874873,8587467643740]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
def s0_x_5 := toC16 s0_d_5
theorem s0_n_5 : 6 = s0_d_5.length := rfl
def s0_d_6 : List (List Nat) := [[w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_6 : LevelN true s0_T 6 s0_d_6 := levelStep_fast (nl := 6) (nx := s0_x_5) (decHints s0_P 24 [17639262439453995251,4277448738832323633,1880932273741227]) s0_cfg s0_l_5 s0_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 7 := lowSearch s0_B s0_l_6 (by decide +kernel)

def s1_T : Nat := 6074353144132562944
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[12,13,14,19,22,26,28],[3,4,5,6,8,9,10,15,17,20,23,27,29])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4096,8192,16384,524288,4194304,67108864,268435456]
def s1_QM : List Nat := [8,16,32,64,256,512,1024,32768,131072,1048576,8388608,134217728,536870912]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_7 : List (List Nat) := [[w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_7 : LevelN true s1_T 7 s1_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [94176]) s1_cfg (LevelN_nil true s1_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 8 := lowSearch s1_B s1_l_7 (by decide +kernel)

def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s2_d_2 : List (List Nat) := [[w52,w93,w13],[w0,w15,w105],[w0,w106,w15],[w0,w3,w13],[w99,w15,w13],[w86,w15,w13],[w107,w0,w13],[w29,w108,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 8 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w52,w0,w15,w13],[w0,w15,w93,w13],[w75,w0,w15,w13],[w109,w0,w15,w13],[w0,w15,w13,w44],[w29,w0,w15,w13],[w110,w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 8) (nx := s2_x_2) (decHints s2_P 10 [581519483136]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 7 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 7) (nx := s2_x_3) (decHints s2_P 12 [451118976617130256]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 15625477333024561368
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [2,4,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 8391460049216894068
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 6034915586180404160
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,7,9,12,14],[1,2,4,11,13,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,128,512,4096,16384]
def s5_QM : List Nat := [2,4,16,2048,8192,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 5 6 64 17043521 1073741823 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [45024]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 6287121013662570304
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,9,10,12],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [64,512,1024,4096]
def s6_QM : List Nat := [2,4,16,128,2048,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 4 6 64 266305 16777215 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_4 : List (List Nat) := [[w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 3615955387073590340
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (67555025218437360,5,[0,4,1],false) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (868082074056920076,3,[4,3,0],true) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (6148820867675914240,5,[2,3,1],false) := mkSlice (w := 16) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (57421771435671756,3,[4,2,0],true) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (1085102592571150095,6,[3,0,4,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (71776119077928960,3,[2,1,0],false) := mkSlice (w := 16) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SliceProp true s7_R s7_T (1080880403494997760,5,[0,4,1],false) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SliceProp true s7_R s7_T (71777214294589695,6,[2,0,4,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_12 : SliceProp true s7_R s7_T (6124988953138320640,3,[4,1,2],false) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_13 : SliceProp true s7_R s7_T (1085086035472220160,3,[3,1,0],false) := mkSlice (w := 16) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(67555025218437360,5,[0,4,1],false),(868082074056920076,3,[4,3,0],true),(280375465148160,3,[0,1,2],false),(4222189076152335,3,[0,4,1],false),(264913582878960,3,[0,1,3],false),(6148820867675914240,5,[2,3,1],false),(57421771435671756,3,[4,2,0],true),(1085102592571150095,6,[3,0,4,1],false),(12297829382473034410,5,[1,2,3,4],false),(71776119077928960,3,[2,1,0],false),(1080880403494997760,5,[0,4,1],false),(71777214294589695,6,[2,0,4,1],false),(6124988953138320640,3,[4,1,2],false),(1085086035472220160,3,[3,1,0],false)]
set_option maxRecDepth 16384 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,1,2)]),(4,[]),(0,[(3,1,2)]),(5,[(2,0,1)]),(5,[]),(6,[]),(7,[]),(0,[(0,0,2)]),(5,[(0,0,1),(1,0,1)]),(7,[(3,1,3)]),(8,[]),(0,[(0,1,2),(1,3,0)]),(5,[(2,0,2)]),(5,[(0,1,2),(3,3,0)]),(9,[]),(5,[(1,1,2),(0,3,0)]),(0,[(1,0,2),(0,3,1)]),(5,[(1,0,2),(2,3,1)]),(10,[(1,0,2),(2,3,1)]),(11,[(1,1,3),(2,4,2)]),(10,[(2,0,2)]),(0,[(2,0,1),(3,3,2)]),(7,[(0,1,3)]),(10,[]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(7,[(2,1,2),(3,4,3)]),(0,[(0,1,2),(3,3,0)]),(12,[]),(10,[(0,1,2)]),(7,[(0,2,3),(1,4,1)]),(7,[(0,2,3),(3,4,1)]),(5,[(0,0,2),(1,3,1)]),(13,[]),(10,[(3,1,2)]),(7,[(0,0,3),(3,4,2)]),(10,[(2,1,2)]),(5,[(0,1,2)]),(7,[(3,2,3)]),(10,[(1,1,2),(0,3,0)]),(11,[(1,2,3),(0,4,1)]),(10,[(1,1,2),(2,3,0)]),(11,[(1,2,3),(2,4,1)]),(0,[(2,1,2)]),(5,[(0,0,2)]),(10,[(0,0,2)]),(5,[(1,0,2)]),(5,[(3,1,2)]),(10,[(3,0,2)]),(5,[(0,0,1)]),(5,[(1,0,1)]),(5,[(3,0,2)]),(10,[(1,0,2)]),(0,[(1,0,2)]),(5,[(2,1,2)]),(11,[(2,1,3)]),(7,[(0,2,3)]),(7,[(2,1,2)]),(7,[(0,1,2)]),(0,[(3,0,1)]),(10,[(0,0,1)]),(7,[(3,1,2)]),(7,[(1,1,2)]),(10,[(1,0,1)]),(10,[(2,0,1),(3,3,2)]),(10,[(2,0,1)]),(5,[(3,1,2),(2,1,2)]),(11,[(1,2,3)]),(10,[(0,1,2),(1,3,0)]),(10,[(0,1,2),(3,3,0)]),(5,[(1,1,2)]),(10,[(1,1,2)]),(5,[(0,1,2),(1,3,0)]),(10,[(3,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[2,6,10,12,13,14,17,18,19,21,25,28,29],[0,1,3,4,5,7,8,9,11,15,16,20,22,23,24,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,64,1024,4096,8192,16384,131072,262144,524288,2097152,33554432,268435456,536870912]
def s7_QM : List Nat := [1,2,8,16,32,128,256,512,2048,32768,65536,1048576,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 80 80 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,8,1,2,11,9,28,15,10,6,0,56,5,14,52,50],[19,17,27,7,16,44,59,68,53,63,29,31,12,30,33,62],[54,4,36,20,65,40,55,49,58,22,60,13,18,21,37,71],[64,51,38,67,43,69,39,32,57,24,73,89,61,84,95,46],[48,93,114,88,96,97,26,99,83,86,90,94,117,128,233,101],[111,112,103,116,142,155,157,182,189,232,106,82,85,87,104,109],[120,23,121,123,127,129,130,131,80,81,100,92,102,118,25,125],[126,152,153,156,158,165,168,180,181,183,190,210,212,214,216,223],[225,231,243,244,245,91,250,108,110,98,113,115,122,124,132,145],[147,169,170,171,175,178,186,357,358,195,202,217,224,228,229,235],[236,237,238,240,242,246,107,77,251,266,105,119,133,134,136,138],[139,141,144,146,172,173,347,179,35,197,201,203,206,213,218,219],[239,137,222,262,66,353,362,74,261,264,269,140,143,148,320,151],[154,160,161,163,164,166,174,176,177,34,184,185,193,200,205,215],[221,392,226,227,230,234,241,247,249,600,150,263,272,335,336,363],[421,265,270,289,135,149,162,341,188,194,196,199,372,374,369,209],[379,375,211,373,220,45,47,252,254,278,305]]
def s7_d_3_0 : List (List Nat) := [[w111,w15,w112,w13],[w113,w114,w115,w5],[w113,w116,w117,w5],[w17,w117,w92,w104],[w15,w117,w92,w118],[w119,w17,w120,w104],[w119,w17,w121,w92],[w0,w122,w15,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_d_3_1 : List (List Nat) := [[w0,w17,w123,w104],[w15,w124,w125,w104],[w126,w15,w125,w104],[w0,w15,w125,w127],[w128,w0,w15,w125],[w129,w15,w112,w13],[w15,w125,w130,w104],[w131,w15,w125,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_d_3_2 : List (List Nat) := [[w0,w15,w121,w125],[w132,w0,w15,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_d_3 : List (List Nat) := (s7_d_3_0 ++ (s7_d_3_1 ++ s7_d_3_2))
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append s7_l_3_0 (LevelN_append s7_l_3_1 s7_l_3_2))
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 18 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w15,w112,w13,w133,w5],[w134,w15,w112,w13,w5],[w111,w52,w15,w115,w13],[w135,w15,w115,w13,w5],[w52,w0,w15,w125,w104],[w0,w17,w15,w136,w104],[w52,w0,w17,w1,w104],[w137,w15,w115,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 3 [181599535]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w111,w119,w15,w115,w13],[w119,w17,w115,w13,w5],[w113,w15,w115,w5,w138],[w15,w139,w115,w13,w5],[w15,w13,w140,w5,w138],[w17,w93,w92,w104,w138],[w113,w114,w93,w5,w104],[w33,w114,w115,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 4 [3237883698]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w110,w114,w115,w13,w5],[w15,w117,w13,w141,w104],[w113,w15,w117,w5,w104],[w33,w116,w117,w13,w5],[w15,w117,w56,w5,w104],[w100,w15,w117,w13,w104],[w15,w117,w13,w142,w5],[w15,w143,w117,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 2 [15921199]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_3 : List (List Nat) := [[w110,w116,w117,w13,w5],[w15,w117,w13,w144,w104],[w145,w15,w117,w5,w104],[w15,w117,w146,w5,w104],[w147,w15,w117,w13,w104],[w15,w117,w92,w45,w104],[w17,w117,w13,w5,w104],[w61,w117,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 3 [56088395023]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_4 : List (List Nat) := [[w15,w117,w13,w5,w118],[w148,w113,w116,w93,w5],[w148,w113,w15,w115,w5],[w149,w15,w115,w13,w5],[w148,w17,w93,w92,w104],[w148,w15,w93,w92,w118],[w113,w15,w115,w124,w5],[w150,w0,w15,w115,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 5 [148567102855508495]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_5 : List (List Nat) := [[w15,w124,w13,w140,w5],[w0,w17,w93,w125,w104],[w151,w0,w15,w92,w104],[w113,w119,w152,w116,w5],[w119,w15,w120,w45,w104],[w119,w152,w17,w92,w104],[w119,w152,w15,w92,w118],[w119,w153,w17,w92,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 6 [2373731053047055091]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_6 : List (List Nat) := [[w119,w0,w15,w125,w104],[w119,w0,w17,w154,w104],[w0,w17,w15,w154,w104],[w0,w17,w154,w104],[w0,w15,w154,w118,w104],[w119,w17,w155,w92,w104],[w156,w119,w17,w92,w104],[w119,w0,w17,w125,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 5 [921344]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_7 : List (List Nat) := [[w119,w17,w121,w13,w5],[w0,w15,w157,w158,w104],[w0,w159,w15,w5,w104],[w0,w15,w160,w45,w104],[w161,w0,w17,w92,w104],[w162,w0,w15,w141,w104],[w152,w0,w15,w125,w104],[w0,w17,w15,w120,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 2 [1244687]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_8 : List (List Nat) := [[w163,w0,w15,w45,w104],[w152,w0,w15,w1,w118],[w164,w152,w0,w15,w92],[w0,w15,w125,w104,w138],[w165,w0,w15,w56,w138],[w166,w0,w15,w56,w104],[w0,w15,w167,w168,w104],[w169,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 1 [108]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_9 : List (List Nat) := [[w0,w15,w170,w45,w104],[w0,w171,w1,w45,w104],[w0,w15,w1,w172,w104],[w173,w0,w15,w92,w138],[w174,w0,w15,w92,w104],[w175,w0,w15,w92,w104],[w0,w122,w15,w13,w5],[w0,w15,w176,w177,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 4 [464442765164]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_10 : List (List Nat) := [[w178,w0,w15,w13,w104],[w179,w0,w114,w13,w104],[w0,w33,w114,w180,w104],[w181,w114,w13,w5,w104],[w0,w15,w123,w45,w104],[w0,w17,w114,w92,w104],[w0,w182,w15,w183,w104],[w182,w15,w124,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 3 [2163656719]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_11 : List (List Nat) := [[w148,w0,w15,w125,w104],[w148,w15,w124,w13,w141],[w148,w113,w15,w124,w5],[w148,w15,w124,w56,w5],[w148,w100,w15,w124,w13],[w129,w0,w184,w15,w13],[w185,w15,w124,w13,w5],[w148,w15,w124,w13,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_12 : List (List Nat) := [[w148,w187,w15,w124,w5],[w148,w15,w124,w188,w5],[w148,w129,w15,w124,w13],[w15,w124,w189,w13,w5],[w148,w15,w124,w92,w45],[w148,w0,w190,w15,w92],[w0,w15,w1,w191,w104],[w148,w0,w15,w1,w118]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 1 [559]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_13 : List (List Nat) := [[w0,w192,w15,w92,w104],[w148,w164,w0,w15,w92],[w153,w0,w15,w125,w104],[w15,w124,w8,w63,w104],[w126,w15,w8,w63,w104],[w0,w116,w15,w125,w104],[w193,w0,w15,w125,w104],[w0,w15,w125,w194,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 8 [17415684672891973647,16292]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_14 : List (List Nat) := [[w195,w0,w15,w125,w104],[w0,w15,w125,w104,w196],[w197,w0,w15,w125,w104],[w193,w165,w0,w15,w56],[w82,w15,w124,w13,w104],[w126,w82,w15,w13,w104],[w33,w15,w124,w183,w104],[w126,w33,w15,w183,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 5 [64685608706]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_15 : List (List Nat) := [[w198,w15,w124,w13,w104],[w33,w15,w124,w199,w104],[w126,w198,w15,w13,w104],[w126,w33,w15,w199,w104],[w15,w200,w124,w183,w104],[w15,w112,w13,w201,w5],[w129,w15,w124,w13,w202],[w15,w200,w124,w199,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 5 [26027815731]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_16 : List (List Nat) := [[w15,w124,w13,w203,w5],[w204,w15,w112,w13,w5],[w15,w124,w1,w45,w104],[w15,w205,w124,w13,w5],[w17,w15,w124,w92,w104],[w15,w206,w124,w92,w104],[w126,w15,w1,w45,w104],[w126,w17,w15,w92,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 5 [4239652194152463]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_17 : List (List Nat) := [[w0,w15,w207,w104],[w129,w208,w116,w15,w13],[w129,w209,w0,w15,w13],[w210,w116,w15,w13,w5],[w209,w211,w15,w13,w5],[w209,w212,w15,w13,w5],[w209,w0,w15,w13,w213],[w0,w17,w15,w214,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 2 [1551]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_18 : List (List Nat) := [[w0,w15,w207,w214,w104],[w0,w190,w15,w1,w104],[w0,w17,w15,w215,w104],[w0,w15,w1,w216,w104],[w193,w0,w17,w1,w104],[w193,w173,w0,w15,w92],[w217,w0,w15,w125,w104],[w218,w0,w15,w125,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 4 [110731]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_19 : List (List Nat) := [[w173,w0,w15,w1,w104],[w0,w15,w219,w1,w104],[w197,w0,w15,w1,w104],[w0,w15,w125,w220,w104],[w221,w0,w15,w125,w104],[w15,w1,w130,w45,w104],[w131,w15,w1,w45,w104],[w0,w15,w1,w222,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 8 [3526352606228246528]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_20 : List (List Nat) := [[w164,w0,w15,w1,w104],[w223,w0,w15,w1,w104],[w0,w15,w155,w125,w104],[w0,w17,w15,w121,w92],[w132,w0,w17,w15,w92],[w156,w0,w15,w125,w104],[w0,w15,w125,w104,w224],[w173,w0,w15,w125,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 7 [1121675650293894939,10]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_21 : List (List Nat) := [[w0,w15,w225,w118,w104],[w164,w0,w15,w225,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 18) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := ((((s7_d_4_0 ++ s7_d_4_1) ++ (s7_d_4_2 ++ (s7_d_4_3 ++ s7_d_4_4))) ++ ((s7_d_4_5 ++ (s7_d_4_6 ++ s7_d_4_7)) ++ (s7_d_4_8 ++ (s7_d_4_9 ++ s7_d_4_10)))) ++ (((s7_d_4_11 ++ s7_d_4_12) ++ (s7_d_4_13 ++ (s7_d_4_14 ++ s7_d_4_15))) ++ ((s7_d_4_16 ++ (s7_d_4_17 ++ s7_d_4_18)) ++ (s7_d_4_19 ++ (s7_d_4_20 ++ s7_d_4_21)))))
set_option maxRecDepth 16384 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 s7_l_4_1) (LevelN_append s7_l_4_2 (LevelN_append s7_l_4_3 s7_l_4_4))) (LevelN_append (LevelN_append s7_l_4_5 (LevelN_append s7_l_4_6 s7_l_4_7)) (LevelN_append s7_l_4_8 (LevelN_append s7_l_4_9 s7_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s7_l_4_11 s7_l_4_12) (LevelN_append s7_l_4_13 (LevelN_append s7_l_4_14 s7_l_4_15))) (LevelN_append (LevelN_append s7_l_4_16 (LevelN_append s7_l_4_17 s7_l_4_18)) (LevelN_append s7_l_4_19 (LevelN_append s7_l_4_20 s7_l_4_21)))))
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 170 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w226,w15,w115,w13,w5],[w226,w15,w13,w227,w5,w104],[w228,w226,w15,w13,w5,w104],[w226,w15,w13,w5,w45,w104],[w15,w115,w112,w93,w13,w5],[w15,w115,w112,w13,w5],[w52,w15,w115,w13,w133,w5],[w134,w52,w15,w115,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 23 [15199949258302297362,214152971464015215,237968655]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w52,w15,w115,w13,w5,w45],[w52,w0,w15,w8,w63,w104],[w82,w52,w0,w15,w13,w104],[w52,w0,w33,w15,w183,w104],[w0,w15,w136,w45,w104],[w52,w0,w15,w1,w45,w104],[w52,w0,w17,w15,w92,w104],[w119,w116,w15,w115,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 22 [16267335298695958434,3432323324828565712,5591526412033]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w229,w119,w15,w115,w13,w5],[w15,w115,w117,w13,w5],[w119,w15,w115,w13,w133,w5],[w134,w119,w15,w115,w13,w5],[w119,w15,w115,w13,w5,w45],[w119,w17,w93,w13,w5,w104],[w137,w15,w93,w13,w5,w104],[w15,w93,w13,w141,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 22 [9293218586377417263,3684773531018596213]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_3 : List (List Nat) := [[w113,w15,w93,w5,w104,w138],[w165,w15,w93,w13,w5,w138],[w33,w15,w115,w13,w5,w138],[w15,w93,w56,w5,w104,w138],[w100,w15,w93,w13,w104,w138],[w15,w93,w13,w230,w5,w104],[w15,w139,w93,w13,w5,w104],[w110,w15,w115,w13,w5,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 14 [3747521775407841039,931767056670]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_4 : List (List Nat) := [[w171,w15,w115,w13,w5],[w231,w15,w115,w13,w5],[w15,w115,w92,w13,w5,w138],[w232,w15,w13,w5,w104,w138],[w233,w15,w93,w13,w5,w138],[w15,w93,w92,w45,w104,w138],[w17,w93,w13,w5,w104,w138],[w61,w93,w13,w5,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 17 [3328229468234126609,1626551823]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_5 : List (List Nat) := [[w33,w114,w93,w13,w5,w104],[w110,w114,w93,w13,w5,w104],[w114,w15,w115,w93,w13,w5],[w114,w15,w115,w13,w5],[w116,w15,w117,w93,w13,w5],[w15,w53,w117,w13,w5,w104],[w6,w15,w117,w13,w5,w104],[w33,w15,w117,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 18 [1519139248634134159,11597304462906028815,3237741023]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_6 : List (List Nat) := [[w15,w117,w13,w31,w5,w104],[w22,w15,w117,w13,w5,w104],[w110,w15,w117,w13,w5,w104],[w116,w15,w117,w13,w5],[w15,w234,w117,w13,w5,w104],[w15,w117,w13,w235,w5,w104],[w236,w15,w117,w13,w5,w104],[w237,w15,w117,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 25 [1233406929347409855,10318586837968229167,12772523001117744639,1989550441307638]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_7 : List (List Nat) := [[w15,w117,w92,w13,w5,w104],[w15,w117,w13,w5,w45,w104],[w238,w15,w117,w13,w5,w104],[w148,w15,w93,w13,w141,w104],[w148,w113,w15,w93,w5,w104],[w148,w33,w116,w93,w13,w5],[w148,w33,w15,w115,w13,w5],[w15,w93,w13,w239,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 18 [1594066413680915503,8142314496008862223,1287804160940309519,156]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_8 : List (List Nat) := [[w148,w15,w93,w56,w5,w104],[w148,w100,w15,w93,w13,w104],[w148,w15,w93,w13,w142,w5],[w149,w15,w93,w13,w5,w104],[w148,w15,w143,w93,w13,w5],[w148,w110,w116,w93,w13,w5],[w148,w110,w15,w115,w13,w5],[w116,w184,w15,w93,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [2235458043819015983,309027466588919]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_9 : List (List Nat) := [[w148,w15,w53,w115,w13,w5],[w148,w15,w115,w92,w13,w5],[w148,w232,w15,w13,w5,w104],[w148,w15,w93,w92,w45,w104],[w148,w17,w93,w13,w5,w104],[w148,w61,w93,w13,w5,w104],[w148,w15,w93,w13,w5,w118],[w0,w15,w115,w13,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 20 [2293723226626278131,2464350881640829432,12835]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_10 : List (List Nat) := [[w240,w0,w15,w13,w141],[w113,w0,w116,w93,w5,w104],[w113,w0,w15,w115,w5,w104],[w113,w0,w15,w115,w5],[w240,w113,w0,w15,w5],[w33,w15,w115,w124,w13,w5],[w0,w33,w15,w115,w133,w5],[w0,w15,w115,w56,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 33 [17364109671574372898,3844709652871915279,2536133764350877171,140082]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_11 : List (List Nat) := [[w100,w0,w15,w115,w13],[w240,w0,w15,w56,w5],[w240,w100,w0,w15,w13],[w229,w37,w0,w15,w115,w13],[w0,w15,w115,w13,w241,w5],[w110,w15,w115,w124,w13,w5],[w134,w37,w0,w15,w115,w13],[w0,w15,w53,w115,w133,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_11 : LevelN true s7_T 5 s7_d_5_11 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 17 [3247502024145384226,134739315]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_12 : List (List Nat) := [[w0,w15,w242,w115,w13,w5],[w111,w0,w15,w115,w93,w13],[w0,w17,w115,w93,w13,w5],[w0,w15,w243,w115,w13,w5],[w0,w15,w13,w140,w5,w104],[w0,w244,w15,w115,w13,w5],[w15,w115,w124,w245,w13,w5],[w15,w115,w124,w92,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_12 : LevelN true s7_T 5 s7_d_5_12 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 24 [284324979242234225,5976651833088745524,51]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_13 : List (List Nat) := [[w0,w15,w115,w13,w246],[w247,w0,w15,w115,w5],[w0,w15,w115,w248,w5],[w111,w0,w15,w115,w13],[w0,w15,w115,w13,w140,w5],[w0,w15,w115,w92,w45],[w0,w17,w15,w115,w13,w5],[w240,w0,w17,w93,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_13 : LevelN true s7_T 5 s7_d_5_13 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 49 [2464351019834946338,3711230178181194291,2530498738868397359,37532914889267]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_14 : List (List Nat) := [[w240,w0,w15,w243,w13,w5],[w240,w0,w15,w92,w45],[w240,w0,w17,w15,w13,w5],[w0,w17,w93,w92,w104],[w0,w15,w243,w92,w104],[w0,w15,w93,w92,w118,w104],[w151,w0,w15,w13,w5,w104],[w226,w15,w13,w249,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_14 : LevelN true s7_T 5 s7_d_5_14 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 31 [2516776562089222898,2823514247054888746,1581627630348795950,23008691]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_15 : List (List Nat) := [[w0,w15,w250,w92,w104],[w15,w117,w13,w249,w5,w104],[w119,w152,w15,w13,w251,w5],[w119,w0,w15,w249,w141,w104],[w106,w15,w117,w13,w5,w104],[w119,w252,w152,w15,w13,w5],[w113,w253,w0,w15,w5,w104],[w0,w15,w13,w254,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_15 : LevelN true s7_T 5 s7_d_5_15 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [4157175618844229842]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_16 : List (List Nat) := [[w113,w0,w255,w15,w5,w104],[w0,w15,w13,w256,w5,w104],[w119,w116,w15,w117,w13,w5],[w119,w15,w257,w13,w5,w104],[w119,w152,w15,w13,w141,w104],[w113,w119,w152,w15,w5,w104],[w119,w152,w33,w116,w13,w5],[w119,w152,w15,w56,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_16 : LevelN true s7_T 5 s7_d_5_16 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 8 [16123159550575120145,15922465]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_17 : List (List Nat) := [[w100,w119,w152,w15,w13,w104],[w119,w152,w15,w13,w142,w5],[w119,w152,w15,w143,w13,w5],[w110,w119,w152,w116,w13,w5],[w119,w15,w13,w120,w5,w104],[w119,w152,w15,w92,w45,w104],[w119,w152,w17,w13,w5,w104],[w61,w119,w152,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_17 : LevelN true s7_T 5 s7_d_5_17 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 12 [17464733916925785119,4599570771523821378,20980]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_18 : List (List Nat) := [[w119,w152,w15,w13,w5,w118],[w119,w153,w15,w13,w141,w104],[w113,w119,w153,w15,w5,w104],[w165,w119,w153,w15,w13,w5],[w119,w153,w15,w56,w5,w104],[w100,w119,w153,w15,w13,w104],[w233,w119,w153,w15,w13,w5],[w119,w153,w15,w92,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_18 : LevelN true s7_T 5 s7_d_5_18 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 6 [2585150030312991]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_19 : List (List Nat) := [[w119,w153,w17,w13,w5,w104],[w61,w119,w153,w13,w5,w104],[w119,w0,w15,w8,w63,w104],[w113,w119,w0,w116,w5,w104],[w113,w258,w119,w0,w5,w104],[w82,w119,w0,w15,w13,w104],[w119,w0,w33,w15,w183,w104],[w119,w0,w15,w56,w259,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_19 : LevelN true s7_T 5 s7_d_5_19 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 6 [2270653204560726319,2]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_20 : List (List Nat) := [[w119,w0,w15,w154,w45,w104],[w0,w15,w154,w45,w104],[w119,w0,w15,w1,w45,w104],[w119,w0,w17,w15,w92,w104],[w119,w0,w17,w92,w104],[w119,w0,w15,w92,w118,w104],[w119,w17,w155,w13,w5,w104],[w156,w119,w17,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_20 : LevelN true s7_T 5 s7_d_5_20 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 43 [2210193929411011316,2242989367410533215,18062864613455700642,11239066314094051095,9167065218368419322,10225]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_21 : List (List Nat) := [[w0,w15,w13,w5,w260,w104],[w15,w261,w124,w13,w5,w104],[w116,w15,w124,w245,w13,w5],[w0,w17,w245,w13,w5,w104],[w161,w0,w15,w13,w262,w104],[w161,w0,w263,w15,w5,w104],[w264,w0,w15,w265,w5,w104],[w266,w0,w267,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_21 : LevelN true s7_T 5 s7_d_5_21 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 11 [17617874148772892945,18016580381]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_22 : List (List Nat) := [[w161,w0,w15,w13,w141,w104],[w113,w161,w0,w15,w5,w104],[w161,w0,w15,w56,w5,w104],[w100,w161,w0,w15,w13,w104],[w0,w15,w13,w160,w5,w104],[w268,w0,w15,w13,w5,w104],[w161,w0,w15,w92,w45,w104],[w161,w0,w17,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_22 : LevelN true s7_T 5 s7_d_5_22 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 8 [716083285804285760]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_23 : List (List Nat) := [[w61,w161,w0,w13,w5,w104],[w0,w116,w15,w257,w13,w5],[w152,w0,w15,w8,w63,w104],[w113,w152,w0,w116,w15,w5],[w162,w0,w33,w15,w5,w104],[w82,w152,w0,w15,w13,w104],[w152,w0,w33,w15,w183,w104],[w22,w0,w269,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_23 : LevelN true s7_T 5 s7_d_5_23 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 7 [7491789833798622710,2335]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_24 : List (List Nat) := [[w152,w58,w116,w15,w13,w5],[w270,w116,w15,w124,w13,w5],[w0,w116,w15,w13,w120,w5],[w0,w271,w15,w13,w5,w104],[w0,w15,w120,w45,w104],[w163,w0,w15,w13,w5,w104],[w152,w0,w15,w1,w45,w104],[w152,w0,w17,w15,w92,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_24 : LevelN true s7_T 5 s7_d_5_24 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 29 [17447845512927564562,8643102524247454489,4540084764434364703,233972]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_25 : List (List Nat) := [[w152,w0,w15,w92,w118],[w0,w15,w272,w13,w5,w104],[w0,w273,w15,w13,w5,w104],[w164,w152,w0,w15,w13,w5],[w0,w15,w8,w63,w104,w138],[w0,w171,w15,w13,w141,w104],[w113,w0,w171,w15,w5,w104],[w165,w0,w15,w13,w63,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_25 : LevelN true s7_T 5 s7_d_5_25 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 25 [3836799702052650931,17906157671185925619,180282983253]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_26 : List (List Nat) := [[w165,w0,w171,w15,w13,w5],[w166,w0,w15,w13,w63,w104],[w82,w0,w15,w13,w104,w138],[w0,w33,w15,w183,w104,w138],[w0,w171,w15,w56,w5,w104],[w100,w0,w171,w15,w13,w104],[w0,w171,w15,w13,w274,w104],[w275,w0,w171,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_26 : LevelN true s7_T 5 s7_d_5_26 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 14 [2159162789180976115,2731435776934899]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_27 : List (List Nat) := [[w0,w276,w15,w277,w5,w104],[w0,w171,w15,w278,w5,w104],[w279,w0,w171,w15,w13,w104],[w280,w281,w0,w15,w13,w104],[w0,w15,w13,w170,w5,w104],[w282,w0,w15,w13,w5,w104],[w0,w171,w13,w1,w5,w104],[w48,w0,w171,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_27 : LevelN true s7_T 5 s7_d_5_27 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 14 [17538920668436971999,78336720368713]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_28 : List (List Nat) := [[w233,w0,w171,w15,w13,w5],[w0,w171,w15,w92,w45,w104],[w0,w15,w1,w45,w104,w138],[w0,w15,w13,w283,w5,w104],[w0,w17,w15,w92,w104,w138],[w0,w15,w92,w172,w104],[w173,w0,w15,w13,w5,w138],[w174,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_28 : LevelN true s7_T 5 s7_d_5_28 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 33 [2828106567457849139,2257981333292315999,11482786020311955146,4539661464263639237,138387961]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_29 : List (List Nat) := [[w0,w15,w284,w13,w5,w104],[w175,w0,w15,w13,w5,w104],[w113,w0,w285,w5,w104],[w116,w15,w285,w124,w13,w5],[w0,w17,w285,w13,w5,w104],[w114,w15,w83,w13,w5,w104],[w0,w114,w15,w13,w286,w104],[w287,w0,w114,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_29 : LevelN true s7_T 5 s7_d_5_29 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [10672953950877720324,249044]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_30 : List (List Nat) := [[w0,w288,w15,w289,w5,w104],[w0,w33,w114,w289,w5,w104],[w0,w114,w15,w290,w5,w104],[w291,w0,w114,w15,w13,w104],[w96,w114,w15,w13,w5,w104],[w292,w293,w0,w15,w13,w104],[w292,w37,w0,w114,w13,w104],[w0,w114,w15,w13,w141,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_30 : LevelN true s7_T 5 s7_d_5_30 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 17 [4746631915685691871,17382841089500888059,881545682793]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_31 : List (List Nat) := [[w113,w0,w114,w15,w5,w104],[w113,w0,w114,w5,w104],[w0,w114,w15,w56,w5,w104],[w100,w0,w114,w15,w13,w104],[w22,w37,w0,w114,w13,w104],[w114,w15,w13,w294,w5,w104],[w0,w15,w13,w123,w5,w104],[w295,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_31 : LevelN true s7_T 5 s7_d_5_31 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 18 [6582887174521233212,1196255562631493123]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_32 : List (List Nat) := [[w0,w114,w15,w92,w45,w104],[w0,w17,w114,w13,w5,w104],[w61,w0,w114,w13,w5,w104],[w0,w182,w15,w31,w5,w104],[w0,w182,w116,w15,w13,w5],[w148,w116,w15,w83,w13,w5],[w148,w0,w15,w8,w63,w104],[w148,w0,w116,w15,w13,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_32 : LevelN true s7_T 5 s7_d_5_32 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [17339979032263170547,7348537010438184867]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_33 : List (List Nat) := [[w148,w113,w0,w116,w15,w5],[w148,w82,w0,w15,w13,w104],[w148,w0,w33,w15,w183,w104],[w148,w33,w15,w124,w13,w5],[w148,w15,w124,w13,w31,w5],[w148,w0,w116,w15,w56,w5],[w148,w100,w0,w116,w15,w13],[w148,w96,w116,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_33 : LevelN true s7_T 5 s7_d_5_33 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 14 [16119498701282440690,18212351413099370400,2549637015]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_34 : List (List Nat) := [[w148,w22,w15,w124,w13,w5],[w148,w110,w15,w124,w13,w5],[w116,w184,w15,w124,w13,w5],[w0,w184,w15,w13,w201,w5],[w204,w0,w184,w15,w13,w5],[w148,w296,w15,w124,w13,w5],[w148,w15,w124,w13,w201,w5],[w148,w204,w15,w124,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_34 : LevelN true s7_T 5 s7_d_5_34 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 9 [5899598944817282833,174045178]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_35 : List (List Nat) := [[w148,w297,w15,w124,w13,w5],[w148,w15,w124,w92,w13,w5],[w148,w15,w124,w13,w5,w45],[w148,w238,w15,w124,w13,w5],[w0,w185,w116,w15,w13,w5],[w148,w116,w15,w298,w13,w5],[w148,w0,w116,w15,w13,w186],[w148,w187,w0,w116,w15,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_35 : LevelN true s7_T 5 s7_d_5_35 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 8 [6853246922073775231,51705]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_36 : List (List Nat) := [[w148,w0,w116,w15,w188,w5],[w148,w129,w0,w116,w15,w13],[w299,w0,w116,w15,w13,w5],[w148,w211,w116,w15,w13,w5],[w0,w116,w15,w189,w13,w5],[w148,w116,w15,w13,w294,w5],[w148,w0,w116,w15,w92,w45],[w148,w0,w190,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_36 : LevelN true s7_T 5 s7_d_5_36 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 10 [14122302282777755039,910391770431]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_37 : List (List Nat) := [[w148,w300,w0,w15,w13,w5],[w148,w181,w15,w13,w5,w104],[w0,w15,w13,w301,w5,w104],[w148,w0,w15,w1,w45,w104],[w148,w0,w15,w13,w220,w5],[w0,w15,w92,w191,w104],[w148,w0,w17,w15,w92,w104],[w148,w0,w15,w92,w118]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_37 : LevelN true s7_T 5 s7_d_5_37 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 39 [16427794167953399612,13735817217050656695,2279932386243252159,14249318522571174904,18428237076727927280,45011]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_38 : List (List Nat) := [[w0,w192,w15,w13,w5,w104],[w302,w0,w15,w13,w5,w104],[w148,w0,w15,w303,w13,w5],[w148,w164,w0,w15,w13,w5],[w153,w0,w15,w8,w63,w104],[w82,w153,w0,w15,w13,w104],[w153,w0,w33,w15,w183,w104],[w153,w0,w15,w1,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_38 : LevelN true s7_T 5 s7_d_5_38 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 7 [6889205290025089521,11]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_39 : List (List Nat) := [[w153,w0,w17,w15,w92,w104],[w0,w116,w15,w8,w63,w104],[w193,w0,w15,w8,w63,w104],[w0,w15,w125,w104],[w0,w15,w124,w13,w141,w104],[w15,w124,w13,w141,w104],[w126,w15,w13,w141,w104],[w208,w15,w13,w141,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_39 : LevelN true s7_T 5 s7_d_5_39 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 49 [13672852662317873455,2377688517094461944,13898103012481703714,819571523656480448,13956492720423640862,6861177266360019958,9503295822739403574]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_40 : List (List Nat) := [[w304,w15,w13,w141,w104],[w0,w15,w13,w305,w104],[w0,w306,w15,w13,w141,w104],[w113,w0,w15,w124,w5,w104],[w113,w116,w15,w124,w5,w104],[w113,w15,w124,w5,w104],[w126,w113,w116,w15,w5,w104],[w126,w113,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_40 : LevelN true s7_T 5 s7_d_5_40 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 18 [1994157970161500706,2133428531793504095,29]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_41 : List (List Nat) := [[w113,w208,w15,w5,w104],[w113,w304,w15,w5,w104],[w113,w0,w306,w15,w5,w104],[w193,w165,w0,w15,w13,w63],[w165,w0,w15,w56,w104],[w165,w0,w15,w124,w13,w5],[w165,w15,w124,w13,w5],[w27,w82,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_41 : LevelN true s7_T 5 s7_d_5_41 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 23 [2368725066808711970,16082888577005846585,15495542865]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_42 : List (List Nat) := [[w307,w82,w0,w15,w13,w104],[w308,w82,w0,w15,w13,w104],[w309,w82,w0,w15,w13,w104],[w82,w0,w116,w15,w13,w104],[w193,w82,w0,w15,w13,w104],[w33,w15,w124,w31,w5,w104],[w126,w33,w15,w31,w5,w104],[w0,w33,w116,w15,w183,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_42 : LevelN true s7_T 5 s7_d_5_42 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 20 [17727872926041645279,2159125138004502045,934146036954128374,10297094]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_43 : List (List Nat) := [[w193,w0,w33,w15,w183,w104],[w33,w15,w124,w201,w5,w104],[w310,w15,w124,w13,w5,w104],[w126,w33,w15,w201,w5,w104],[w198,w0,w116,w15,w13,w104],[w0,w33,w116,w15,w199,w104],[w0,w15,w124,w56,w5,w104],[w100,w0,w15,w124,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_43 : LevelN true s7_T 5 s7_d_5_43 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 29 [8205512470417049184,17334128256235336498,17523559544997764906,11139178629]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_44 : List (List Nat) := [[w15,w200,w124,w31,w5,w104],[w15,w124,w56,w5,w104],[w100,w15,w124,w13,w104],[w126,w15,w56,w5,w104],[w100,w126,w15,w13,w104],[w208,w15,w56,w5,w104],[w100,w208,w15,w13,w104],[w208,w15,w13,w142,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_44 : LevelN true s7_T 5 s7_d_5_44 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 29 [3687589406803017951,14093999518227642463,14466655137742142712,70184]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_45 : List (List Nat) := [[w304,w15,w56,w5,w104],[w100,w304,w15,w13,w104],[w0,w306,w15,w56,w5,w104],[w100,w0,w306,w15,w13,w104],[w311,w0,w15,w56,w104],[w22,w37,w15,w124,w13,w104],[w22,w126,w37,w15,w13,w104],[w15,w312,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_45 : LevelN true s7_T 5 s7_d_5_45 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 12 [13777467964238905826,59391]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_46 : List (List Nat) := [[w208,w15,w143,w13,w5],[w15,w124,w13,w313,w5,w104],[w204,w37,w15,w124,w13,w104],[w314,w37,w15,w124,w13,w104],[w229,w37,w15,w124,w13,w104],[w204,w126,w37,w15,w13,w104],[w0,w15,w124,w13,w186,w104],[w187,w0,w15,w124,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_46 : LevelN true s7_T 5 s7_d_5_46 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [17724395457238118673,748628319]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_47 : List (List Nat) := [[w0,w15,w124,w188,w5,w104],[w129,w0,w15,w124,w13,w104],[w315,w0,w15,w13,w5,w104],[w233,w0,w15,w124,w13,w5],[w0,w15,w124,w92,w45,w104],[w311,w15,w124,w13,w5,w104],[w316,w15,w124,w13,w5,w104],[w316,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_47 : LevelN true s7_T 5 s7_d_5_47 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 21 [4545040629488532895,259972047169521356]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_48 : List (List Nat) := [[w15,w124,w13,w186,w104],[w187,w15,w124,w5,w104],[w15,w124,w13,w201,w5,w202],[w15,w200,w124,w201,w5,w104],[w15,w124,w188,w5,w104],[w129,w15,w124,w13,w104],[w244,w15,w124,w13,w5,w104],[w15,w317,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_48 : LevelN true s7_T 5 s7_d_5_48 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 33 [4250447190685595593,16083323901090591119,3690638063642556785,221691444211167631]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_49 : List (List Nat) := [[w15,w317,w13,w5,w104],[w204,w15,w124,w13,w5,w202],[w116,w171,w15,w115,w13,w5],[w209,w116,w15,w124,w13,w5],[w209,w15,w124,w13,w5],[w116,w15,w112,w124,w13,w5],[w116,w15,w112,w13,w5],[w15,w124,w13,w214,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_49 : LevelN true s7_T 5 s7_d_5_49 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 24 [1246646563857710491,6697889752010580309,1766092240591]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_50 : List (List Nat) := [[w318,w15,w124,w13,w5,w104],[w319,w15,w124,w13,w5,w104],[w15,w124,w13,w1,w5,w104],[w48,w15,w124,w13,w5,w104],[w315,w15,w124,w13,w5,w104],[w233,w15,w124,w13,w5],[w15,w124,w92,w45,w104],[w17,w15,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_50 : LevelN true s7_T 5 s7_d_5_50 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 32 [3547060035737203473,3643184841538992079,1412779231030264819,5363]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_51 : List (List Nat) := [[w61,w15,w124,w13,w5,w104],[w15,w206,w124,w13,w5,w104],[w15,w124,w13,w320,w5,w104],[w321,w15,w124,w13,w5,w104],[w15,w322,w124,w13,w5,w104],[w15,w323,w124,w13,w5,w104],[w126,w15,w13,w186,w104],[w126,w187,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_51 : LevelN true s7_T 5 s7_d_5_51 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 9 [56339553522319]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_52 : List (List Nat) := [[w126,w15,w188,w5,w104],[w129,w126,w15,w13,w104],[w126,w15,w13,w214,w5,w104],[w126,w15,w13,w1,w5,w104],[w48,w126,w15,w13,w5,w104],[w126,w15,w92,w45,w104],[w126,w17,w15,w13,w5,w104],[w126,w61,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_52 : LevelN true s7_T 5 s7_d_5_52 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 25 [3729511818436868291,5400874022927057487,82408547496899]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_53 : List (List Nat) := [[w0,w15,w324,w325,w104],[w326,w0,w15,w13,w104],[w0,w296,w15,w199,w104],[w208,w116,w15,w13,w201,w5],[w209,w0,w15,w13,w201,w5],[w129,w0,w116,w15,w13,w202],[w211,w116,w15,w13,w5,w202],[w0,w116,w15,w13,w203,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_53 : LevelN true s7_T 5 s7_d_5_53 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 26 [1961516525658774272,10340387355812049743,11309822038948911347,17879263]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_54 : List (List Nat) := [[w204,w208,w116,w15,w13,w5],[w204,w209,w0,w15,w13,w5],[w208,w116,w15,w13,w5,w45],[w327,w209,w116,w15,w13,w5],[w327,w209,w15,w13,w5],[w209,w0,w15,w13,w328,w5],[w329,w209,w0,w15,w13,w5],[w209,w0,w15,w13,w5,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_54 : LevelN true s7_T 5 s7_d_5_54 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 13 [16222419908034368655,9238960882]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_55 : List (List Nat) := [[w330,w0,w15,w13,w5,w104],[w0,w15,w214,w45,w104],[w0,w116,w15,w1,w45,w104],[w0,w190,w15,w92,w104],[w0,w17,w116,w15,w92,w104],[w208,w15,w92,w45,w104],[w208,w17,w15,w13,w5,w104],[w304,w15,w92,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_55 : LevelN true s7_T 5 s7_d_5_55 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 51 [16371977825294808129,15127684584047576305,3697203749443597107,5400184503047376670,17717738196189388547,13615756342161529772,773979]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_56 : List (List Nat) := [[w304,w17,w15,w13,w5,w104],[w0,w15,w92,w331,w104],[w327,w258,w209,w15,w13,w5],[w0,w15,w215,w45,w104],[w193,w0,w15,w1,w45,w104],[w0,w15,w92,w216,w104],[w193,w0,w17,w15,w92,w104],[w193,w173,w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_56 : LevelN true s7_T 5 s7_d_5_56 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 43 [12629219401084577039,124048794679568567,10013103819411880111,2454894890496907,8009356649484548851,3]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_57 : List (List Nat) := [[w0,w306,w15,w13,w332,w104],[w0,w306,w15,w333,w5,w104],[w334,w0,w15,w13,w5,w104],[w0,w306,w15,w92,w45,w104],[w0,w335,w15,w336,w5,w104],[w0,w337,w15,w5,w104],[w0,w338,w339,w15,w13,w104],[w0,w340,w15,w341,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_57 : LevelN true s7_T 5 s7_d_5_57 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 0 []) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_58 : List (List Nat) := [[w0,w342,w15,w13,w5,w104],[w0,w343,w15,w92,w104],[w344,w0,w15,w13,w5,w104],[w217,w0,w15,w1,w45,w104],[w218,w0,w15,w1,w45,w104],[w0,w17,w15,w1,w104],[w0,w15,w125,w1,w104],[w0,w15,w220,w1,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_58 : LevelN true s7_T 5 s7_d_5_58 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 37 [1109285938828354048,8007415665196720174,17518824456685001458,8572161147315449770,74384159]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_59 : List (List Nat) := [[w221,w0,w15,w1,w45,w104],[w0,w15,w1,w118,w104],[w15,w13,w1,w130,w5,w104],[w131,w15,w13,w1,w5,w104],[w48,w345,w15,w13,w5,w104],[w48,w346,w15,w13,w5,w104],[w0,w17,w15,w155,w92,w104],[w156,w0,w17,w15,w92,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_59 : LevelN true s7_T 5 s7_d_5_59 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 29 [17297832788479662320,8011916584177659732,2985631413760375222,670798781923423472]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_60 : List (List Nat) := [[w0,w17,w15,w125,w104],[w0,w17,w15,w92,w104,w224],[w173,w0,w17,w15,w92,w104],[w173,w0,w15,w92,w104],[w0,w15,w92,w118,w347,w104],[w0,w15,w92,w118,w348,w104],[w164,w0,w15,w92,w118,w104],[w164,w0,w15,w92,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_60 : LevelN true s7_T 5 s7_d_5_60 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 53 [11238503538528710508,2165298402050884064,3732358452315372143,231640492145877491,15777010033102916603,13289853087792500363,146322232]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_61 : List (List Nat) := [[w349,w0,w15,w13,w5,w104],[w0,w17,w15,w121,w13,w5],[w132,w0,w17,w15,w13,w5],[w0,w15,w350,w13,w351,w104],[w0,w244,w15,w352,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_61 : LevelN true s7_T 5 s7_d_5_61 := levelStep_fast (nl := 170) (nx := s7_x_4) (decHints s7_P 12 [7130807135794069344,194034989135]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := (((((s7_d_5_0 ++ (s7_d_5_1 ++ s7_d_5_2)) ++ ((s7_d_5_3 ++ s7_d_5_4) ++ (s7_d_5_5 ++ s7_d_5_6))) ++ (((s7_d_5_7 ++ s7_d_5_8) ++ (s7_d_5_9 ++ s7_d_5_10)) ++ ((s7_d_5_11 ++ s7_d_5_12) ++ (s7_d_5_13 ++ s7_d_5_14)))) ++ ((((s7_d_5_15 ++ s7_d_5_16) ++ (s7_d_5_17 ++ s7_d_5_18)) ++ ((s7_d_5_19 ++ s7_d_5_20) ++ (s7_d_5_21 ++ s7_d_5_22))) ++ (((s7_d_5_23 ++ s7_d_5_24) ++ (s7_d_5_25 ++ s7_d_5_26)) ++ ((s7_d_5_27 ++ s7_d_5_28) ++ (s7_d_5_29 ++ s7_d_5_30))))) ++ ((((s7_d_5_31 ++ (s7_d_5_32 ++ s7_d_5_33)) ++ ((s7_d_5_34 ++ s7_d_5_35) ++ (s7_d_5_36 ++ s7_d_5_37))) ++ (((s7_d_5_38 ++ s7_d_5_39) ++ (s7_d_5_40 ++ s7_d_5_41)) ++ ((s7_d_5_42 ++ s7_d_5_43) ++ (s7_d_5_44 ++ s7_d_5_45)))) ++ ((((s7_d_5_46 ++ s7_d_5_47) ++ (s7_d_5_48 ++ s7_d_5_49)) ++ ((s7_d_5_50 ++ s7_d_5_51) ++ (s7_d_5_52 ++ s7_d_5_53))) ++ (((s7_d_5_54 ++ s7_d_5_55) ++ (s7_d_5_56 ++ s7_d_5_57)) ++ ((s7_d_5_58 ++ s7_d_5_59) ++ (s7_d_5_60 ++ s7_d_5_61))))))
set_option maxRecDepth 16384 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 (LevelN_append s7_l_5_1 s7_l_5_2)) (LevelN_append (LevelN_append s7_l_5_3 s7_l_5_4) (LevelN_append s7_l_5_5 s7_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_7 s7_l_5_8) (LevelN_append s7_l_5_9 s7_l_5_10)) (LevelN_append (LevelN_append s7_l_5_11 s7_l_5_12) (LevelN_append s7_l_5_13 s7_l_5_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_15 s7_l_5_16) (LevelN_append s7_l_5_17 s7_l_5_18)) (LevelN_append (LevelN_append s7_l_5_19 s7_l_5_20) (LevelN_append s7_l_5_21 s7_l_5_22))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_23 s7_l_5_24) (LevelN_append s7_l_5_25 s7_l_5_26)) (LevelN_append (LevelN_append s7_l_5_27 s7_l_5_28) (LevelN_append s7_l_5_29 s7_l_5_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_31 (LevelN_append s7_l_5_32 s7_l_5_33)) (LevelN_append (LevelN_append s7_l_5_34 s7_l_5_35) (LevelN_append s7_l_5_36 s7_l_5_37))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_38 s7_l_5_39) (LevelN_append s7_l_5_40 s7_l_5_41)) (LevelN_append (LevelN_append s7_l_5_42 s7_l_5_43) (LevelN_append s7_l_5_44 s7_l_5_45)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_46 s7_l_5_47) (LevelN_append s7_l_5_48 s7_l_5_49)) (LevelN_append (LevelN_append s7_l_5_50 s7_l_5_51) (LevelN_append s7_l_5_52 s7_l_5_53))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_54 s7_l_5_55) (LevelN_append s7_l_5_56 s7_l_5_57)) (LevelN_append (LevelN_append s7_l_5_58 s7_l_5_59) (LevelN_append s7_l_5_60 s7_l_5_61))))))
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 493 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := [[w226,w15,w93,w13,w5,w104],[w226,w15,w13,w5,w104],[w52,w15,w115,w93,w13,w5],[w52,w15,w115,w13,w5],[w52,w15,w93,w13,w5,w45,w104],[w52,w15,w83,w13,w5,w104],[w52,w0,w15,w13,w141,w104],[w113,w52,w0,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 175 [3409832020642488613,16132722970646090269,1549290924590772018,1090453105851621969,2374053486507665453,2893595891456995925,1302971105148213077,17449240866115966229,3401394162355068896,8250872760398574210,2831375805815464491,15296388175535192018,15143305083933347846,319046918505099495,6565410841886007812,15518289173851]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w52,w0,w33,w15,w31,w5,w104],[w353,w0,w15,w13,w5,w104],[w52,w0,w15,w56,w5,w104],[w100,w52,w0,w15,w13,w104],[w52,w96,w15,w13,w5,w104],[w22,w37,w52,w0,w15,w13,w104],[w0,w354,w15,w13,w5,w104],[w0,w15,w13,w136,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 160 [5354608630551469867,459437549983896576,1016735149274050835,6935548011231714347,8902528549048075014,13238005936432123003,481535654487316679,1075272809096069984,15785639904271956187,7740318043919413496,1238602064897066107,4703933375326300083,318942221434559611,126355533725465348,7497990615142]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_2 : List (List Nat) := [[w52,w15,w13,w294,w5,w104],[w52,w0,w15,w13,w1,w5,w104],[w48,w52,w0,w15,w13,w5,w104],[w52,w0,w15,w92,w45,w104],[w355,w0,w15,w13,w5,w104],[w52,w0,w17,w15,w13,w5,w104],[w61,w52,w0,w15,w13,w5,w104],[w119,w116,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_2 : LevelN true s7_T 6 s7_d_6_2 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 106 [13989787585051116215,5166128017362267003,8866816568569439275,3584867245915353151,15544087055432899419,14389493525871915216,296112366990508241,75166124182093888,141777357658000032,210207053226]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_3 : List (List Nat) := [[w119,w15,w115,w13,w5,w104],[w119,w15,w115,w13,w5],[w119,w15,w93,w13,w5,w45,w104],[w229,w119,w15,w93,w13,w5,w104],[w33,w15,w93,w13,w5,w104,w138],[w15,w93,w13,w31,w5,w104,w138],[w22,w15,w93,w13,w5,w104,w138],[w110,w15,w93,w13,w5,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_3 : LevelN true s7_T 6 s7_d_6_3 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 96 [2833139191172650257,15289142743496012017,6170203572816377176,16308151044377048869,9368945170086789762,5201427946719363807,10443972052060677151,7290748719928385501,3442156045401050911,14204270958674681108,7]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_4 : List (List Nat) := [[w171,w15,w93,w13,w5,w104],[w15,w115,w13,w5,w138],[w15,w124,w13,w5,w104],[w15,w93,w92,w13,w5,w104,w138],[w15,w93,w13,w5,w45,w104,w138],[w238,w15,w93,w13,w5,w104,w138],[w114,w15,w93,w13,w5,w104],[w15,w117,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_4 : LevelN true s7_T 6 s7_d_6_4 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 143 [2238662115960649953,3311050980120983967,16398612661759243717,5842737956273475409,8978941239262261525,11212692247493161883,11183864437867256700,429866247934679859,17455690438082672399,17667460891905307399,6850368855783694194,1523889105683361617,17849504713149600113,5881971006204519981,1361]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_5 : List (List Nat) := [[w15,w117,w13,w5,w104],[w148,w33,w15,w93,w13,w5,w104],[w148,w15,w93,w13,w31,w5,w104],[w148,w22,w15,w93,w13,w5,w104],[w148,w110,w15,w93,w13,w5,w104],[w148,w116,w15,w93,w13,w5],[w148,w15,w53,w93,w13,w5,w104],[w148,w6,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_5 : LevelN true s7_T 6 s7_d_6_5 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 87 [18330458770358866261,18027863326383595442,17536829008777705005,17398214171382963991,11598254678030100269,3311411714762691857,10589422124128081271,10517734267058225117,5043313462271218207,3392722596371830911,18084977364230583031,5628425474378123765,2895245506754901631,228696781887]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_6 : List (List Nat) := [[w148,w15,w115,w93,w13,w5],[w148,w15,w115,w13,w5],[w148,w15,w93,w92,w13,w5,w104],[w148,w15,w93,w13,w5,w45,w104],[w148,w238,w15,w93,w13,w5,w104],[w356,w0,w15,w13,w5,w104],[w0,w15,w93,w13,w141,w104],[w113,w0,w15,w93,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_6 : LevelN true s7_T 6 s7_d_6_6 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 155 [17501368649380074997,6131425871509559651,5850546801233899345,8277610590053011795,17429937243365962555,17816057569231844211,18023189240304013217,4616471531173179795,13670820778732815360,17806989600124378669,459437548683518551,2479789950003896114,3396472928576210140,17439732330328623603,732230488465339]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_7 : List (List Nat) := [[w165,w0,w15,w93,w13,w5,w104],[w0,w33,w116,w93,w13,w5,w104],[w0,w33,w15,w115,w13,w5,w104],[w0,w33,w15,w115,w13,w5],[w240,w0,w33,w15,w13,w5],[w0,w15,w115,w13,w31,w5],[w240,w0,w15,w13,w31,w5],[w0,w15,w93,w56,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_7 : LevelN true s7_T 6 s7_d_6_7 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 168 [17634358873652531991,18383548869409370471,3536161533676754065,2491047217975095616,15145483360159281490,1739139262462897650,7130572698793681227,9431128255006647967,15339949111057160482,3310939723067363890,12763522069374902857,16135590998359872019,12835975988693313170,4768100491613400866,1005182764930049058,993081266042315386]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_8 : List (List Nat) := [[w100,w0,w15,w93,w13,w104],[w0,w15,w93,w13,w142,w5,w104],[w0,w15,w357,w13,w5,w104],[w22,w0,w15,w115,w13,w5],[w240,w22,w0,w15,w13,w5],[w0,w15,w143,w93,w13,w5,w104],[w110,w0,w116,w93,w13,w5,w104],[w110,w0,w15,w115,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_8 : LevelN true s7_T 6 s7_d_6_8 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 143 [6900907307222959622,17015360199055139364,4266054643447441247,2455610010441367586,1995711538364694532,2464263054878912824,1734487509015148674,2751561855743263195,1341816652754513186,1687631561416782178,12633150846929029300,36823834703]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_9 : List (List Nat) := [[w110,w0,w15,w115,w13,w5],[w240,w110,w0,w15,w13,w5],[w229,w37,w0,w15,w93,w13,w104],[w116,w15,w124,w93,w13,w5,w104],[w0,w116,w15,w115,w93,w13,w5],[w0,w116,w15,w115,w13,w5],[w258,w0,w15,w115,w13,w5],[w358,w0,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_9 : LevelN true s7_T 6 s7_d_6_9 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 126 [3645647553072101153,3436149699115102754,12835658140377866030,3373902978337547958,3824115210897467422,5987312577062851957,3662022514278862675,5846364051163192882,3612770007146185441,708151533634654755]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_10 : List (List Nat) := [[w0,w15,w53,w115,w13,w5,w104],[w0,w15,w53,w115,w13,w5],[w240,w0,w15,w53,w13,w5],[w6,w0,w15,w115,w13,w5],[w240,w6,w0,w15,w13,w5],[w229,w0,w15,w115,w93,w13,w5],[w0,w15,w115,w93,w13,w133,w5],[w134,w0,w15,w115,w93,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_10 : LevelN true s7_T 6 s7_d_6_10 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 144 [13488582167682611068,1288722458250514980,10804929568779096610,8221059758678546466,9434238778490298658,3252464464869659521,2464351368002413091,15066818398564233601,6277499401269344302,16497126328800059954,11493769346046442277,3865950951437693]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_11 : List (List Nat) := [[w0,w15,w115,w93,w13,w5,w45],[w15,w115,w124,w13,w5,w104],[w0,w15,w115,w92,w13,w5,w104],[w0,w15,w115,w359,w13,w5],[w229,w0,w15,w115,w13,w5],[w15,w115,w124,w13,w5],[w0,w15,w115,w245,w13,w5],[w0,w15,w360,w115,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_11 : LevelN true s7_T 6 s7_d_6_11 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 222 [2464251782728384303,4157685801717928275,3842473272752202620,4883015199903161134,2491285691989909508,3459712452318613811,3544951047311065888,228045249133491061,10445273753534530051,13975576754522551091,17985757697628305205,6172515286836764583,8302238128034887989,2403830528266681919,3251075431129043237,2536179799556235826,2520312777254510882,3427978063347]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_12 : List (List Nat) := [[w0,w15,w115,w13,w133,w5],[w134,w0,w15,w115,w13,w5],[w361,w0,w15,w115,w13,w5],[w0,w15,w115,w92,w13,w5],[w0,w15,w115,w13,w5,w45],[w238,w0,w15,w115,w13,w5],[w0,w15,w115,w13,w5],[w240,w0,w15,w93,w13,w5,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_12 : LevelN true s7_T 6 s7_d_6_12 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 211 [12247278403096739343,15123969507948832045,12744961354351112914,16073968376689660635,17451223307258114722,2959869787375875008,2462663200761569809,4603789472787718809,3256704908205889303,9291538593227809321,4549342433847230255,3256896322785190703,2464087892674023971,2459865011304210994,3248029319608476947,3251072343053775137,3252480615323083314,7129774414131564019,34]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_13 : List (List Nat) := [[w240,w0,w15,w92,w13,w5],[w240,w0,w15,w13,w5,w45],[w240,w238,w0,w15,w13,w5],[w232,w0,w15,w13,w5,w104],[w233,w0,w15,w93,w13,w5,w104],[w0,w15,w93,w92,w45,w104],[w0,w17,w15,w93,w13,w5,w104],[w0,w17,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_13 : LevelN true s7_T 6 s7_d_6_13 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 158 [1666004410157897137,1306518800141785058,17449338254130196747,17087131894239392491,15339835711081750798,6935548103709864526,1682640227184743174,2459200363500515875,6898158012692820523,148548123212530222,2457546692294029856,3148930117091098555,11606598671195626683,13735754529807528991,1007222358365031883,12862990562043]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_14 : List (List Nat) := [[w61,w0,w93,w13,w5,w104],[w0,w15,w243,w93,w13,w5,w104],[w0,w15,w243,w13,w5,w104],[w0,w15,w93,w13,w5,w118,w104],[w362,w0,w15,w13,w5,w104],[w0,w244,w15,w93,w13,w5,w104],[w0,w15,w242,w93,w13,w5,w104],[w0,w15,w242,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_14 : LevelN true s7_T 6 s7_d_6_14 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 133 [2236022509289935393,16125120992566992907,14677513803234549952,2526853934614594093,17454051202008334267,773227699835661325,9324710038931243280,13673453421858620945,341322564742403067,4613020529460289723,13527477462866462304,34]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_15 : List (List Nat) := [[w119,w226,w15,w13,w5,w104],[w75,w119,w15,w13,w249,w5,w104],[w75,w119,w15,w13,w5,w45,w104],[w75,w0,w15,w13,w141,w104],[w75,w113,w0,w15,w5,w104],[w75,w363,w15,w13,w5,w104],[w75,w0,w15,w56,w5,w104],[w100,w75,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_15 : LevelN true s7_T 6 s7_d_6_15 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 133 [8409029205585502689,1084511338838167896,2334557855994589741,2461173020423762621,12828046289822548040,2027132007655546149,2603778920022147106,2533488096295919682,7550497954051401922,3369361050684891232,1017574769187]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_16 : List (List Nat) := [[w75,w58,w15,w13,w5,w104],[w0,w15,w13,w364,w5,w104],[w75,w0,w15,w92,w45,w104],[w0,w15,w250,w13,w5,w104],[w75,w0,w17,w15,w13,w5,w104],[w119,w152,w15,w13,w249,w5,w104],[w119,w0,w33,w15,w249,w5,w104],[w119,w0,w15,w359,w249,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_16 : LevelN true s7_T 6 s7_d_6_16 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 115 [2441350285646505906,298403868344562706,4766974654420508676,12838345000857248802,17501565451951547173,4521950734912819,306315161162777090,13526212020638200083,12823423517804597499,4890634974210]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_17 : List (List Nat) := [[w119,w0,w15,w13,w251,w5,w104],[w0,w106,w255,w15,w13,w5,w104],[w119,w152,w106,w15,w13,w5,w104],[w119,w252,w0,w15,w13,w5,w104],[w22,w119,w0,w365,w15,w13,w104],[w229,w119,w0,w365,w15,w13,w104],[w253,w0,w33,w15,w13,w5,w104],[w110,w253,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_17 : LevelN true s7_T 6 s7_d_6_17 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 45 [1171304648400966321,13955298386871448739,8486611988334495253,1995902999376971718,508851]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_18 : List (List Nat) := [[w253,w0,w15,w92,w13,w5,w104],[w119,w0,w255,w116,w15,w13,w5],[w0,w255,w33,w15,w13,w5,w104],[w110,w0,w255,w15,w13,w5,w104],[w0,w255,w116,w15,w13,w5],[w0,w255,w15,w92,w13,w5,w104],[w119,w15,w117,w13,w5,w104],[w119,w15,w245,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_18 : LevelN true s7_T 6 s7_d_6_18 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 85 [1374496479339476123,1502845423463514485,1379246297513537844,8205897397465846561,8553144369234804607,5697710027620070111,5918383493025847120,551]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_19 : List (List Nat) := [[w119,w152,w33,w15,w13,w5,w104],[w119,w152,w15,w13,w31,w5,w104],[w22,w119,w152,w15,w13,w5,w104],[w110,w119,w152,w15,w13,w5,w104],[w119,w152,w116,w15,w13,w5],[w119,w152,w15,w92,w13,w5,w104],[w119,w152,w15,w13,w5,w45,w104],[w238,w119,w152,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_19 : LevelN true s7_T 6 s7_d_6_19 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 53 [17492789183704267055,17532315634672738084,8948073273094144262,1539157194627939119,17371828886776640798,17925134916450029348,17838592053451804471,79100797890372]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_20 : List (List Nat) := [[w119,w153,w33,w15,w13,w5,w104],[w119,w153,w15,w13,w31,w5,w104],[w22,w119,w153,w15,w13,w5,w104],[w110,w119,w153,w15,w13,w5,w104],[w119,w153,w15,w92,w13,w5,w104],[w119,w153,w15,w13,w5,w45,w104],[w238,w119,w153,w15,w13,w5,w104],[w119,w0,w15,w13,w141,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_20 : LevelN true s7_T 6 s7_d_6_20 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 59 [15194898589602346770,13294967987227290400,2236992663466742307,17616811952746476030,3873102020029186056,5698446047883541949,415099020700888565]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_21 : List (List Nat) := [[w113,w119,w0,w15,w5,w104],[w165,w119,w0,w15,w13,w5,w104],[w119,w0,w33,w15,w31,w5,w104],[w119,w0,w33,w116,w13,w5,w104],[w258,w119,w0,w33,w13,w5,w104],[w119,w0,w354,w15,w13,w5,w104],[w119,w0,w15,w359,w31,w5,w104],[w119,w0,w15,w56,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_21 : LevelN true s7_T 6 s7_d_6_21 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 83 [10306030879169971204,2437042290266846641,13913403706650063503,3312319115350259477,2665235388390629293,12772944313827798513,4612947760143740407,2937064082513266272,12381203684001786667,101537098676828]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_22 : List (List Nat) := [[w100,w119,w0,w15,w13,w104],[w119,w0,w15,w13,w142,w5,w104],[w119,w0,w15,w13,w366,w5,w104],[w22,w37,w119,w0,w15,w13,w104],[w119,w353,w0,w15,w13,w5,w104],[w119,w0,w15,w143,w13,w5,w104],[w110,w119,w0,w116,w13,w5,w104],[w110,w258,w119,w0,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_22 : LevelN true s7_T 6 s7_d_6_22 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 53 [14078259156450674182,3959595559646150350,12772771970784891825,18163338521386885394,5787611120794673]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_23 : List (List Nat) := [[w229,w37,w119,w0,w15,w13,w104],[w119,w116,w15,w124,w13,w5,w104],[w258,w119,w0,w116,w15,w13,w5],[w119,w0,w15,w13,w154,w5,w104],[w0,w15,w13,w154,w5,w104],[w119,w0,w15,w13,w1,w5,w104],[w48,w119,w0,w15,w13,w5,w104],[w233,w119,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_23 : LevelN true s7_T 6 s7_d_6_23 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 70 [1302401292879090541,4729539045469122852,13473128531485303931,6675197972261244459,5166802679215362683,697876759436440338]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_24 : List (List Nat) := [[w119,w0,w15,w92,w45,w104],[w119,w0,w367,w15,w13,w5,w104],[w0,w367,w15,w13,w5,w104],[w119,w0,w17,w15,w13,w5,w104],[w119,w0,w17,w13,w5,w104],[w61,w119,w0,w15,w13,w5,w104],[w61,w119,w0,w13,w5,w104],[w119,w0,w15,w13,w5,w118,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_24 : LevelN true s7_T 6 s7_d_6_24 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 136 [13524076064644205858,15229866869560459954,17748504654917012768,11725869639875373974,4683763446793152847,72236888257463296,6655373270200709222,725079658992727290,14623653021857727936,5740582943968065423,153437531027917480,16082466432935589472,41923756413909232]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_25 : List (List Nat) := [[w119,w0,w15,w13,w368,w5,w104],[w0,w15,w13,w368,w5,w104],[w119,w0,w15,w13,w320,w5,w104],[w311,w119,w0,w15,w13,w5,w104],[w119,w137,w0,w15,w13,w5,w104],[w137,w0,w15,w13,w5,w104],[w119,w0,w15,w322,w13,w5,w104],[w119,w0,w244,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_25 : LevelN true s7_T 6 s7_d_6_25 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 73 [12975912531492348482,8863383161208570951,2743807124048445706,28714846768207452,1155856165500088337,44494322352]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_26 : List (List Nat) := [[w0,w369,w11,w15,w13,w5,w104],[w0,w369,w15,w13,w5,w104],[w370,w0,w371,w15,w13,w5,w104],[w370,w0,w15,w13,w5,w104],[w0,w11,w116,w15,w13,w5,w104],[w258,w0,w11,w15,w13,w5,w104],[w372,w0,w15,w13,w5,w104],[w107,w0,w15,w373,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_26 : LevelN true s7_T 6 s7_d_6_26 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 84 [3549752625990814587,1382717252973409089,4612918665770965459,72985005574522464,2305882738001042737,483892946259699204]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_27 : List (List Nat) := [[w0,w15,w374,w13,w5,w104],[w107,w0,w116,w15,w13,w5,w104],[w375,w0,w15,w13,w5,w104],[w0,w116,w15,w13,w376,w5],[w0,w377,w15,w13,w5,w104],[w0,w15,w13,w376,w378,w5,w104],[w0,w15,w13,w378,w5,w104],[w379,w0,w15,w13,w5,w380,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_27 : LevelN true s7_T 6 s7_d_6_27 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 138 [2744415946133287105,8153962977574518850,292735162217732459,3826682201387720768,3602914887073915187,6935547828764754211,10030139882253320966,4765685965037576464,1585584828238397504,3354978]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_28 : List (List Nat) := [[w379,w0,w15,w13,w5,w104],[w0,w116,w15,w381,w13,w5,w104],[w0,w15,w382,w381,w13,w5,w104],[w0,w15,w382,w13,w5,w104],[w383,w0,w15,w13,w5,w104],[w384,w0,w15,w13,w5,w104],[w385,w0,w15,w13,w5,w104],[w18,w0,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_28 : LevelN true s7_T 6 s7_d_6_28 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 131 [7398292687036722097,1924082897117380827,3680306263056530290,459437548490539323,4908923749024555298,7377760556633187872,3676731973864993043,7351000784122749121,988312523648148256]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_29 : List (List Nat) := [[w0,w15,w386,w13,w5,w104],[w387,w0,w15,w13,w5,w104],[w0,w388,w116,w15,w13,w5],[w0,w116,w15,w261,w13,w5,w104],[w0,w15,w261,w13,w5,w104],[w108,w116,w15,w124,w13,w5,w104],[w389,w0,w15,w13,w5,w104],[w0,w116,w15,w245,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_29 : LevelN true s7_T 6 s7_d_6_29 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 148 [18615960852308257,12371670892611134980,7692230283328439089,3823893913215745382,4840200543077175,4256957256674033071,6935548104465468417,3833544987646378758,7351000784122740753,2401005418242589728,1309807905]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_30 : List (List Nat) := [[w0,w15,w245,w13,w5,w45,w104],[w264,w161,w0,w15,w13,w5,w104],[w161,w0,w15,w13,w265,w5,w104],[w266,w161,w0,w15,w13,w5,w104],[w161,w0,w390,w15,w13,w5,w104],[w161,w0,w33,w15,w13,w5,w104],[w161,w0,w15,w13,w31,w5,w104],[w22,w161,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_30 : LevelN true s7_T 6 s7_d_6_30 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 46 [3602998475998719755,17644253292455065858,17586539912248705244,17294349511124373037,3467208638021234221,394758]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_31 : List (List Nat) := [[w110,w161,w0,w15,w13,w5,w104],[w161,w0,w15,w92,w13,w5,w104],[w161,w0,w15,w13,w5,w45,w104],[w238,w161,w0,w15,w13,w5,w104],[w0,w15,w257,w13,w5,w104],[w152,w0,w15,w13,w141,w104],[w113,w152,w0,w15,w5,w104],[w152,w0,w33,w15,w31,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_31 : LevelN true s7_T 6 s7_d_6_31 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 110 [4650235827903913801,10369802846961953798,4702176876385288264,19341230140825163,17448047986783315460,3919051073694990365,17500762991812902195,13092034768499717591,2091464699298324958,17426034108526435740,17500917911800098845,33277554170]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_32 : List (List Nat) := [[w152,w0,w33,w116,w15,w13,w5],[w162,w0,w15,w13,w5,w104],[w363,w152,w15,w13,w5,w104],[w152,w0,w15,w56,w5,w104],[w100,w152,w0,w15,w13,w104],[w152,w0,w15,w13,w142,w5],[w0,w391,w15,w13,w5,w104],[w22,w37,w152,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_32 : LevelN true s7_T 6 s7_d_6_32 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 147 [112359038027699903,217967460036657424,18099000306254864176,11081388504481108249,6719935651854070587,4090587378245591107,3701176879943966515,7134228622922155526,13971270181390071296,17560379384934890302,4072967175595571974,7363497558120861955,16500727019571]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_33 : List (List Nat) := [[w0,w392,w15,w13,w5,w104],[w152,w58,w15,w13,w5,w104],[w152,w0,w15,w143,w13,w5],[w110,w152,w0,w116,w15,w13,w5],[w152,w116,w15,w124,w13,w5],[w152,w0,w116,w15,w92,w13,w5],[w0,w15,w13,w120,w5,w104],[w152,w0,w15,w13,w1,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_33 : LevelN true s7_T 6 s7_d_6_33 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 143 [459437548184355137,6744418562047030339,15521168082548255581,3437208708467224856,3979211478936846386,3695469829772218675,1230009584380228407,3540143707664890142,14246499447081652156,14040238131097290203,13853155750687250674,459423426936954674,1518239818225300547,5147381559]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_34 : List (List Nat) := [[w48,w152,w0,w15,w13,w5,w104],[w152,w0,w15,w92,w45,w104],[w393,w0,w15,w13,w5,w104],[w152,w0,w17,w15,w13,w5,w104],[w61,w152,w0,w15,w13,w5,w104],[w152,w0,w15,w13,w5,w118],[w0,w15,w13,w141,w104,w138],[w113,w0,w15,w5,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_34 : LevelN true s7_T 6 s7_d_6_34 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 170 [5228435345088810785,3459683925677175491,14902185976828726579,17524399010237980146,4837547765744763165,1287768909981942784,10306030401896803353,1287773383975711431,12917729521927549226,806144554057269296,14094281954114449775,4040255749976350514,16083264473799684595,14640026809291028739,13685149362953651373,13899711339698258948,6944592075616548281,23531]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_35 : List (List Nat) := [[w165,w0,w15,w13,w5,w138],[w166,w0,w15,w13,w5,w104],[w0,w33,w15,w31,w5,w104,w138],[w0,w33,w171,w15,w13,w5,w104],[w0,w171,w15,w13,w31,w5,w104],[w0,w15,w56,w5,w104,w138],[w100,w0,w15,w13,w104,w138],[w0,w15,w13,w230,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_35 : LevelN true s7_T 6 s7_d_6_35 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 148 [17526285095373837075,13891863369495671069,4612918665502523392,17357093686568027744,17636164280504021053,4631883442007564349,278971405374135792,16073696674790880269,14090861409235039521,4764239752421389112,10145286922076629186,10154327252293697709,3741434448349955590,18088151751278599667,13347314748802478060,1154715924834632083,1]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_36 : List (List Nat) := [[w0,w15,w13,w394,w5,w104],[w22,w37,w0,w15,w13,w104,w138],[w22,w0,w171,w15,w13,w5,w104],[w0,w15,w139,w13,w5,w104],[w110,w0,w171,w15,w13,w5,w104],[w171,w15,w124,w13,w5,w104],[w0,w276,w171,w15,w13,w5,w104],[w0,w171,w15,w13,w277,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_36 : LevelN true s7_T 6 s7_d_6_36 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 104 [2323929156261380288,7071178085605203980,1138653168794624376,4612918988093796364,16214221151303370336,4157730342519289793,8454979809462014737,4701184211394824129,16112551402174168561,730110223354955809]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_37 : List (List Nat) := [[w280,w0,w171,w15,w13,w5,w104],[w395,w0,w171,w15,w13,w5,w104],[w0,w171,w15,w92,w13,w5,w104],[w0,w171,w15,w13,w5,w45,w104],[w238,w0,w171,w15,w13,w5,w104],[w396,w0,w15,w13,w5,w45,w104],[w0,w15,w13,w1,w5,w104,w138],[w48,w0,w15,w13,w5,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_37 : LevelN true s7_T 6 s7_d_6_37 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 74 [5170328213976109079,18168047844097266655,16132489757598208541,7206881937281982241,217304166538675904,16293444500636837380,3593604239573515442,2386100619629830419,3088863]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_38 : List (List Nat) := [[w233,w0,w15,w13,w5,w138],[w397,w0,w15,w13,w5,w104],[w0,w15,w92,w45,w104,w138],[w0,w17,w15,w13,w5,w104,w138],[w61,w0,w15,w13,w5,w104,w138],[w0,w15,w13,w5,w172,w104],[w0,w33,w285,w13,w5,w104],[w110,w0,w285,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_38 : LevelN true s7_T 6 s7_d_6_38 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 161 [17526822411854091027,17599139357096870685,459437549444846109,3520896476305637652,3593814379351716699,14631292652197048516,6560632345564329163,6623388501813834207,14281441207686151959,1235167033585168662,12732521327554474463,3593633637143859392,4665946031942011945,5629798674457690176,1261608229305204216,2315432022490746881,1797423648]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_39 : List (List Nat) := [[w0,w116,w15,w285,w13,w5],[w0,w15,w285,w13,w5,w45,w104],[w0,w288,w114,w15,w13,w5,w104],[w0,w114,w15,w13,w289,w5,w104],[w292,w0,w114,w15,w13,w5,w104],[w398,w0,w114,w15,w13,w5,w104],[w0,w33,w114,w15,w13,w5,w104],[w0,w33,w114,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_39 : LevelN true s7_T 6 s7_d_6_39 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 93 [17474672616242098655,2157799403644175133,4467062717953593811,17583072453675163586,4746778880320279581,4746622058254048755,4464261081583590901,13055721040370453795,374888883813367876,1030008185589406932,14829703748083781648,90598733296565007,429731405008]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_40 : List (List Nat) := [[w0,w114,w15,w13,w31,w5,w104],[w22,w0,w114,w15,w13,w5,w104],[w110,w0,w114,w15,w13,w5,w104],[w110,w0,w114,w13,w5,w104],[w0,w114,w15,w92,w13,w5,w104],[w0,w114,w15,w13,w5,w45,w104],[w238,w0,w114,w15,w13,w5,w104],[w0,w182,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_40 : LevelN true s7_T 6 s7_d_6_40 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 118 [2159251582664508476,4255626796067839924,7742518800125386502,15257299543799090436,7742515807932972252,7209682681363221774,17590288146626235853,18090783799586579485,13863209109103300016,2160337368659705862,1081994465990795029,4733561204486811899,6935547828765412161,2161362035403723782,1307265861]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_41 : List (List Nat) := [[w148,w15,w83,w13,w5,w104],[w148,w0,w15,w13,w141,w104],[w148,w113,w0,w15,w5,w104],[w148,w0,w33,w15,w31,w5,w104],[w148,w0,w33,w116,w15,w13,w5],[w0,w15,w13,w239,w5,w104],[w148,w0,w116,w15,w13,w31,w5],[w148,w0,w15,w56,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_41 : LevelN true s7_T 6 s7_d_6_41 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 149 [14660419467007352651,16078621557097545489,13534678508697044801,4890689137633220604,1030739088683957939,2157887618608218116,667059978358862499,6582887209063788646,3827485430331169565,11897933263418965492,9203090221796970975,4258704594516123126,306598800151609601,13569872347900829700,2937259903341051382,7264392779930017266,13314751335548095590,5581153954463235774,349256289660785119]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_42 : List (List Nat) := [[w148,w100,w0,w15,w13,w104],[w148,w0,w15,w13,w142,w5],[w399,w0,w15,w13,w5,w104],[w148,w96,w15,w13,w5,w104],[w148,w22,w37,w0,w15,w13,w104],[w148,w22,w0,w116,w15,w13,w5],[w149,w0,w15,w13,w5,w104],[w148,w0,w15,w143,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_42 : LevelN true s7_T 6 s7_d_6_42 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 126 [7728703776629153798,14899011777408714240,12682738253285154622,1612588894401327299,6995786081627275536,12913180057984847181,17523817137511341565,16124045492871755037,440774373623826769,459437548184343617,13989078634986422548,78671992372199631]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_43 : List (List Nat) := [[w148,w110,w0,w116,w15,w13,w5],[w0,w116,w184,w15,w13,w5],[w148,w116,w15,w124,w13,w5],[w148,w15,w124,w13,w5],[w148,w0,w296,w116,w15,w13,w5],[w148,w0,w116,w15,w13,w201,w5],[w148,w204,w0,w116,w15,w13,w5],[w148,w297,w0,w116,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_43 : LevelN true s7_T 6 s7_d_6_43 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 92 [1324585071401300914,16236777590019191125,377723286298435057,2157894783230829023,16129075125953967539,4463722400170505299,5842669816214839093,1537158028109239633,10363976796401022961,440782408460287482,13328792184170628063,2160709533872026815,4467115494524449238,18254179824667058117,8205354140527877948,37750595215400211]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_44 : List (List Nat) := [[w148,w0,w116,w15,w92,w13,w5],[w148,w0,w116,w15,w13,w5,w45],[w148,w238,w0,w116,w15,w13,w5],[w0,w15,w189,w13,w5,w104],[w148,w15,w13,w294,w5,w104],[w148,w0,w15,w13,w1,w5,w104],[w148,w48,w0,w15,w13,w5,w104],[w148,w0,w15,w92,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_44 : LevelN true s7_T 6 s7_d_6_44 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 113 [3238524609772851663,13775658528182958991,2503761406247310356,1243105664524726735,12485250149905844,3700706521800211639,16940015838209057088,13768086557724489167,13741674274214850930,2161646113696512846,4521245526809336791,13722995741544353115,16094734752742583551,264224625]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_45 : List (List Nat) := [[w0,w15,w13,w5,w191,w104],[w148,w0,w17,w15,w13,w5,w104],[w148,w61,w0,w15,w13,w5,w104],[w148,w0,w15,w13,w5,w118],[w153,w0,w15,w13,w141,w104],[w113,w153,w0,w15,w5,w104],[w165,w153,w0,w15,w13,w5],[w153,w0,w33,w15,w31,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_45 : LevelN true s7_T 6 s7_d_6_45 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 147 [17468613364102660353,18157342846519063273,2157506865796219908,8165553628513747208,8205302128365503473,1320081503211872030,821344204070486495,13030285572667162380,2161657123860081919,323452392353561591,15219157914917167936,12700224860496060215,2091464755202555061,410344000871931180,44245185742307585,2827683995019947933,7154871399391]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_46 : List (List Nat) := [[w153,w0,w15,w56,w5,w104],[w100,w153,w0,w15,w13,w104],[w22,w37,w153,w0,w15,w13,w104],[w153,w0,w15,w13,w1,w5,w104],[w48,w153,w0,w15,w13,w5,w104],[w233,w153,w0,w15,w13,w5],[w153,w0,w15,w92,w45,w104],[w153,w0,w17,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_46 : LevelN true s7_T 6 s7_d_6_46 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 127 [7351062977310768307,4464065806979351344,3485895184654086967,18357575881578390284,1004962552526680886,11274794598533305220,14641540024887419155,4374010069155859395,15218507790122487074,11274794596857767152,17379705670443218607,459344682209]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_47 : List (List Nat) := [[w61,w153,w0,w15,w13,w5,w104],[w0,w116,w15,w83,w13,w5,w104],[w258,w0,w15,w83,w13,w5,w104],[w0,w15,w352,w13,w5,w104],[w0,w15,w8,w63,w104],[w0,w116,w15,w13,w141,w104],[w0,w15,w13,w141,w104,w202],[w193,w0,w15,w13,w141,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_47 : LevelN true s7_T 6 s7_d_6_47 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 172 [4377300320642347282,8409541504362688769,3569966798225883969,3687659772363932747,17430652439020830963,9358309730156666854,3062974590954196484,17518552715865486848,2158207013609523229,14824952874087400,14300018579758859312,3423262553918288676,3324538473211176914,9060444986612400200,4948048666401406397,1809878378547817644,2466485454241627426,707251]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_48 : List (List Nat) := [[w258,w0,w15,w13,w141,w104],[w113,w0,w116,w15,w5,w104],[w113,w0,w15,w5,w104,w202],[w193,w113,w0,w15,w5,w104],[w113,w258,w0,w15,w5,w104],[w165,w0,w15,w13,w63,w104],[w165,w0,w116,w15,w13,w5],[w193,w165,w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_48 : LevelN true s7_T 6 s7_d_6_48 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 188 [288303114948779506,15006067776775463014,6421557551052692977,17406264254408023837,13281642723602100089,4781515631514487477,2437054955339763776,13116173036466835935,2115359951211246634,10044833392221691227,313882374798385664,7350474730486231556,460970397432683296,16082358603464311600,1239335186247912337,17571108351233762320,1959121950365444381,11352224037770986267,13515829276926589392,232]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_49 : List (List Nat) := [[w82,w0,w15,w13,w104],[w0,w33,w116,w15,w31,w5,w104],[w193,w0,w33,w15,w31,w5,w104],[w0,w33,w15,w183,w104],[w0,w33,w15,w124,w13,w5,w104],[w33,w116,w15,w124,w13,w5,w104],[w33,w15,w124,w13,w5,w104],[w126,w33,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_49 : LevelN true s7_T 6 s7_d_6_49 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 147 [7124836043228942815,17882138221855240672,2161603705280865008,17429027443684007714,13771447227898804765,4463229816785214965,453808555690735975,17907402246588568543,535684972508776989,18037443388939681566,16192725378498848797,11664074586128854625,8941635239619452711,4466587728934423423,16083222001585352968,11203999426426392963,13242772667223080091,16112608695461820361,9502375042210345603,13256978257537620987,9502369887818649468,265115530003]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_50 : List (List Nat) := [[w126,w33,w15,w13,w5,w104],[w0,w33,w116,w15,w201,w5,w104],[w208,w33,w15,w13,w5,w104],[w304,w33,w15,w13,w5,w104],[w400,w0,w15,w13,w5,w104],[w0,w306,w33,w15,w13,w5,w104],[w0,w15,w13,w401,w5,w104],[w0,w402,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_50 : LevelN true s7_T 6 s7_d_6_50 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 161 [4412468028998751409,14110877272814468157,14312966492630040051,11664239531931194307,4844065460263198201,17645748896357261791,9502385147698339756,16291510538977612069,16091627690295016691,9377815909572355715,459437547933668225,4716420146760124000,2459371632770322911,459510115752612884,293333447473169472,55184433619558464]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_51 : List (List Nat) := [[w363,w0,w116,w15,w13,w5,w104],[w258,w363,w0,w15,w13,w5,w104],[w0,w15,w124,w13,w31,w5,w104],[w15,w124,w13,w31,w5,w104],[w126,w15,w13,w31,w5,w104],[w403,w0,w15,w13,w5,w104],[w0,w116,w15,w56,w5,w104],[w100,w0,w116,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_51 : LevelN true s7_T 6 s7_d_6_51 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 181 [2387269797165495217,343713893688879874,18420249937623281665,12732203480447359835,2205573175057685337,16085085358478387641,4329001317222167217,4340641268496200625,3729836177543645486,1259058535430664671,459449281768276292,12804333776380968964,12817031929474955953,15356697707756337345,2334612831338515123,5497824440329256434,16086754373952103219,2158126584999887537,158507958499062757]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_52 : List (List Nat) := [[w208,w15,w13,w31,w5,w104],[w304,w15,w13,w31,w5,w104],[w0,w15,w56,w5,w104,w202],[w100,w0,w15,w13,w104,w202],[w0,w15,w13,w142,w5,w202],[w0,w15,w13,w313,w5,w104],[w193,w0,w15,w56,w5,w104],[w193,w100,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_52 : LevelN true s7_T 6 s7_d_6_52 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 211 [1090911421738496289,2480108971359878644,2394543988468211515,4464491251594976801,2383445007101600346,2157941250649354892,14466197812392632971,434081375898173960,2158046804034056940,4262850975311737499,10016043028260265458,1448106020746378002,5515655018013540900,28947899195558732,12682290770903351364,13988190090831856714,12335961552459790536,7398288325287382046,7398288325279424236,215351094306]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_53 : List (List Nat) := [[w0,w306,w15,w13,w31,w5,w104],[w258,w0,w15,w56,w5,w104],[w100,w258,w0,w15,w13,w104],[w258,w0,w15,w13,w142,w5],[w311,w0,w15,w13,w63,w104],[w0,w15,w56,w259,w104],[w0,w15,w13,w142,w404,w5,w104],[w0,w15,w13,w142,w320,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_53 : LevelN true s7_T 6 s7_d_6_53 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 126 [3148543330626895995,2324460088475693535,3684563392225355366,7074806173562701318,153750359366641152,7371833016467063072,10088286494931301120,14466439421552556232,10127523310988550200,3690137075136356355,8896379649]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_54 : List (List Nat) := [[w0,w405,w15,w13,w5,w104],[w0,w96,w116,w15,w13,w5,w104],[w0,w15,w13,w366,w406,w5,w104],[w110,w0,w15,w366,w5,w104],[w0,w116,w15,w13,w366,w5],[w193,w0,w15,w13,w366,w5],[w22,w37,w0,w116,w15,w13,w104],[w193,w22,w37,w0,w15,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_54 : LevelN true s7_T 6 s7_d_6_54 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 113 [3690479432720540513,12912671567062010641,3463619209305223997,2469135879671648801,4616752783579886048,2447732432249376,12831074272111570386,15789051605635702264,9557165488573690335,2]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_55 : List (List Nat) := [[w22,w0,w15,w124,w13,w5,w104],[w22,w15,w124,w13,w5,w104],[w22,w126,w15,w13,w5,w104],[w22,w208,w15,w13,w5,w104],[w22,w304,w15,w13,w5,w104],[w22,w0,w306,w15,w13,w5,w104],[w0,w407,w15,w13,w5,w104],[w0,w58,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_55 : LevelN true s7_T 6 s7_d_6_55 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 141 [3486312850502587249,14094926133306145203,3736613246204982071,14056819739975508447,17524369486639217715,2141483286863801117,15790230314246272015,9818113424361371665,14952602726280795938,1090523086158766635,1401767449017287205,7724571000582455586,5372985583859383]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_56 : List (List Nat) := [[w258,w0,w58,w15,w13,w5,w104],[w0,w15,w143,w13,w5,w202],[w258,w0,w15,w143,w13,w5],[w0,w116,w15,w13,w313,w5,w104],[w110,w0,w15,w124,w13,w5,w104],[w110,w116,w15,w124,w13,w5,w104],[w110,w15,w124,w13,w5,w104],[w126,w110,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_56 : LevelN true s7_T 6 s7_d_6_56 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 98 [873121068167991842,3441346061537513762,3540394593530953746,12759340635508556255,5372535125210591537,18031840903471161120,4159012431910247323,12267235527674116531,18054834083403365531,15255875241033628872,2833907]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_57 : List (List Nat) := [[w126,w110,w15,w13,w5,w104],[w204,w37,w0,w116,w15,w13,w104],[w229,w37,w0,w116,w15,w13,w104],[w110,w208,w15,w13,w5,w104],[w110,w304,w15,w13,w5,w104],[w110,w0,w306,w15,w13,w5,w104],[w229,w37,w258,w0,w15,w13,w104],[w110,w0,w244,w15,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_57 : LevelN true s7_T 6 s7_d_6_57 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 107 [4340411273016317617,4409326659450977597,4446194072866250556,18070793614637624125,18070043030984797213,3323980545871596573,4464951866972966696,16316843176289886938,7718649353317970562,7329047385259844226,15294230977906277392,3035]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_58 : List (List Nat) := [[w0,w296,w15,w124,w13,w5,w104],[w0,w15,w124,w13,w201,w5,w104],[w204,w0,w15,w124,w13,w5,w104],[w297,w0,w15,w124,w13,w5,w104],[w258,w0,w116,w15,w124,w13,w5],[w0,w116,w15,w115,w124,w13,w5],[w0,w15,w124,w92,w13,w5,w104],[w0,w15,w124,w13,w5,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_58 : LevelN true s7_T 6 s7_d_6_58 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 86 [16099275744103838065,17974318092246709427,6574678023378848981,7052419112220869087,9664145633685836087,1527656323436716468,2159275231059580689,16121793687641408684,7782339697771224257,13377011]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_59 : List (List Nat) := [[w238,w0,w15,w124,w13,w5,w104],[w296,w15,w124,w13,w5,w104],[w15,w124,w13,w201,w5,w104],[w204,w15,w124,w13,w5,w104],[w297,w15,w124,w13,w5,w104],[w258,w116,w15,w124,w13,w5],[w258,w15,w124,w13,w5,w104],[w116,w171,w15,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_59 : LevelN true s7_T 6 s7_d_6_59 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 148 [3629984794902870449,14645138313241605087,16083252372221147075,6861174350472756915,8942378215031042876,11194176062786556383,16112642783468033985,1412825291333251523,16090303683584979761,13969935386166375875,1411704619475475954,4157725690287193243,16112046133149252019,3630428194256861281,4157758269629371701,1239392953409266556,2904421201]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_60 : List (List Nat) := [[w116,w15,w124,w13,w5,w202],[w116,w15,w200,w124,w13,w5,w104],[w408,w116,w15,w124,w13,w5,w104],[w116,w15,w115,w124,w13,w5],[w116,w15,w124,w92,w13,w5,w104],[w116,w15,w124,w13,w5,w104],[w15,w200,w124,w13,w5,w104],[w314,w15,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_60 : LevelN true s7_T 6 s7_d_6_60 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 126 [4464971443886485985,2158839532837003259,6832487703743771597,12645049052603430197,10633936823576154973,3867780585362878947,11183452998097384389,4483267025411584857,17427872782579085589,11203966980761324317,8631634357285788467,12964805533994907591,16083217605946743609,1065388975797185]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_61 : List (List Nat) := [[w15,w124,w92,w13,w5,w104],[w15,w124,w13,w5,w45,w104],[w238,w15,w124,w13,w5,w104],[w15,w124,w359,w13,w5,w104],[w229,w15,w124,w13,w5,w104],[w126,w296,w15,w13,w5,w104],[w126,w15,w13,w201,w5,w104],[w204,w126,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_61 : LevelN true s7_T 6 s7_d_6_61 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 203 [8978838580443078555,13033944510534491035,2161235003600123849,11174866309590234006,12929304512348167667,16112538679336612665,4170860531402618849,3705932475499344755,12942001395964437403,14533979334163798841,4157724876802308535,8976706764969991966,13106338389711642483,4340893682446315801,1259945439625343859,11185062637926740787,15940721637669810483,16083267834103411667,13923788863720078547,15076947417844628243,4340858571596774963,18281009271109787123,3329236805178620957,60146143]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_62 : List (List Nat) := [[w126,w297,w15,w13,w5,w104],[w126,w258,w116,w15,w13,w5],[w126,w116,w15,w92,w13,w5,w104],[w126,w15,w92,w13,w5,w104],[w126,w15,w13,w5,w45,w104],[w238,w126,w15,w13,w5,w104],[w0,w116,w15,w298,w13,w5,w104],[w116,w15,w298,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_62 : LevelN true s7_T 6 s7_d_6_62 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 160 [3680518147407073681,2177839175795749692,3670960610224452881,4331267891857732412,2158283924174748988,17565098285984767807,4337269065561388045,3572413556523474419,2158283824536207537,17428706016796554095,3594207936117982005,15259287572630979388,3798558769394430915,4229745434804231667,7364569307422995827,3766785945051683]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_63 : List (List Nat) := [[w311,w0,w116,w15,w13,w5,w104],[w311,w0,w116,w13,w5,w104],[w0,w116,w15,w13,w186,w104],[w187,w0,w116,w15,w5,w104],[w0,w296,w15,w201,w5,w104],[w409,w0,w116,w15,w13,w5,w104],[w0,w116,w15,w13,w201,w5,w202],[w0,w116,w15,w188,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_63 : LevelN true s7_T 6 s7_d_6_63 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 165 [778486950975836182,1261486188607537587,17523984644671648227,2158206141731138589,1960380022231348206,10530372728374289375,2158073062524924492,18311058966326408060,2451753335768866611,16419872696754709298,3581560048460886838,13200354299772334559,14924361756425657843,2158222706714025464,8205333186112359501,9096694227907423024,3684975003639703094,13745540146]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_64 : List (List Nat) := [[w129,w0,w116,w15,w13,w104],[w0,w211,w116,w15,w13,w5,w104],[w211,w116,w15,w13,w5,w104],[w0,w244,w116,w15,w13,w5,w104],[w0,w244,w116,w13,w5,w104],[w204,w410,w0,w15,w13,w104],[w204,w0,w116,w15,w13,w5,w202],[w258,w0,w306,w116,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_64 : LevelN true s7_T 6 s7_d_6_64 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 119 [6709786871694820870,10030588613556564972,13195052067283230726,8291972520959931197,12408386601784302419,17230195151473097142,12902835246602253107,12818172240011658001,1491170576419602692,3691247310998602545,15127342598147211403,12941053750296057,287376095]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_65 : List (List Nat) := [[w258,w0,w116,w15,w13,w5],[w208,w116,w15,w13,w5],[w209,w0,w116,w15,w13,w5],[w209,w0,w15,w13,w5],[w0,w116,w15,w13,w5,w45,w202],[w0,w116,w15,w13,w294,w5,w104],[w0,w116,w15,w13,w214,w5,w104],[w0,w15,w13,w214,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_65 : LevelN true s7_T 6 s7_d_6_65 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 177 [15122895208046477793,5859501223322932510,9430042822064414993,2890791992054834143,3311576749630681640,16122075179465761072,18226594500129922257,1165862635661618749,2675438620981417240,17572907479156982495,1302970834656177650,8083383160485586197,13579039169111580546,2157567281473206479,12914383381893079037,12976015894493205009,17517648228177467377,7593070840891281453,2444379184]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_66 : List (List Nat) := [[w411,w0,w15,w13,w5,w104],[w0,w116,w15,w13,w1,w5,w104],[w48,w0,w116,w15,w13,w5,w104],[w233,w0,w116,w15,w13,w5],[w0,w116,w15,w92,w45,w104],[w412,w0,w116,w15,w13,w5,w104],[w0,w190,w15,w13,w5,w104],[w300,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_66 : LevelN true s7_T 6 s7_d_6_66 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 171 [288312509099898673,4895939659092336742,3607869297998039728,1509232808029197332,4305968125175808833,17510070853305754079,2158083413040679965,16076501204725609311,3508354632298739970,206914482661892864,11465656346656059964,1375628756117436110,301741400707747635,12804697029620220995,78464530887401265,17523508367379661840,34589]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_67 : List (List Nat) := [[w0,w17,w116,w15,w13,w5,w104],[w61,w0,w116,w15,w13,w5,w104],[w0,w116,w15,w13,w320,w5,w104],[w0,w116,w13,w320,w5,w104],[w0,w116,w15,w322,w13,w5,w104],[w0,w116,w322,w13,w5,w104],[w208,w15,w92,w13,w5,w104],[w208,w15,w13,w5,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_67 : LevelN true s7_T 6 s7_d_6_67 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 97 [1945840289779802591,16108179795759989523,12950912028483909857,16073666663773581610,7398344574127557857,4679831421710307618,2508555518694764818,797665701966968242,12462269606828474545,206955516195253746,49839427851390765]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_68 : List (List Nat) := [[w238,w208,w15,w13,w5,w104],[w304,w15,w92,w13,w5,w104],[w304,w15,w13,w5,w45,w104],[w238,w304,w15,w13,w5,w104],[w413,w0,w15,w13,w5,w104],[w0,w15,w92,w45,w104,w202],[w0,w17,w15,w13,w5,w104,w202],[w0,w15,w13,w5,w331,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_68 : LevelN true s7_T 6 s7_d_6_68 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 161 [2390887901644595681,2408899620459777826,206973109722490127,12757498130167702063,3156777129235089424,1217395968859656434,1203835619171700914,2600583668086137374,2468276088392909890,3310723119243457037,2604425231006360304,144417412690505563,14993292263406349058,155031187041100591,318666038577996290,4567613444]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_69 : List (List Nat) := [[w258,w209,w0,w15,w13,w5],[w193,w258,w0,w15,w13,w5,w45],[w0,w15,w215,w13,w5,w104],[w193,w0,w15,w13,w1,w5,w104],[w193,w48,w0,w15,w13,w5,w104],[w193,w233,w0,w15,w13,w5],[w193,w0,w15,w92,w45,w104],[w0,w15,w13,w5,w216,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_69 : LevelN true s7_T 6 s7_d_6_69 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 175 [17690846193725362449,8153488807766860077,5388760066175576945,10044833393015783563,12335691400652001600,12323567394932624142,7206678673237480159,12361047500310848016,15398406428682797124,1359994020946826672,6557250646843243187,3311747517612482443,12907941836649114433,12757317538258008250,626062723121721568,813102820585606027,775749436822979588,17]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_70 : List (List Nat) := [[w193,w0,w17,w15,w13,w5,w104],[w193,w61,w0,w15,w13,w5,w104],[w414,w0,w306,w15,w13,w5,w104],[w0,w306,w15,w13,w336,w5,w104],[w415,w0,w306,w15,w13,w5,w104],[w0,w306,w340,w15,w13,w5,w104],[w0,w306,w15,w92,w13,w5,w104],[w0,w306,w15,w13,w5,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_70 : LevelN true s7_T 6 s7_d_6_70 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 50 [3310615814689796097,2394514637171384177,3311558461057138946,17816658783200614801,7782339664332235053,725727]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_71 : List (List Nat) := [[w238,w0,w306,w15,w13,w5,w104],[w258,w0,w335,w15,w13,w5,w104],[w258,w0,w13,w320,w5,w104],[w414,w0,w15,w336,w5,w104],[w258,w0,w338,w15,w13,w5,w104],[w258,w0,w322,w13,w5,w104],[w258,w0,w15,w13,w332,w104],[w258,w0,w15,w333,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_71 : LevelN true s7_T 6 s7_d_6_71 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 102 [5481688956580004868,17375207475989725732,3603109697175077165,6996026658684670498,1359842038696273444,3604674517292739624,4767274134368563746,3171905445134738466,205347]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_72 : List (List Nat) := [[w415,w0,w339,w15,w13,w104],[w0,w15,w13,w416,w5,w104],[w417,w0,w15,w13,w5,w104],[w258,w0,w15,w13,w294,w5,w104],[w258,w0,w15,w92,w45,w104],[w418,w0,w15,w13,w5,w104],[w0,w343,w15,w13,w5,w104],[w258,w412,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_72 : LevelN true s7_T 6 s7_d_6_72 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 146 [4479398136039477983,2396269143611147487,14070406758323470402,306807879805071772,2597388559790909026,3103788423356538663,17519002697609781773,8156918552812720685,3544900530692432402,3477909211358234305,1309970394640073472,29039915570]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_73 : List (List Nat) := [[w258,w0,w17,w15,w13,w5,w104],[w311,w258,w0,w13,w5,w104],[w258,w0,w244,w15,w13,w5,w104],[w258,w0,w244,w13,w5,w104],[w0,w419,w15,w13,w5,w104],[w181,w0,w15,w13,w5,w104],[w0,w15,w13,w420,w5,w104],[w217,w0,w15,w13,w1,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_73 : LevelN true s7_T 6 s7_d_6_73 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 118 [80153572262333551,15907219873386513200,14716598938246042427,300465140593799953,2613250178438029376,3535895667899900539,3753676171665418018,3612500369016832788,1309196219154957500,7568809851]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_74 : List (List Nat) := [[w218,w0,w15,w13,w1,w5,w104],[w0,w15,w1,w45,w104],[w0,w15,w13,w220,w1,w5,w104],[w0,w15,w13,w220,w5,w104],[w221,w0,w15,w13,w1,w5,w104],[w421,w48,w0,w15,w13,w5,w104],[w422,w48,w0,w15,w13,w5,w104],[w411,w48,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_74 : LevelN true s7_T 6 s7_d_6_74 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 107 [2742591167771910779,4768733813178078962,16095005464339476960,17573136103257687937,2512729596063031341,2820061705541902086,17429091283924165343,2512780216361787949,3544741311458009111,289393939730341363,3313154416208643680,8897725465417059202,3079656064622129442,2]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_75 : List (List Nat) := [[w423,w48,w0,w15,w13,w5,w104],[w0,w15,w13,w424,w5,w104],[w0,w15,w425,w13,w5,w104],[w0,w426,w15,w13,w5,w104],[w0,w17,w15,w92,w104],[w0,w15,w92,w118,w104],[w0,w15,w427,w13,w5,w104],[w428,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_75 : LevelN true s7_T 6 s7_d_6_75 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 199 [4702346327280058803,1302420339703169569,288303094815991570,3706868492847554662,7379922340559194292,2512846084486987915,3341424767876083198,16100683067517368143,16081798671953163313,16099275802715029554,17452257161285335810,16081796966714979117,17352897293365226498,4840792484823895527,2158831398572471053,16082354897175970807,3311890510732196610,8895398727823078259,1238602064897122320,7351000811416061874,124981552]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_76 : List (List Nat) := [[w0,w429,w15,w13,w5,w104],[w0,w17,w15,w155,w13,w5,w104],[w156,w0,w17,w15,w13,w5,w104],[w0,w17,w15,w13,w5,w104,w224],[w173,w0,w17,w15,w13,w5,w104],[w173,w0,w15,w13,w5,w104],[w61,w0,w430,w15,w13,w5,w104],[w61,w431,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_76 : LevelN true s7_T 6 s7_d_6_76 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 99 [5202465857544585473,7812631768064197632,10605397387180186223,1205763905360114399,3311060399767203692,1382027939917290482,16099309578877795521,288300817930719794,1007895247095804006,16085950852929209250,11538690646170874674,2]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_77 : List (List Nat) := [[w61,w0,w15,w13,w5,w104,w432],[w61,w0,w15,w303,w13,w5,w104],[w0,w15,w303,w13,w5,w104],[w0,w15,w13,w5,w118,w347,w104],[w0,w15,w13,w5,w118,w348,w104],[w0,w15,w13,w5,w348,w104],[w164,w0,w15,w13,w5,w118,w104],[w164,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_77 : LevelN true s7_T 6 s7_d_6_77 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 108 [17523912016287261458,6935547970242816029,792988874026721798,3613877123316637475,7349893309436805186,4841782011626468128,627806572083150987,12934865556589252864,3312600605821422280,9145203]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_78 : List (List Nat) := [[w0,w433,w15,w13,w5,w104],[w434,w0,w15,w13,w5,w104],[w435,w0,w15,w13,w320,w5,w104],[w436,w311,w0,w15,w13,w5,w104],[w437,w0,w15,w13,w5,w104],[w438,w0,w15,w13,w5,w104],[w439,w0,w15,w322,w13,w5,w104],[w0,w244,w15,w350,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_78 : LevelN true s7_T 6 s7_d_6_78 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 115 [8410228711307588731,1373932576036635319,1298831370606508868,9802860574176670257,314251261138884538,13248313781496733760,7351000775909597565,13481326619346014496,21325225517593311]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_79 : List (List Nat) := [[w0,w244,w15,w13,w351,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_79 : LevelN true s7_T 6 s7_d_6_79 := levelStep_fast (nl := 493) (nx := s7_x_5) (decHints s7_P 24 [12415874244430454717,13835175481556598880,705338]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_6 : List (List Nat) := ((((((s7_d_6_0 ++ s7_d_6_1) ++ (s7_d_6_2 ++ (s7_d_6_3 ++ s7_d_6_4))) ++ ((s7_d_6_5 ++ s7_d_6_6) ++ (s7_d_6_7 ++ (s7_d_6_8 ++ s7_d_6_9)))) ++ (((s7_d_6_10 ++ s7_d_6_11) ++ (s7_d_6_12 ++ (s7_d_6_13 ++ s7_d_6_14))) ++ ((s7_d_6_15 ++ s7_d_6_16) ++ (s7_d_6_17 ++ (s7_d_6_18 ++ s7_d_6_19))))) ++ ((((s7_d_6_20 ++ s7_d_6_21) ++ (s7_d_6_22 ++ (s7_d_6_23 ++ s7_d_6_24))) ++ ((s7_d_6_25 ++ s7_d_6_26) ++ (s7_d_6_27 ++ (s7_d_6_28 ++ s7_d_6_29)))) ++ (((s7_d_6_30 ++ s7_d_6_31) ++ (s7_d_6_32 ++ (s7_d_6_33 ++ s7_d_6_34))) ++ ((s7_d_6_35 ++ s7_d_6_36) ++ (s7_d_6_37 ++ (s7_d_6_38 ++ s7_d_6_39)))))) ++ (((((s7_d_6_40 ++ s7_d_6_41) ++ (s7_d_6_42 ++ (s7_d_6_43 ++ s7_d_6_44))) ++ ((s7_d_6_45 ++ s7_d_6_46) ++ (s7_d_6_47 ++ (s7_d_6_48 ++ s7_d_6_49)))) ++ (((s7_d_6_50 ++ s7_d_6_51) ++ (s7_d_6_52 ++ (s7_d_6_53 ++ s7_d_6_54))) ++ ((s7_d_6_55 ++ s7_d_6_56) ++ (s7_d_6_57 ++ (s7_d_6_58 ++ s7_d_6_59))))) ++ ((((s7_d_6_60 ++ s7_d_6_61) ++ (s7_d_6_62 ++ (s7_d_6_63 ++ s7_d_6_64))) ++ ((s7_d_6_65 ++ s7_d_6_66) ++ (s7_d_6_67 ++ (s7_d_6_68 ++ s7_d_6_69)))) ++ (((s7_d_6_70 ++ s7_d_6_71) ++ (s7_d_6_72 ++ (s7_d_6_73 ++ s7_d_6_74))) ++ ((s7_d_6_75 ++ s7_d_6_76) ++ (s7_d_6_77 ++ (s7_d_6_78 ++ s7_d_6_79)))))))
set_option maxRecDepth 16384 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_6_0 s7_l_6_1) (LevelN_append s7_l_6_2 (LevelN_append s7_l_6_3 s7_l_6_4))) (LevelN_append (LevelN_append s7_l_6_5 s7_l_6_6) (LevelN_append s7_l_6_7 (LevelN_append s7_l_6_8 s7_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s7_l_6_10 s7_l_6_11) (LevelN_append s7_l_6_12 (LevelN_append s7_l_6_13 s7_l_6_14))) (LevelN_append (LevelN_append s7_l_6_15 s7_l_6_16) (LevelN_append s7_l_6_17 (LevelN_append s7_l_6_18 s7_l_6_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_6_20 s7_l_6_21) (LevelN_append s7_l_6_22 (LevelN_append s7_l_6_23 s7_l_6_24))) (LevelN_append (LevelN_append s7_l_6_25 s7_l_6_26) (LevelN_append s7_l_6_27 (LevelN_append s7_l_6_28 s7_l_6_29)))) (LevelN_append (LevelN_append (LevelN_append s7_l_6_30 s7_l_6_31) (LevelN_append s7_l_6_32 (LevelN_append s7_l_6_33 s7_l_6_34))) (LevelN_append (LevelN_append s7_l_6_35 s7_l_6_36) (LevelN_append s7_l_6_37 (LevelN_append s7_l_6_38 s7_l_6_39)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_6_40 s7_l_6_41) (LevelN_append s7_l_6_42 (LevelN_append s7_l_6_43 s7_l_6_44))) (LevelN_append (LevelN_append s7_l_6_45 s7_l_6_46) (LevelN_append s7_l_6_47 (LevelN_append s7_l_6_48 s7_l_6_49)))) (LevelN_append (LevelN_append (LevelN_append s7_l_6_50 s7_l_6_51) (LevelN_append s7_l_6_52 (LevelN_append s7_l_6_53 s7_l_6_54))) (LevelN_append (LevelN_append s7_l_6_55 s7_l_6_56) (LevelN_append s7_l_6_57 (LevelN_append s7_l_6_58 s7_l_6_59))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_6_60 s7_l_6_61) (LevelN_append s7_l_6_62 (LevelN_append s7_l_6_63 s7_l_6_64))) (LevelN_append (LevelN_append s7_l_6_65 s7_l_6_66) (LevelN_append s7_l_6_67 (LevelN_append s7_l_6_68 s7_l_6_69)))) (LevelN_append (LevelN_append (LevelN_append s7_l_6_70 s7_l_6_71) (LevelN_append s7_l_6_72 (LevelN_append s7_l_6_73 s7_l_6_74))) (LevelN_append (LevelN_append s7_l_6_75 s7_l_6_76) (LevelN_append s7_l_6_77 (LevelN_append s7_l_6_78 s7_l_6_79)))))))
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 633 = s7_d_6.length := by decide +kernel
def s7_d_7_0 : List (List Nat) := [[w119,w0,w15,w13,w5,w104],[w52,w15,w93,w13,w5,w104],[w52,w0,w33,w15,w13,w5,w104],[w52,w0,w15,w13,w31,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_0 : LevelN true s7_T 7 s7_d_7_0 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 239 [4805517429361939829,5900090489977592842,6634560507478495509,14567924522680406433,3144280185064760773,15201152141387475473,5859487770427596335,3323961262192075233,2671145804742600744,2671009586183540517,4934537885512910770,6936804566066539339,12759533061710695174,2052249771058101015,17422095710436531835,8899381933477924141,14101896652023557406,4292972477071491313,13262835074493135650,16268041862154531271,12811139012030705136,114963]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_1 : List (List Nat) := [[w22,w52,w0,w15,w13,w5,w104],[w110,w52,w0,w15,w13,w5,w104],[w52,w0,w15,w92,w13,w5,w104],[w52,w0,w15,w13,w5,w45,w104],[w238,w52,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_1 : LevelN true s7_T 7 s7_d_7_1 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 290 [15060325695749817878,12808731119055814518,10209960413872898503,13143312435071274424,17129596986330918925,8893884807779897792,12810402808925790059,7744810036520997095,7711957239982680866,15194999436224438830,13529418801077475254,1707199574315386802,6610165363533694075,17849871696073112667,1115692850409353616,8893795747782976762,17422100149856574478,1012022508772031424,7380560066514000970,4505528538497478,17344218732866509835,2021565453617007392,1437142804187606381,13236327552811736187,12970653329234399415,12810402807315173447,16247606132882256327,459442457063539377,13173529951311307489,17940711]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_2 : List (List Nat) := [[w119,w15,w93,w13,w5,w104],[w15,w93,w13,w5,w104,w138],[w148,w15,w93,w13,w5,w104],[w0,w33,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_2 : LevelN true s7_T 7 s7_d_7_2 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 236 [2186365094239290341,5940796025817158951,3418006680556962530,3310799398429160053,3442141073604171854,16095352649087331828,6129778299269084898,17687146969598875167,6129804767308091892,6837272452572055029,1518088082330572049,17329663504068989269,1230979482854183250,16079527368558245679,6858410689362260722,17500835591855621109,2446995217328562040,18171939788227191541,1518088082479570741,3442142282288247319,9213272124685229607,4463368497950077474,4612854314689618448,17632196719707031136,14426633]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_3 : List (List Nat) := [[w0,w15,w93,w13,w31,w5,w104],[w22,w0,w15,w93,w13,w5,w104],[w110,w0,w15,w93,w13,w5,w104],[w0,w116,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_3 : LevelN true s7_T 7 s7_d_7_3 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 243 [17809223395169149499,2594108863642951490,2334558138353582660,13484385448413521913,13484481238004841250,12816260618665273215,13527453201372924859,9640105478731973154,485019573716974927,18282509331318857824,4766235741268353833,15862276160474849345,2460863170241178546,17490641895172469291,2334557855426028282,15863717941806888095,6131547491647348514,4548168465808037141,15914800979727494676,279217638789423803,1953238568330608114,1954342606992513868,13589]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_4 : List (List Nat) := [[w258,w0,w15,w93,w13,w5,w104],[w0,w15,w53,w93,w13,w5,w104],[w6,w0,w15,w93,w13,w5,w104],[w0,w15,w115,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_4 : LevelN true s7_T 7 s7_d_7_4 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 229 [2473080795038905633,5913812538119433765,2171052927465100626,8237402112760361676,6050347654365778466,13487649910394327586,12988987304440623378,17632199056739673707,12767073671480877755,1286941164749062379,9885252595634178168,12855010250209321512,2565360431772153979,3418765481062372626,2166887975057053011,12879093310092027967,17841407887641791947,8297061326794232125,46150183288697426]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_5 : List (List Nat) := [[w0,w15,w115,w93,w13,w5],[w0,w15,w115,w13,w5,w104],[w0,w15,w115,w13,w5],[w240,w0,w15,w93,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_5 : LevelN true s7_T 7 s7_d_7_5 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 277 [2446993190056636245,4577193399995003367,16512492143694193960,1432006152668487457,16079864559082016255,11495202838729403411,3409599955189311272,6003605133164106003,17651103724244914513,17429305849240810833,16083251736925411655,4125074148460277779,3474023743231111316,5859611871379152727,5859537424028417523,8500253303248361459,8463800222134262399,16098105320307030815,6934967298690382851,16125694127483254111,10537851536076569123,4594793670229491103,5845976955436023293,1247867775305774933,5859501223930450197,8267467795254354193,8264454928489070066,143915536783864]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_6 : List (List Nat) := [[w240,w0,w15,w13,w5],[w440,w0,w15,w13,w5,w104],[w0,w15,w93,w92,w13,w5,w104],[w0,w15,w93,w13,w5,w45,w104],[w238,w0,w15,w93,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_6 : LevelN true s7_T 7 s7_d_7_6 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 297 [5859553999884210913,10516080301515559249,4464478863866266591,792527024562544496,4760609874222381919,8287575916671009282,3540200345350291957,3617096258748223825,14056072060797657617,3388380475569152555,13478695509682327083,2738228156401198146,11482809917155254374,18136800477822262831,2373605686349275857,2265797829894020875,4549441269499937528,16121527338818993087,13482352755431456960,4574445562731966143,3508035708369256251,16569342175738985394,298396603129117457,1237278381775791106,1395854141311492539,460035674725424673,13483262021719637810,56507]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_7 : List (List Nat) := [[w0,w15,w93,w359,w13,w5,w104],[w229,w0,w15,w93,w13,w5,w104],[w0,w15,w93,w13,w5,w104],[w75,w119,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_7 : LevelN true s7_T 7 s7_d_7_7 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 260 [5931829107186409761,4463673208805925141,17519114717841605331,3148821124084736389,15885845230775026363,15883689969237905884,18389287841120595398,13527424785267688509,13913127157686006097,4197080388730247677,12807072803699628415,1995505127784780059,2441321881810361362,162728911384525598,8431422150111085058,3148669598691344885,17680500036983657147,5859501017769324330,9403374326974058833,9359133003922686943,1236290183353160322,332117]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_8 : List (List Nat) := [[w75,w0,w33,w15,w13,w5,w104],[w75,w0,w15,w13,w31,w5,w104],[w22,w75,w0,w15,w13,w5,w104],[w75,w110,w0,w15,w13,w5,w104],[w75,w0,w15,w92,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_8 : LevelN true s7_T 7 s7_d_7_8 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 280 [6935547972506757042,5413926472528474630,2452477450054317234,3324977117187141903,4702919095859944488,12828046434322415652,2571873288421779747,2572162721972990895,18162445699117871375,17399676399788299186,2139810379555999504,459472744577685633,1142748332201053619,72097456200938017,4755803689660335136,16100956573360219652,2382166906490724560,2172624747670694673,17448142472690971176,4908923749595685196,2502916939348076064,2408911004824441532,2328098167097205007,223087672354]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_9 : List (List Nat) := [[w75,w0,w15,w13,w5,w45,w104],[w238,w75,w0,w15,w13,w5,w104],[w119,w0,w15,w13,w249,w5,w104],[w119,w0,w106,w15,w13,w5,w104],[w253,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_9 : LevelN true s7_T 7 s7_d_7_9 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 269 [459437551053904907,17780404847200899249,2260540979187594108,17443833512487596299,1013576019196453427,1441437839866792737,12889596038714818820,1153315546448544279,13506595514893800014,4675492922084760635,17561570777516018336,11695692717716765431,5705678849965207973,4807512349581943059,17828478131186135732,10316465207298322694,11724489284863631731,6142332323118387499,1105447151769168732,7134626512074117399,1519143629605765987,5735748578275824915,1240833915446705652,221014005784975091]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_10 : List (List Nat) := [[w119,w0,w255,w15,w13,w5,w104],[w0,w255,w15,w13,w5,w104],[w119,w152,w15,w13,w5,w104],[w119,w153,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_10 : LevelN true s7_T 7 s7_d_7_10 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 257 [16083322318888296791,5860679899793289811,11724366364932141431,1537123278724571834,1519143629601445201,6148290992124531987,244147670569126211,13059867927522243955,17532815093292850995,12633460290734338870,4104794626980130649,1257970211188129271,5859558144494096721,4463946710998143313,17466049066494619446,17676933580307292074,1249858707516780390,1257930711874474325,5842704807811702385,17676933192698106229,4465125199703682950,6657410513722662806,7196654319272523025,21765624159]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_11 : List (List Nat) := [[w119,w0,w33,w15,w13,w5,w104],[w119,w0,w15,w13,w31,w5,w104],[w22,w119,w0,w15,w13,w5,w104],[w110,w119,w0,w15,w13,w5,w104],[w119,w0,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_11 : LevelN true s7_T 7 s7_d_7_11 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 295 [12988663487596342050,6936716605096150964,3130418407421742854,16281158223886887703,13596187084705675375,4463369259063419570,14976433179772800807,17582125254017663676,12950389212900417293,17518846012397075347,17431760888267493306,2160226469114718940,458357883602336256,14251489017794532869,1217593381123433749,28954254810496497,13669269968148388870,14598130874071964477,2157987032569224693,16337417957620584256,3347264212905932224,4967582556360259250,5112266341070367595,12262113479325038415,9502361204002912399,13026065017602404849,1519175095010247089,6131488118008657231,1249000083359735573,6804839830899108395,17815664479456263535,15134997]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_12 : List (List Nat) := [[w258,w119,w0,w15,w13,w5,w104],[w119,w0,w15,w92,w13,w5,w104],[w119,w0,w15,w13,w5,w45,w104],[w238,w119,w0,w15,w13,w5,w104],[w119,w0,w15,w359,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_12 : LevelN true s7_T 7 s7_d_7_12 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 313 [11723170499857031441,1307705229786784442,1242082262981069857,4463278117734191635,13988551969908973399,16081140537155041211,288305429483322369,3153486602250416230,8010587284295848636,3110716305178330358,2157526286798118058,6677164975845944304,6629309929012051743,755039077507907652,3607910659383034016,2260538671716567819,18040396089591789338,1287935215103783197,12295585369302159269,4806643822767319851,12766474633103491232,3031251994195667874,7351073815467948818,12281132505571201328,1307674059168139819,2157989558363630459,21097721900480401,1302403616807862960,18019428961291539730,14029014920669645117,12759460542245741237,2]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_13 : List (List Nat) := [[w229,w119,w0,w15,w13,w5,w104],[w0,w15,w3,w13,w5,w104],[w441,w0,w15,w13,w5,w104],[w0,w11,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_13 : LevelN true s7_T 7 s7_d_7_13 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 189 [15068477081943565766,17708536714762151366,13448514382528831773,6919237517161701650,1373932162300405184,6655450491622071151,95139989835291162,16604281311294776405,6125711358202876241,2185954350256693729,1537381425651769441,2167885434499192094,13002256741257271264,6775512495688022804,16159724986502002507,17387013570105056757,2440808115543718205,2779918084912308]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_14 : List (List Nat) := [[w107,w0,w15,w13,w5,w104],[w0,w116,w15,w13,w44,w5,w104],[w258,w0,w15,w13,w44,w5,w104],[w0,w15,w13,w376,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_14 : LevelN true s7_T 7 s7_d_7_14 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 210 [3315808217094833938,17375286906525474308,8585873759005536797,2440808093390910944,6147828357787708201,293109026485113265,10377138084703744832,16126423133637959451,10454422767317136417,12834681810821782289,919879007144841649,920460418930198784,459580596042661920,14002287117239194041,1426572133522544940,3536540744612401457,13777039373953474052,9961397372255870456,17518446343066592223,16158915738773598749,191]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_15 : List (List Nat) := [[w0,w15,w69,w13,w5,w104],[w0,w442,w15,w13,w5,w104],[w0,w15,w381,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_15 : LevelN true s7_T 7 s7_d_7_15 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 136 [16597173453464867345,7234224752077184533,2167726955764670560,5842668542165116498,3315808219076363537,6169374388775116292,4284936604862141713,16407147935091990561,16439179864292355649,3593629639155540069,7342233252109988131,30]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_16 : List (List Nat) := [[w18,w0,w15,w13,w5,w104],[w0,w388,w15,w13,w5,w104],[w108,w0,w116,w15,w13,w5,w104],[w258,w108,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_16 : LevelN true s7_T 7 s7_d_7_16 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 203 [16159443333391221211,12791685154388435010,538313041662310429,8295058632240257886,1599083880275545528,2158157797368136981,12984404633133734739,2296909340875636213,1999038931465789232,3593787968906867739,17640216969515125836,12912296291943271676,1419723725226462257,12761817424300547573,2459077563914458449,17450940440529609233,162429912513436221,3225223985184915968,1302403601174499614,74018]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_17 : List (List Nat) := [[w0,w15,w245,w13,w5,w104],[w161,w0,w15,w13,w5,w104],[w152,w0,w33,w15,w13,w5,w104],[w152,w0,w15,w13,w31,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_17 : LevelN true s7_T 7 s7_d_7_17 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 289 [5932667209436439825,1519140331085321489,17665413648243315025,144751059344421661,17706452800673810498,2892330367523557825,17501302960533099793,14645125601190745117,4463255513303621104,5826318670579496635,5859553741112679957,4746605019860652369,16950977534291099126,5891798427343238111,18032940210218946837,1248923527426323485,4746615110118585525,2157827528147950876,459442328214746196,5467920484344630603,17536221303557336094,1404065296743126045,5421196862030004017,7214188440246128477,10376575205731549188,4295466912387817260,16081293321169539871,15051807032796754513,17357657045267616453,14034432357864557629,3372289408818]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_18 : List (List Nat) := [[w22,w152,w0,w15,w13,w5,w104],[w110,w152,w0,w15,w13,w5,w104],[w152,w0,w116,w15,w13,w5],[w152,w0,w15,w92,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_18 : LevelN true s7_T 7 s7_d_7_18 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 261 [1240238555309225494,3690087656483656561,465029593243136785,12671778052542705760,18281016137203203514,5211191896063427480,10745016265066533981,3196813754802199901,4464013983616281651,5206687983149476669,5113477659147764736,17492213908182474347,6131287872794225591,6130864862641911089,1375028442598158815,6130864863483745555,1230911054424665937,18122371908302508947,15356699495223237693,10672952961903474995,1351613279978112065,11293908975999009836,6583062177884041148,3172255969956539580,13606814806855920733,12174122806999264275,2462266051]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_19 : List (List Nat) := [[w152,w0,w15,w13,w5,w45,w104],[w238,w152,w0,w15,w13,w5,w104],[w0,w33,w15,w13,w5,w104,w138],[w0,w15,w13,w31,w5,w104,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_19 : LevelN true s7_T 7 s7_d_7_19 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 254 [237074357289955507,1373601624630772480,12912490692885876739,3184942896926258928,2158125141889661327,3657831709061198662,293913833836065585,14063670578825663489,12978794841850981426,17370672248273240084,3680341145717694808,14635768038252679980,12739756151829478479,16072445246507241964,16090177368068239587,14646059054733672931,13767165106127626059,432416254501997348,4256114108135685814,922033930940692795,16195572271784333003,13838440171223172017,7052370988037435584,2158262988360102094,432358762943090934,245686]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_20 : List (List Nat) := [[w22,w0,w15,w13,w5,w104,w138],[w110,w0,w15,w13,w5,w104,w138],[w0,w171,w15,w13,w5,w104],[w396,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_20 : LevelN true s7_T 7 s7_d_7_20 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 269 [12736392067288627921,7904117421922894028,16130677124110145197,3692305026381052387,13269607746984979724,5575561917682789773,15054602047595442651,13027584073603796154,18222654171335704860,16126206553520761681,14676429307102673635,6919411667712633803,8140484290743626592,1537159171644151057,1519139506431005973,140701233718677265,17572781742401090015,6125726584032845664,4466552542124659169,17718250886145363902,16091890736942753565,6862918973191420529,16236133139487215893,9666554542843503650,5860613722998707488,2893595891448500513,1236288064811310613,332117]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_21 : List (List Nat) := [[w0,w15,w92,w13,w5,w104,w138],[w0,w15,w13,w5,w45,w104,w138],[w238,w0,w15,w13,w5,w104,w138],[w0,w15,w285,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_21 : LevelN true s7_T 7 s7_d_7_21 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 269 [14635768038253379679,8205500640412982204,12469355537721925118,921862101086663135,584893717401422795,17707225833204829364,17055837533797816349,15042035966817288384,17707791640629873674,3509160676804332417,14087786354938022963,17343562066876559552,14749994524584171293,819761557448704224,73607763884509969,12817538156357226763,2166425951390183628,1233705939949913108,2049665239767256142,1157710994639604513,2383830414975393888,5626426476876615957,17904093244407946738,7707066672095625021,595040309488996625,1518018098521860194,6129724726565610789,1297]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_22 : List (List Nat) := [[w0,w114,w15,w13,w5,w104],[w148,w0,w33,w15,w13,w5,w104],[w148,w0,w15,w13,w31,w5,w104],[w148,w22,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_22 : LevelN true s7_T 7 s7_d_7_22 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 276 [17658928947443750161,5859553999884456227,2158534967969272081,17642884458200559800,14419952337956122701,16092801920369970678,5616149126457458305,351062096744669088,1809876424597720567,17662578704279864543,16098431283564071197,1573081255905419012,12820366679534684996,5415158397353112654,6935548889852183007,1770442330852772614,18152653624633635307,13744627148949102315,10511202595638431231,5614664687610293947,1131539430597964489,72333707574524672,4253193383725478832,4292970561739513612,1075229925899630907,17272344638966895071,12727699277367823856,12763114594721054655,5553679270957245983,1809875912753571025,8417700334748590086,13816956884824072671,18280410937649250238,16090793286258908034,21759177743381665]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_23 : List (List Nat) := [[w148,w110,w0,w15,w13,w5,w104],[w148,w0,w116,w15,w13,w5],[w148,w0,w15,w92,w13,w5,w104],[w148,w0,w15,w13,w5,w45,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_23 : LevelN true s7_T 7 s7_d_7_23 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 272 [2211665569075606593,2157905280336872683,4868918039853576824,13164133879490019435,5552634857808377628,17779843069435968491,18356305835113513549,13030805577229128013,5880045188253400766,5859553999884457647,1537165229873044981,1519143629603554293,2657082127499255569,7083587327648996855,18199573319928160735,16107719994353117469,1318980468477916436,17488004135615771103,10511157830287602253,16939078198755017748,310378942597189297,12897383200664741453,12820363518438764988,6565683888268883390,17645032691025228255,2215699213056674589,1075088304832951729,13367210408210725883,12755988822640631280,2161640616138640144,12757308769886210955,18425586032726182704,2160234546840967965,13742648363506666267,1995621352465961199,725259]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_24 : List (List Nat) := [[w148,w238,w0,w15,w13,w5,w104],[w153,w0,w33,w15,w13,w5,w104],[w153,w0,w15,w13,w31,w5,w104],[w22,w153,w0,w15,w13,w5,w104],[w110,w153,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_24 : LevelN true s7_T 7 s7_d_7_24 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 294 [2382760513382650945,1613995383596850673,17203678832326074624,17004235478802501808,18090655218720001531,10174068151382919953,288305908110279703,8019658691753324646,15693031331476923576,3809935940201340728,17813107861275905334,4674610577591302941,11255621659457555615,10405005758881267735,4258647798879042348,16847880304830551964,3809779875421210832,3536341776991493177,1401027635224589878,3679778689699822019,3487481560355275693,2158125662996987315,1264741029497402156,10199940178927735828,11255512025509174289,5094174053643268371,8428123686357566464,17999538470725164651,461936391181]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_25 : List (List Nat) := [[w153,w0,w15,w92,w13,w5,w104],[w153,w0,w15,w13,w5,w45,w104],[w238,w153,w0,w15,w13,w5,w104],[w0,w15,w83,w13,w5,w104],[w0,w15,w13,w141,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_25 : LevelN true s7_T 7 s7_d_7_25 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 258 [13926321652707085147,7351000784931767065,14538025888102140864,16085764927662048699,17585986765005112513,17553924249937026067,4162289356517432349,18211259152570819,3530874890644121092,12912014958181528369,13970056364611836976,7790650784112046903,1171291119243467827,11257243277475201344,4612831792189356483,15691070683860764256,8155861779230177736,9880319132470535198,2189281681510592631,16477578073483100639,8177342713825222757,17473932408777492337,15284638681018445576,17603640617389129055,15861097372911424589,4670760562487902687,8155711022]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_26 : List (List Nat) := [[w113,w0,w15,w5,w104],[w165,w0,w15,w13,w5,w104],[w0,w33,w15,w31,w5,w104],[w0,w33,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_26 : LevelN true s7_T 7 s7_d_7_26 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 185 [16126279732011662820,8511238429669722352,2157752928192598495,15122873272570601245,7140975316923784708,16159724980147663261,15230626037721725400,16207080616179932665,15479398791506632179,17430300564396046809,13326924657980285568,306320619991699935,16452861033023886559,15122839077417930230,13627311931002052393,16090037767221746400,17635763950247083217,17766552030976933149,361471908492066774,1967030816555074580,5616468963612291916,17603994026557883300,4953959719459138379,1953327615337063940,3799139707302476]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_27 : List (List Nat) := [[w0,w33,w15,w13,w5,w104,w202],[w193,w0,w33,w15,w13,w5,w104],[w258,w0,w33,w15,w13,w5,w104],[w363,w0,w15,w13,w5,w104],[w0,w116,w15,w13,w31,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_27 : LevelN true s7_T 7 s7_d_7_27 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 256 [12836070236468942001,2160724233911656228,5409152202264355564,9431183231368355618,1289351842460861444,14174036047033289540,7398293006689782596,13022916208479962294,18166952182656055988,1926058794648578987,12474390790200339217,17486539792359034539,2480953370562682397,13969907392689750020,945178945182966298,5630362845269969954,4270173813183906379,12770932414019929089,12626817075655866131,1025454150730113139,2158266253085466119,16275897873249984670,16073823832424551355,308931562620033249,7353782114922528795,1966962649016955424,5616236920521304466,1238982349336720246,3]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_28 : List (List Nat) := [[w0,w15,w13,w31,w5,w104,w202],[w193,w0,w15,w13,w31,w5,w104],[w258,w0,w15,w13,w31,w5,w104],[w0,w15,w359,w31,w5,w104],[w0,w15,w56,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_28 : LevelN true s7_T 7 s7_d_7_28 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 250 [12835524878684893473,2899800625626865443,16140091962454852530,17560137418814925668,4616262469577428765,2178379607013597249,12949049251799450041,39237600109600248,13461786013401133346,12819699897421445306,16072938010117728435,17428693823952304113,4774976689897880360,12828046434322481172,13990834843565363729,3612578355656573484,1304902457975566815,10799665225970891557,2181278096165518139,16430328001955271136,3315051774731034114,16500922890847911695,18258119783565256193,5616021998810429725,3395149940170057285,16071065167348560351,106982897]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_29 : List (List Nat) := [[w100,w0,w15,w13,w104],[w0,w15,w13,w142,w5,w104],[w0,w96,w15,w13,w5,w104],[w0,w15,w13,w366,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_29 : LevelN true s7_T 7 s7_d_7_29 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 167 [16139790521238617568,16581678035520847873,2157752107853193695,17428788849570603006,1161352234948828682,8292173576546628064,1881928172602077664,3547517031736876547,17526689364903665156,6962530114424848157,2195476744423864166,6970191614663959007,16100419659385299044,206987906528673794,134864849085193089,2440231929762684418,3310955232389963271,16082882388217184816,18055092785456130,12574784]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_30 : List (List Nat) := [[w22,w37,w0,w15,w13,w104],[w22,w0,w116,w15,w13,w5,w104],[w22,w0,w15,w13,w5,w104,w202],[w193,w22,w0,w15,w13,w5,w104],[w22,w258,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_30 : LevelN true s7_T 7 s7_d_7_30 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 256 [16604210965883252832,6987300066466156018,17821270520474230562,17428979065093742396,17374327093272404013,438541338927108141,5845167378952991491,17546074673547965233,13777531804281704493,15312006697888821,15560837776842551779,3201921887468632083,15849660193430428450,13847998051008916984,441972030003028733,61755276056879110,15808534014038032385,988090057282469888,13454706960018118784,15829045558951721144,3313181193142170847,16083388549952670576,2467060878147065057,9501254921412088114,3689049746827141126,8760]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_31 : List (List Nat) := [[w0,w58,w15,w13,w5,w104],[w0,w15,w143,w13,w5,w104],[w110,w0,w116,w15,w13,w5,w104],[w110,w0,w15,w13,w5,w104,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_31 : LevelN true s7_T 7 s7_d_7_31 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 211 [7198002146843718724,507238693881116478,207007452370429015,3310680218816049534,16599775726336175088,8480627261944102849,18204989999806886396,2289617873538244604,4593973848113012835,720017586108109535,3543757592867122673,3581703939855610335,16087189881533575603,17803537929233888530,13256503811168502061,16070045007804408287,1966984548034019988,15560617770390353119,16290200533998718028,5617873371580584578,7710729995974616232,13920048565229530610,4775700340247278306,46961273086016]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_32 : List (List Nat) := [[w193,w110,w0,w15,w13,w5,w104],[w110,w258,w0,w15,w13,w5,w104],[w229,w37,w0,w15,w13,w104],[w0,w116,w15,w124,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_32 : LevelN true s7_T 7 s7_d_7_32 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 208 [4954776243273706347,13143381696960266347,13311146998440796166,16623097080310317290,2480264071953955504,145281132842953835,16290084098981102612,9574426398893589042,10170942874640171,2359645145514656800,6944684001087482702,98523723825733486,13970422229333179392,18433173982252237295,8310638104606204205,2158795644481151477,5899492771595761107,3310956318010856796,2512930861505240834,2462900088554999283,5842669834310816991,13024886987275034385,5886753722233631537,849]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_33 : List (List Nat) := [[w0,w15,w124,w13,w5,w104],[w116,w15,w124,w13,w5,w104],[w15,w124,w13,w5,w104],[w126,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_33 : LevelN true s7_T 7 s7_d_7_33 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 265 [1681275691700680017,5860616144323680085,17429262961450284369,16075684609825688861,3311101061419103250,8103230346990247808,2258362207873037424,3311872918578073884,5842605013760925554,3312839726961938709,17564652045415084962,12839185544444586573,2512958211894169075,15933160824138509822,16083310079768715161,3311083953986690692,16078745644548939730,3687871651383556772,10607158956707143509,15122900051093763411,7002519648134372862,17943149358446236895,16297952372798257229,11880338264172147423,6172172704216702847,10605405594908860895,6571560252091282143,3311646236819017205,5859588788608521667,2167657836600971601,5617082946865540595,17540198879867042187,11190868874859084621,16112187447002279411,1194825213532829458,3621702328122544405,210775380883]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_34 : List (List Nat) := [[w126,w15,w13,w5,w104],[w253,w0,w116,w15,w13,w5,w104],[w0,w296,w116,w15,w13,w5,w104],[w0,w116,w15,w13,w201,w5,w104],[w204,w0,w116,w15,w13,w5,w104],[w297,w0,w116,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_34 : LevelN true s7_T 7 s7_d_7_34 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 295 [17429301442599014737,16084691817670315549,3311664012446267410,3759930718656192416,6824324888014373599,16236371612781335825,3824241346554829619,6044837384721486615,1676147435478389521,13340470444061307731,3731828171770879796,3801931223711145776,3802409396521328435,4818600065250905587,3624432480862618428,11686270464572338979,3310456999093598523,16076505665708620244,1946710952615361602,1968550095818100763,1963069820701111489,373221642383712027,3310518319650509595,18213928191105512229,5616520126698609741,15830766162434454487,12411535603101019635,6137829282094133686,3690228064843592499,13956938582893302073,17956154196845343572,3312797482646843949,12989414452370577668,2429236520987597617,2075166676162]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_35 : List (List Nat) := [[w258,w0,w116,w15,w13,w5,w104],[w258,w0,w116,w15,w13,w5],[w258,w0,w15,w13,w5,w104],[w0,w116,w15,w13,w5,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_35 : LevelN true s7_T 7 s7_d_7_35 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 227 [1288957694700294993,1393076091821940533,5860610410993730065,6135964136425534034,16083237375371789651,5986460338498696226,6149721719950962466,3612775435963933586,2316014459519570322,6822724969616647200,16270400522295529761,1233615978081558049,1373935510183096853,1519140332070186485,5843793110648558866,18180466833929343313,16093724516513275778,2893595932008340050,1236286832155945714,332114]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_36 : List (List Nat) := [[w0,w116,w15,w92,w13,w5,w104],[w0,w116,w15,w13,w5,w45,w104],[w238,w0,w116,w15,w13,w5,w104],[w0,w116,w15,w359,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_36 : LevelN true s7_T 7 s7_d_7_36 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 284 [3665722486384943036,1653739014327237576,16128830564405161457,13714269299432337585,1947294405013876209,10808669067431658308,7124437522107736166,13092764499787956658,1951485474486563621,12918063103315684851,3311115692732953393,16074212678565038995,14649006854452578,16083198927912846384,8515729857961801314,4063055121930459955,1959976589472443891,3535856888426409459,3477693913291108785,3536226324306926384,16082815162071002609,14655575672698178,1955132212114572336,3688926597410397004,3553680068547834705,4913430492872905043,17519572510955274292,3586237176841741869,3535907507131303135,51452766]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_37 : List (List Nat) := [[w229,w0,w116,w15,w13,w5,w104],[w208,w15,w13,w5,w104],[w304,w15,w13,w5,w104],[w0,w15,w92,w13,w5,w104,w202],[w0,w15,w13,w5,w45,w104,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_37 : LevelN true s7_T 7 s7_d_7_37 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 269 [217921018591056721,16083434187266383667,1246425845439790276,5995753193272987955,3674997108460488209,3682600003284577779,1519143629599609137,9574387954116321054,10830589020844666356,10749517580792955615,16138136885332497681,5842665244875157618,16081814499678819605,3311699194835497953,207066961758445505,17398213849829166588,1571279027998500653,16081160318919710033,7935750321240944226,2619706505331663451,15152129989321953572,4630339998272925183,7088771507375034400,17739099355115885227,3310753216808820235,3509365335789072999,4679189809736962611,13884897500130840640,76754778430763190,11579403]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_38 : List (List Nat) := [[w238,w0,w15,w13,w5,w104,w202],[w0,w116,w15,w13,w5,w104],[w0,w15,w13,w443,w104],[w0,w15,w444,w5,w104],[w193,w258,w0,w15,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_38 : LevelN true s7_T 7 s7_d_7_38 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 219 [1171289812906156513,16214979496750629184,2455043519672692209,1586957022773923794,1256773894880435734,3552233659359646549,122777933643583921,12623649361884367875,1959940276522536030,3581260823742452049,16239528447533200145,4977913440121478753,1521761356482733598,17902617025426351185,1536267287271683373,2513330823421579602,1518299204619348014,9410040464492994085]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_39 : List (List Nat) := [[w193,w0,w15,w92,w13,w5,w104],[w193,w0,w15,w13,w5,w45,w104],[w193,w238,w0,w15,w13,w5,w104],[w258,w0,w306,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_39 : LevelN true s7_T 7 s7_d_7_39 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 234 [12988692881129323611,4948077965912963765,7379922340559194292,6610346488765743243,12370199801809264555,12802426568855817099,16094645783289837754,1057192722181045618,50721699945810827,3208790203960064,17920016435649384625,1011920893855397677,13308280795512482955,12940862566092516856,12758288364821412026,4504991476814010,306526255059964993,12361161885293307489,13454701665903881099,2384850524733250248,3310852571401769553,17644918819618348856,17243707391209328123,2675440758606484191,17514847235056258252,22115629]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_40 : List (List Nat) := [[w0,w306,w15,w13,w5,w104],[w440,w258,w0,w15,w13,w5,w104],[w414,w258,w0,w15,w13,w5,w104],[w258,w0,w15,w13,w336,w5,w104],[w415,w258,w0,w15,w13,w5,w104],[w258,w0,w340,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_40 : LevelN true s7_T 7 s7_d_7_40 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 291 [1519143630612535125,8390739498133165333,1535857723998236784,16109127334021256478,5620022705268848260,5842691875261308695,17907120775638713055,2382774829852201053,1819227965664399637,3617009397266458450,9430273883255223074,3616991556452622633,7719876606285897522,3918769541675348450,3301763246804050482,13853672787870408478,2171240876475097132,13993302844521393697,1353382201171054892,2811898880248176418,5138030082346114850,2747974286827859442,2531184477903135330,2315495782903391010,14295146900396065826,2171054055421463596,3644136548679732259]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_41 : List (List Nat) := [[w258,w0,w15,w92,w13,w5,w104],[w258,w0,w15,w13,w5,w45,w104],[w238,w258,w0,w15,w13,w5,w104],[w258,w0,w15,w359,w13,w5,w104],[w229,w258,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_41 : LevelN true s7_T 7 s7_d_7_41 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 296 [2469136067046419954,4918539020354556639,2306518530331377666,2475746285700641051,2470556392878058690,12901466592763300914,6426059563803607104,1384455422794014723,10583215637383012115,16082980384827188008,2607886696993465490,2390497716630454788,1236381992322409294,2531025629336567873,1235414783119925550,163328054796633121,16290948256954073600,2171322018449337841,1234869356649845025,3823591694825185890,3557266657487299377,5851039186330850783,15312006697849107,4113215692532299059,4883]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_42 : List (List Nat) := [[w0,w15,w13,w294,w5,w104],[w0,w15,w13,w1,w5,w104],[w48,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_42 : LevelN true s7_T 7 s7_d_7_42 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 144 [2194344207616282871,8976482687559971295,14795133046035242798,17824699649042021323,11597297317548910893,8223452931585707810,17662539259881643794,4882429053484560863,7124413560191336494,307379351130922785,17293934583699579615,5345193468117330477,6498120514837602081,16180942148729698081,3310462810122235381,13772822371282919818,8205283771774148167,16158428112519634431,6792210188178173427,480]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_43 : List (List Nat) := [[w233,w0,w15,w13,w5,w104],[w0,w15,w92,w45,w104],[w412,w0,w15,w13,w5,w104],[w0,w17,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_43 : LevelN true s7_T 7 s7_d_7_43 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 195 [445279212773268243,17704374572605955931,18141700369571691053,3593905827324345563,5026544080809746267,17705254747309727774,2288096756220811053,12173757688315839741,5098601973036515807,910535284097691124,8277430495015526174,3310178987489701374,7848135841519296730,1176494883921783,17802923989790622724,16193220709899242285,3310340019211689473,16100846814056013945,1008594394110759602,293260852804538363,12817024765808205662,316624447366503929,7124531882846602752,17632400779933068790,16081797918148811565,3310289622137698402,3061908725825673]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_44 : List (List Nat) := [[w61,w0,w15,w13,w5,w104],[w0,w15,w13,w5,w118,w104],[w0,w15,w13,w445,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_44 : LevelN true s7_T 7 s7_d_7_44 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 155 [1707672891437539090,18084768375652832,16073937176569130482,13897863532427213234,2158878904722513696,13970072714271121222,2414737719069482504,509433475064969696,3976972571854705502,3315699487941377119,3311943286700138502,12889279241320062923,856567701495615,10233304271513559775,16453082452173520900,16100901179660254822,1521761213693718722,2166319580881740881,1990668]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_45 : List (List Nat) := [[w0,w15,w13,w320,w5,w104],[w311,w0,w15,w13,w5,w104],[w0,w446,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_45 : LevelN true s7_T 7 s7_d_7_45 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 136 [2394540930353799739,2178368273235439911,13127423791411914468,16575179890188297138,6926882650635493122,110122884017543966,932771789005521950,9861590285799566414,17645137267562058207,4818715459176156957,5844511889949252489,16239423153222537493,4707772357530623489,711658769408349505]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_46 : List (List Nat) := [[w447,w0,w15,w13,w5,w104],[w0,w15,w448,w5,w104],[w449,w0,w15,w13,w104],[w0,w15,w450,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_46 : LevelN true s7_T 7 s7_d_7_46 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 139 [4818924031905518865,5859769516020803040,152583068318785029,7350407104753960238,4976847462269722128,366231794322133086,1288118644567564574,16581767092573902098,4764268676123991569,5909005650719278686,31872740]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_47 : List (List Nat) := [[w0,w451,w15,w13,w5,w104],[w0,w452,w15,w13,w5,w104],[w0,w15,w322,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_47 : LevelN true s7_T 7 s7_d_7_47 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 139 [1576349279307519249,1528374226397028382,11385977351990228502,1247917545381762662,6642237117192599377,208861330537858679,7282696518778347781,8223518020755192990,7057076734738489106,3441548558260690862,6945782492430172895,11412158822274674734]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_48 : List (List Nat) := [[w0,w244,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_48 : LevelN true s7_T 7 s7_d_7_48 := levelStep_fast (nl := 633) (nx := s7_x_6) (decHints s7_P 52 [13239761257834082635,5430794770090551284,356116375296663582,13018567343482265344,17378815781274471188,13021123541258334688,53492971020561908]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_7 : List (List Nat) := (((((s7_d_7_0 ++ (s7_d_7_1 ++ s7_d_7_2)) ++ (s7_d_7_3 ++ (s7_d_7_4 ++ s7_d_7_5))) ++ ((s7_d_7_6 ++ (s7_d_7_7 ++ s7_d_7_8)) ++ (s7_d_7_9 ++ (s7_d_7_10 ++ s7_d_7_11)))) ++ (((s7_d_7_12 ++ (s7_d_7_13 ++ s7_d_7_14)) ++ (s7_d_7_15 ++ (s7_d_7_16 ++ s7_d_7_17))) ++ ((s7_d_7_18 ++ (s7_d_7_19 ++ s7_d_7_20)) ++ (s7_d_7_21 ++ (s7_d_7_22 ++ s7_d_7_23))))) ++ ((((s7_d_7_24 ++ (s7_d_7_25 ++ s7_d_7_26)) ++ (s7_d_7_27 ++ (s7_d_7_28 ++ s7_d_7_29))) ++ ((s7_d_7_30 ++ (s7_d_7_31 ++ s7_d_7_32)) ++ (s7_d_7_33 ++ (s7_d_7_34 ++ s7_d_7_35)))) ++ (((s7_d_7_36 ++ (s7_d_7_37 ++ s7_d_7_38)) ++ (s7_d_7_39 ++ (s7_d_7_40 ++ s7_d_7_41))) ++ ((s7_d_7_42 ++ (s7_d_7_43 ++ s7_d_7_44)) ++ ((s7_d_7_45 ++ s7_d_7_46) ++ (s7_d_7_47 ++ s7_d_7_48))))))
set_option maxRecDepth 16384 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_7_0 (LevelN_append s7_l_7_1 s7_l_7_2)) (LevelN_append s7_l_7_3 (LevelN_append s7_l_7_4 s7_l_7_5))) (LevelN_append (LevelN_append s7_l_7_6 (LevelN_append s7_l_7_7 s7_l_7_8)) (LevelN_append s7_l_7_9 (LevelN_append s7_l_7_10 s7_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s7_l_7_12 (LevelN_append s7_l_7_13 s7_l_7_14)) (LevelN_append s7_l_7_15 (LevelN_append s7_l_7_16 s7_l_7_17))) (LevelN_append (LevelN_append s7_l_7_18 (LevelN_append s7_l_7_19 s7_l_7_20)) (LevelN_append s7_l_7_21 (LevelN_append s7_l_7_22 s7_l_7_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_7_24 (LevelN_append s7_l_7_25 s7_l_7_26)) (LevelN_append s7_l_7_27 (LevelN_append s7_l_7_28 s7_l_7_29))) (LevelN_append (LevelN_append s7_l_7_30 (LevelN_append s7_l_7_31 s7_l_7_32)) (LevelN_append s7_l_7_33 (LevelN_append s7_l_7_34 s7_l_7_35)))) (LevelN_append (LevelN_append (LevelN_append s7_l_7_36 (LevelN_append s7_l_7_37 s7_l_7_38)) (LevelN_append s7_l_7_39 (LevelN_append s7_l_7_40 s7_l_7_41))) (LevelN_append (LevelN_append s7_l_7_42 (LevelN_append s7_l_7_43 s7_l_7_44)) (LevelN_append (LevelN_append s7_l_7_45 s7_l_7_46) (LevelN_append s7_l_7_47 s7_l_7_48))))))
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 206 = s7_d_7.length := by decide +kernel
def s7_d_8_0 : List (List Nat) := [[w52,w0,w15,w13,w5,w104],[w0,w15,w93,w13,w5,w104],[w75,w0,w15,w13,w5,w104],[w119,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_0 : LevelN true s7_T 8 s7_d_8_0 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 293 [1463687832348335697,6130829647947372112,5859553999951356661,2440899253062668625,17442313745305899762,1090713401515389469,6147718404332723704,71265327449988655,5719306911501088117,18168047979229814362,17302744135201054512,5642905833740161565,7421987020946263815,17383685650934885391,17435676015370524017,5742966884438178671,17680061074539148637,5769203576649699665,1519143609215373332,5859554002629485845,4746519090939893009,17879031164558053874,3388943598376793117,17821048638477180405,506425466523361024,16097948925671457119,4550308966574786625,8463940409160070484,2275150508605142389,18321170787525960434,17677577506661281579,7286247501558087447,6292055917239555727,18421]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_1 : List (List Nat) := [[w109,w0,w15,w13,w5,w104],[w0,w15,w13,w44,w5,w104],[w43,w0,w15,w13,w5,w104],[w108,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_1 : LevelN true s7_T 8 s7_d_8_1 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 221 [5899509102157250628,4919413210786184778,16214753260240966933,424553415622794817,208291780315534854,3316477830765864222,33765253139269919,19694315915722816,10333061291436335184,6225755783370245226,1175551654540759377,16163723654740313630,17601197942465650785,4928033338355369001,8450474685762913284,16437664089038316661,6793186723480233473,24672]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_2 : List (List Nat) := [[w152,w0,w15,w13,w5,w104],[w0,w15,w13,w5,w104,w138],[w148,w0,w15,w13,w5,w104],[w153,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_2 : LevelN true s7_T 8 s7_d_8_2 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 304 [1558057554428630353,1177152885797949524,5859554011221676373,17888194318931677521,12825002238778359627,17676944719489032671,1247622302526840681,1519210544653209941,17676999422167553301,4393999445528256393,6129770520078610911,7348536851643736287,6129778913444231007,1589864201312276500,1837280723037656656,5770325053629169493,6132301053356430870,17676999422104392017,2161059211196850105,6877524164604977095,15275154164180654687,6130825524795376095,91569467075691253,1536010482841108741,1519143629668438357,9358449222696113429,11481960185969183478,1007503743504621055,1536032759711907771,81]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_3 : List (List Nat) := [[w0,w33,w15,w13,w5,w104],[w0,w15,w13,w31,w5,w104],[w22,w0,w15,w13,w5,w104],[w110,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_3 : LevelN true s7_T 8 s7_d_8_3 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 254 [283778747051668548,11668938792825386767,7269940423479130271,6072215820696440639,208321121934505028,5656516726950195302,6988759103352751662,17501076387847663711,10806844169899764749,2162541460844400191,4611956496126374095,16081795719836468224,112308531531483793,7420821637928191232,6045596644527833174,2234333040301962854,18095188838795621112,7349980174948802467,10310137915471056112,5045720846448985602,7197882799989346116,3412589716971979844,7350407592765501681,3332857075001693168,500830872372482527,11664145215799227279,394762]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_4 : List (List Nat) := [[w0,w116,w15,w13,w5,w104],[w0,w15,w13,w5,w104,w202],[w193,w0,w15,w13,w5,w104],[w258,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_4 : LevelN true s7_T 8 s7_d_8_4 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 300 [6131356564880469845,10445398915363304783,2158712913445336565,6869670644976842197,12816966840910552666,12816966027498114820,18311360871427321699,729003490511859505,357352132562514767,18311448431045288415,14636126421864771377,6751423517318010255,5859553999884224245,17676999423876748001,500359013485928342,2159422596728328671,17702227251539932538,1248554687732928372,1176865914332648533,5859553999947452438,1567779359280492373,12638595997335766352,5860615512018736668,1518083959099052369,16084872846214954943,9952376075195380369,18262013982044148053,6129774100853415884,2305576918002372085,72584535016943199,13969958244441969119,16096430077339885326,1106318918980403665,16093119963485798234,17725744951769128529,2158229034628260319,3602351498730835849,18270892710688388437,15122899583573811080,16008775278070]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_5 : List (List Nat) := [[w0,w15,w92,w13,w5,w104],[w0,w15,w13,w5,w45,w104],[w238,w0,w15,w13,w5,w104],[w0,w15,w359,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_5 : LevelN true s7_T 8 s7_d_8_5 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 238 [17601237165075267087,7347234793364673643,2158604058216496255,17685360987693376688,4900730308564569972,17937912907743642708,575421863975323364,13775954005366688191,5454105181507516919,17302251289413304320,18261961207971574496,4630509953729184984,5764626343360742464,4901117079597630464,1082064595587359748,2162260225102398200,4631068197582666687,14769923825195933764,17681941507541452943,6062159508374353364,2158425018405880804,4902434156721337393,4485795602146289156,4991223018496738374,6316062]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8_6 : List (List Nat) := [[w0,w15,w13,w5,w104,w453],[w454,w0,w15,w13,w5,w104],[w229,w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8_6 : LevelN true s7_T 8 s7_d_8_6 := levelStep_fast (nl := 206) (nx := s7_x_7) (decHints s7_P 172 [5773071427179925841,365163068382270176,4629787068674150879,17645206822876890196,17601285896112734493,7198034363748225309,6926049233711924292,5842583101477347590,7715192958221309924,16097672742100690278,1801301197614049,459472742085120501,18000613270880281061,6944656204535649670,1342595072]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_d_8 : List (List Nat) := ((s7_d_8_0 ++ (s7_d_8_1 ++ s7_d_8_2)) ++ ((s7_d_8_3 ++ s7_d_8_4) ++ (s7_d_8_5 ++ s7_d_8_6)))
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := (LevelN_append (LevelN_append s7_l_8_0 (LevelN_append s7_l_8_1 s7_l_8_2)) (LevelN_append (LevelN_append s7_l_8_3 s7_l_8_4) (LevelN_append s7_l_8_5 s7_l_8_6)))
def s7_x_8 := toC16 s7_d_8
theorem s7_n_8 : 27 = s7_d_8.length := rfl
def s7_d_9 : List (List Nat) := [[w0,w15,w13,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_9 : LevelN true s7_T 9 s7_d_9 := levelStep_fast (nl := 27) (nx := s7_x_8) (decHints s7_P 40 [17442389611843353903,1108436497389801234,11889238038117576958,17329623729354895423,5737859768457895762,11741235256218337534,18099711813275023135,4059258818]) s7_cfg s7_l_8 s7_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 10 := lowSearch s7_B s7_l_9 (by decide +kernel)

def stop_T : Nat := 3995772698653218
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,2,18),(5,14,46)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,1,2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,10,[1,0,2,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[5,1,2,3,4],false),(4294967295,10,[1,0,2,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,14,19,22,26,28,41,44],[0,3,6,10,20,23,27,36,40,46,54,58,60])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16384,524288,4194304,67108864,268435456,2199023255552,17592186044416]
def stop_QM : List Nat := [1,8,64,1024,1048576,8388608,134217728,68719476736,1099511627776,70368744177664,18014398509481984,288230376151711744,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w0,w15,w13,w5,w104,w455]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 22 [72340172838076673,6708793345]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3995772698653218
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 19) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127509__k13

theorem PEqualNP.Outside.V_meta_127509__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3995772698653218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3995772698653218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127509__k13.upper, PEqualNP.Outside.V_meta_127509__k13.lower⟩
