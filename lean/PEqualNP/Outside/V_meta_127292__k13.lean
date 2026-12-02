import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127292__k13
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


def w0 := 17216961135462248174
def w1 := 17361641481138401520
def w2 := 12297829382473034410
def w3 := 14757395258967641292
def w4 := 2459565876494606882
def w5 := 4919131752989213764
def w6 := 17506321826814554866
def w7 := 14902075604643794638
def w8 := 18085043209519168250
def w9 := 723401728380766730
def w10 := 8102099357864587376
def w11 := 5497853135693827148
def w12 := 9838263505978427528
def w13 := 11574427654092267680
def w14 := 5787213827046133840
def w15 := 14178673876263027908
def w16 := 11719107999768421026
def w17 := 13889313184910721216
def w18 := 868082074056920076
def w19 := 12731870419501494448
def w20 := 16927600444109941482
def w21 := 3472328296227680304
def w22 := 6147507294877799760
def w23 := 17216398176918761196
def w24 := 17294086455919964160
def w25 := 8606510212828919664
def w26 := 1075813776603614958
def w27 := 18442521884633399280
def w28 := 6866968313454157644
def w29 := 18374966859414961920
def w30 := 6123863036051346684
def w31 := 17601461820663854148
def w32 := 4921383587163161676
def w33 := 12295014589755599520
def w34 := 17676898265491109200
def w35 := 3688504376926679856
def w36 := 17940362863843014904
def w37 := 18413248040372076424
def w38 := 12610271374108307200
def w39 := 11596945995831746800
def w40 := 17908837185407744136
def w41 := 9869789184413698296
def w42 := 10342674360942759816
def w43 := 18378344610675883788
def w44 := 17365019232399323388
def w45 := 67555025218437360
def w46 := 1012762419733073422
def w47 := 66992066674950382
def w48 := 1080880403494997760
def w49 := 17213020425657839328
def w50 := 17153909778591706638
def w51 := 16208139425533583598
def w52 := 17447774138291909154
def w53 := 15983518966682279376
def w54 := 2518113565017252594
def w55 := 3396328892856938274
def w56 := 17651002172490708212
def w57 := 18394107449893519172
def w58 := 18432388630850633676
def w59 := 12249977906276641280
def w60 := 18229723555195321596
def w61 := 70932776479359228
def w62 := 1084258154755919628
def w63 := 13524516048731159472
def w64 := 4968672104816067828
def w65 := 5711777382218878788
def w66 := 6124988953138320640
def w67 := 17721934948970067440
def w68 := 17050888365133589664
def w69 := 18226345803934399728
def w70 := 11595820078744772844
def w71 := 12943542831852598176
def w72 := 17577817561837401072
def w73 := 6868094230541131600
def w74 := 3673304496252531450
def w75 := 18070969245931993800
def w76 := 18028747355170470450
def w77 := 14482108531202509050
def w78 := 3674993371882992384
def w79 := 18377781652132396810
def w80 := 14846905667382070794
def w81 := 17709549861013353924
def w82 := 778571665642490574
def w83 := 4254277713131092746
def w84 := 18397485201154441040
def w85 := 14699973487531969536
def w86 := 14717988160923552832
def w87 := 3679497040230888208
def w88 := 4957412933946328268
def w89 := 15875430926332779600
def w90 := 12649678472152395660
def w91 := 5826620925090222300
def w92 := 8309268101867795280
def w93 := 16915778314696714944
def w94 := 18429010879589711808
def w95 := 12541590431802895884
def w96 := 13416428008381659696
def w97 := 18388477864458649392
def w98 := 6192543978356758000
def w99 := 4551519824092217130
def w100 := 18206079296368868520
def w101 := 17555862178641408930
def w102 := 14954993707731570570
def w103 := 17364456273855836410
def w104 := 13901135314323947754
def w105 := 18182435037542415444
def w106 := 913681716079365294
def w107 := 3511172435728281786
def w108 := 14177547959176053952
def w109 := 3544386989794013488
def w110 := 15402545749803718080
def w111 := 12176793295623334140
def w112 := 6704836252929907980
def w113 := 8444378152304670000
def w114 := 14754017507706719424
def w115 := 57421771435671756
def w116 := 18384537154654240546
def w117 := 17072280789786094828
def w118 := 18420003542893920160
def w119 := 70369817935872250
def w120 := 17207390840222969548
def w121 := 18082228416801733360
def w122 := 18422818335611355050
def w123 := 1083695196212432650
def w124 := 47851476196393130
def w125 := 12153149036796881064
def w126 := 6076574518398440532
def w127 := 12288259087233755784
def w128 := 6144129543616877892
def w129 := 14719114078010526788
def w130 := 12259548201515919906
def w131 := 5832250510525092080
def w132 := 3526372316402430192
def w133 := 15046755950319947984
def w134 := 15914838024376868060
def w135 := 10127624197330734220
def w136 := 12587190073825341102
def w137 := 13455272147882261178
def w138 := 9982943851654580874
def w139 := 16204198715729174752
def w140 := 18158790778715962368
def w141 := 14973571339666640844
def w142 := 3038287259199220266
def w143 := 278159262022908
def w144 := 6917335515205160960
def w145 := 1152654100211371212
def w146 := 5787390436101386480
def w147 := 18446462603027742720
def w148 := 1157628204917242040
def w149 := 6076759957906455804
def w150 := 12297919894613851388
def w151 := 225176545447116
def w152 := 12297641735351828480
def w153 := 13527600178847789232
def w154 := 11529478931543552000
def w155 := 6917261624587783372
def w156 := 11574515958619894000
def w157 := 6149099026937937148
def w158 := 264913582878960
def w159 := 6148820867675914240
def w160 := 18446665703441283256
def w161 := 11529493208014847228
def w162 := 6917247554274918400
def w163 := 11529390970613309440
def w164 := 18446726485818470400
def w165 := 5764885683638435068
def w166 := 12681855078651330560
def w167 := 1152640029898506240
def w168 := 5764695485306654720
def w169 := 13527599422933544960
def w170 := 922126094231669964
def w171 := 12153153795620646140
def w172 := 17072280858505571580
def w173 := 6148908828606156800
def w174 := 9838391547543485692
def w175 := 8608349214746279936
def w176 := 8608402197462855728
def w177 := 18446515585744318512
def w178 := 8608614128329158896
def w179 := 17216944720097239040
def w180 := 17294100732391259388
def w181 := 16141163774223642350
def w182 := 922390183180827900
def w183 := 63315308380745968
def w184 := 4919326022949991668
def w185 := 269328809260276
def w186 := 13527405908887011328
def w187 := 6076751127453693172
def w188 := 1152644720002794564
def w189 := 18446656872988520624
def w190 := 18446537661876225092
def w191 := 203100413540536
def w192 := 71135086618917116
def w193 := 12249865756090582016
def w194 := 12297716794200310852
def w195 := 4919334853402754300
def w196 := 13527458891603587120
def w197 := 11529474533497039872
def w198 := 11574511543393512684
def w199 := 17216773488341042244
def w200 := 17149782151810532352
def w201 := 18446687779573189836
def w202 := 18446727516610621680
def w203 := 6149085781258793200
def w204 := 12297906648934707440
def w205 := 14757448241684217084
def w206 := 17072298450691620092
def w207 := 6872224803669871628
def w208 := 18374910784321932288
def w209 := 12250071364765024000
def w210 := 12250015289671994368
def w211 := 12105952878120729600
def w212 := 12153241756550888700
def w213 := 12144234351135620300
def w214 := 16448522723602523204
def w215 := 6700332584582012156
def w216 := 12465028069888666876
def w217 := 12297922102227042046
def w218 := 12297643942965019138
def w219 := 12250070265253395968
def w220 := 6917331993331977420
def w221 := 12682009886452583628
def w222 := 12682047415876824814
def w223 := 11529393315665453602
def w224 := 11529475409670368460
def w225 := 307640003448861940
def w226 := 18446476673340607692
def w227 := 6917336545997312240
def w228 := 17293766274697907404
def w229 := 12682032031303966960
def w230 := 17601461545785947140
def w231 := 12297917687000660730
def w232 := 12297652773417781770
def w233 := 9838316488695003320
def w234 := 1152653550455557196
def w235 := 4919281870686178508
def w236 := 3689345503322124336
def w237 := 6148895926524396612
def w238 := 6149008514797120170
def w239 := 6148873850392490032
def w240 := 3689486790566326448
def w241 := 14757245141270676548
def w242 := 17293910534059479040
def w243 := 17294098181180684970
def w244 := 9838338564826909900
def w245 := 17678299799219466240
def w246 := 6772583692683250940
def w247 := 18446476879499037948
def w248 := 12297694718068404272
def w249 := 6193910671310401776
def w250 := 11574427997689651440
def w251 := 13898320590325989616
def w252 := 5533882482476993740
def w253 := 14142644529479861316
def w254 := 624026707798064380
def w255 := 4394454390459350268
def w256 := 13835336217765412092
def w257 := 4611404544524353536
def w258 := 17524350579108937728
def w259 := 6076584036045970684
def w260 := 768443170683490046
def w261 := 17678299867938942992
def w262 := 17678035916428738560
def w263 := 17524403561825513520
def w264 := 6072066159946256384
def w265 := 11574445314997792944
def w266 := 17678304489323754564
def w267 := 6149090196485174516
def w268 := 1152918189160529148
def w269 := 768443101964013294
def w270 := 12297904441321516782
def w271 := 5832404493692624124
def w272 := 1152904943481385200
def w273 := 12966884707801473264
def w274 := 3689292520605548544
def w275 := 12912858279812771888
def w276 := 17524614668058095664
def w277 := 4304087402357141680
def w278 := 14142698061952251124
def w279 := 18446474328288463530
def w280 := 12605204747216924398
def w281 := 768438411859724970
def w282 := 17678040606533026884
def w283 := 8301101891567448112
def w284 := 10145638870722317516
def w285 := 18446550563957985280
def w286 := 6072247527825274100
def w287 := 6072070850050544708
def w288 := 18446639280802472112
def w289 := 11529407385978318574
def w290 := 922337200464252108
def w291 := 17678123877358981120
def w292 := 3689345297163694080
def w293 := 17293822573129236480
def w294 := 12297817657212313600
def w295 := 14757381188654776320
def w296 := 14757184152735059148
def w297 := 13835283235048836300
def w298 := 9838334149600528584
def w299 := 4919273040233415876
def w300 := 18446586229366419568
def w301 := 18446612720724707464
def w302 := 5832162549594849520
def w303 := 8391460049216894068
def w304 := 13310591802206107832
def w305 := 8608472841084956784
def w306 := 9838387132317104376
def w307 := 17294100526232829132
def w308 := 17216713882784894478
def w309 := 17216698429492559872
def w310 := 262705969688302
def w311 := 18446479018392751854
def w312 := 17370665241789136896
def w313 := 14757183328101338124
def w314 := 2459795468266435314
def w315 := 4629965331597684976
def w316 := 194269960777904
def w317 := 18216212550151634124
def w318 := 17601457130559565824
def w319 := 6872211557990727680
def w320 := 17361447211177623616
def w321 := 18374761250740519936
def w322 := 67748539264970992
def w323 := 11529495424217972480
def w324 := 6872295447291972684
def w325 := 12659337080509235200
def w326 := 12659491613432581260
def w327 := 12587011257156897804
def w328 := 18446475848706886668
def w329 := 12297650565804591112
def w330 := 307375364743889988
def w331 := 277953103592652
def w332 := 5764401108248118340
def w333 := 4919061109367112708
def w334 := 18446546492328987724
def w335 := 18374770046833544192
def w336 := 12297730039879454800
def w337 := 6148909172203540560
def w338 := 18374774444880056320
def w339 := 3689310181511073808
def w340 := 17216923606038006988
def w341 := 17361588498421825728
def w342 := 17651011002943470844
def w343 := 12731729132257292336
def w344 := 18446650250148948650
def w345 := 13455119822572105776
def w346 := 12297866911897275596
def w347 := 17361429550272098352
def w348 := 12250054872090603520
def w349 := 935637099275357436
def w350 := 1152651755159227050
def w351 := 17361464872083148880
def w352 := 18374779942438196480
def w353 := 67730947078922480
def w354 := 3472480621537835706
def w355 := 187647121205930
def w356 := 17723336826295808240
def w357 := 8463724059399893040
def w358 := 67607801776582896
def w359 := 3535659959843893248
def w360 := 18374778842926568448
def w361 := 12369980804383309824
def w362 := 17289262675069488332
def w363 := 3472553472773127420
def w364 := 14757170082422194176
def w365 := 18229498378649874480
def w366 := 18062524867779689130
def w367 := 13835269164735971328
def w368 := 935900982066085116
def w369 := 18229459672404593916
def w370 := 12297677057162879008
def w371 := 6148838528581439504
def w372 := 1152640236056936496
def w373 := 18216198479838769152
def w374 := 4611457527240929328
def w375 := 3459028397416574976
def w376 := 18229710309516177648
def w377 := 3472540227093983472
def w378 := 3689517697150995660
def w379 := 3689556403396276224
def w380 := 14757433965212921856
def w381 := 263882790727680
def w382 := 3689557434188427504
def w383 := 12297791853048793224
def w384 := 11529408562799357952
def w385 := 17678251712765609028
def w386 := 1152865206443953356
def w387 := 17294047749674683596
def w388 := 17293875349687382016
def w389 := 17361654726817545468
def w390 := 12297834072577322734
def w391 := 768654208196595438
def w392 := 17524614461899665408
def w393 := 8301066501036920832
def w394 := 18446547042084801740
def w395 := 3689310112791597056
def w396 := 6148891236420108288
def w397 := 14987909194634477568
def w398 := 4611458351874650352
def w399 := 12144141700101089416
def w400 := 11578931322440163504
def w401 := 18446555254062273604
def w402 := 12374484404011728896
def w403 := 18215948667360906444
def w404 := 14987923264947342540
def w405 := 768438755457108730
def w406 := 4919149413894739028
def w407 := 17216890491840147118
def w408 := 17149969068787297792
def w409 := 8608424273594762308
def w410 := 16141147358858633216
def w411 := 1220494122279768304
def w412 := 1013009672410427118
def w413 := 18446500132451983906
def w414 := 15986934255957377024
def w415 := 18446533246649843776
def w416 := 4629771061636907072
def w417 := 12731941063123595504
def w418 := 4919056694140731392
def w419 := 75058848482372
def w420 := 17361376567555522560
def w421 := 17650807902529930308
def w422 := 18229670572478745804
def w423 := 5714861512335508548
def w424 := 14974412466062085324
def w425 := 260498356497644
def w426 := 17005851681654631424
def w427 := 18446639212082995360
def w428 := 227384158637774
def w429 := 723618074473451214
def w430 := 723666641963645690
def w431 := 18446617135951088780
def w432 := 18446550907555369040
def w433 := 88304527626320
def w434 := 18084855562397962320
def w435 := 8319081243147980880
def w436 := 17149931685391944704
def w437 := 18446674533894045888
def w438 := 14757320200119158920
def w439 := 18446738211079191210
def w440 := 14757432788391882478
def w441 := 18229538115687306324
def w442 := 868260890725363374
def w443 := 17654374426193489920
def w444 := 384213343299502080
def w445 := 258290743306986
def w446 := 6148891511298015296
def w447 := 18446555322781750356
def w448 := 192062347587246
def w449 := 205308026731194
def w450 := 14974187289516638208
def w451 := 17216886076613765802
def w452 := 922112023918804992
def w453 := 17294033679361818624
def w454 := 1085311212017667276
def w455 := 14070312864972
def w456 := 12297818344407081120
def w457 := 13527593556008217258
def w458 := 13889366167627297008
def w459 := 17063273453090303180
def w460 := 18446638524888227840
def w461 := 18446673709260324864
def w462 := 18215934597048041472
def w463 := 18446515379585888256
def w464 := 14987698088401895424
def w465 := 12682042725772536490
def w466 := 18084954904991541930
def w467 := 868294004923223244
def w468 := 6076556857492915268
def w469 := 18446725308997431022
def w470 := 1229764173535182848
def w471 := 1085086035472220160
def w472 := 14468034567615334600
def w473 := 3617008641903833650
def w474 := 18084767257870336000
def w475 := 275951648832250
def w476 := 18446473641093696010
def w477 := 17723071912712929280
def w478 := 5787125522518507520
def w479 := 3689330050029789730
def w480 := 17361553176610775200
def w481 := 15987159432502824140
def w482 := 13889101254044418048
def w483 := 211930866303168
def w484 := 4557361348983324672
def w485 := 18229445395933298688
def w486 := 17578393774649966592
def w487 := 3458817291183992832
def w488 := 14757382013288497344
def w489 := 12659524727630441130
def w490 := 13889326430589865164
def w491 := 18446744069414584320
def s0_T := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w0,w1],[w3,w0,w1],[w0,w1],[w4,w3,w1],[w5,w2,w1]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 12442509728149187756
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
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w3,w6],[w7,w1]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w0,w1],[w4,w3,w1],[w3,w1,w8],[w9,w3,w1]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w10,w3],[w11,w1]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w12,w3,w1],[w5,w3,w1],[w13,w3,w1],[w14,w3,w1]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w2,w15],[w16,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w13,w2,w3],[w9,w2,w3],[w2,w17,w3],[w18,w2,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 10272304543006887566
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128]
def s5_QM : List Nat := [1,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w2,w19],[w20,w1]]
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w0,w1],[w5,w2,w1],[w2,w17,w1],[w21,w2,w1]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 1998502829378771900
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (255,4,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (61455,4,[1,0,2],false) := mkEqSlice (src := 2) (dst := 3) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,4,[2,3,1],false),(61680,3,[3,1,0],true),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(13107,4,[2,3,0],false),(52428,4,[2,3,0],true),(65280,3,[2,1,0],true),(61455,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(0,[(3,0,1)]),(2,[]),(3,[]),(4,[(0,0,2)]),(3,[(0,0,2)]),(5,[(3,2,1)]),(2,[(3,1,0)]),(5,[(0,2,0)]),(6,[]),(5,[(3,2,0)]),(2,[(3,2,0)]),(2,[(1,0,2)]),(7,[]),(5,[(0,2,1)]),(2,[(1,0,1)]),(4,[(3,0,2)]),(4,[(0,0,1)]),(3,[(0,0,1)]),(3,[(3,0,2)]),(4,[]),(5,[]),(0,[]),(4,[(3,0,1)]),(3,[(3,0,1)]),(0,[(2,0,1)]),(8,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,8,9,11,12],[0,1,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,256,512,2048,4096]
def s7_QM : List Nat := [1,2,64,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 28 28 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,0,4,1,10,21,5,7,14,23,22,2,9,28,6,11],[13,16,35,8,33,17,40,30,31,12,37,39,41,24,25,29],[32,15,34,36,20,42,47,128,38,19,53,54,55,56,65,18],[43,46,48,49,51,52,57,58,60,64,67,71,73,78,83,84],[85,88,92,95,99,101,106,112,44,45,50,59,63,66,68,69],[70,72,75,76,77,79,80,86,87,93,94,96,97,98,100,103],[104,105,107,108,111,113,114,115,118,120,121,122,123,124,125,131],[132,133,134,61,62,74,81,82,89,90,91,102,109,110,116,117],[119,126,127,129,130,137,26,27,135,136]]
def s7_d_2 : List (List Nat) := [[w22,w23,w24]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [1]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w25,w2,w3,w24],[w26,w2,w3,w27],[w5,w28,w1,w29],[w5,w30,w1,w29],[w2,w3,w31,w27],[w2,w23,w24,w27],[w32,w2,w24,w27],[w22,w33,w3,w24],[w33,w23,w24,w27],[w32,w33,w24,w27],[w22,w3,w34,w27],[w35,w22,w3,w24],[w22,w23,w1,w29],[w32,w22,w1,w29]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 11 [193956811094698769]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 14 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w2,w3,w24,w36,w29],[w2,w3,w24,w1,w37],[w12,w38,w3,w1],[w12,w39,w3,w29],[w2,w3,w1,w40,w29],[w12,w2,w3,w24,w27],[w25,w2,w3,w1,w29],[w41,w2,w3,w1,w29],[w42,w2,w3,w1,w29],[w2,w0,w1,w29,w43],[w2,w0,w1,w44,w29],[w45,w46,w2,w3,w29],[w47,w48,w2,w3,w1],[w26,w2,w3,w1,w29],[w2,w3,w0,w24,w27],[w2,w3,w49,w1,w29],[w2,w3,w50,w1,w29],[w2,w3,w51,w1,w29],[w2,w3,w1,w52,w29],[w4,w2,w3,w24,w27],[w2,w3,w53,w1,w29],[w54,w2,w3,w1,w29],[w55,w2,w3,w1,w29],[w45,w2,w3,w56,w29],[w48,w2,w3,w1,w57],[w5,w13,w1,w29,w58],[w5,w13,w3,w29,w27],[w5,w59,w1,w60,w29],[w5,w59,w3,w1,w27],[w61,w5,w2,w1,w29],[w62,w5,w2,w1,w29],[w2,w3,w1,w31,w29],[w5,w2,w3,w24,w27],[w2,w63,w3,w1,w29],[w64,w2,w3,w1,w29],[w65,w2,w3,w1,w29],[w11,w66,w1,w29],[w13,w3,w67,w29],[w2,w3,w68,w1,w29],[w13,w2,w3,w69,w29],[w28,w2,w3,w1,w29],[w70,w2,w3,w1,w29],[w2,w71,w3,w1,w29],[w13,w2,w3,w72,w29],[w73,w2,w3,w29,w27],[w22,w13,w3,w29,w27],[w74,w2,w3,w1,w29],[w2,w3,w1,w75,w29],[w2,w3,w1,w76,w29],[w2,w77,w3,w1,w29],[w78,w2,w3,w1,w79],[w2,w3,w80,w1,w29],[w2,w3,w1,w81,w29],[w82,w2,w3,w1,w29],[w83,w2,w3,w1,w29],[w59,w3,w1,w84],[w2,w85,w3,w1,w84],[w78,w2,w3,w1,w84],[w2,w86,w3,w1,w84],[w87,w2,w3,w1,w84],[w88,w14,w1,w29],[w2,w3,w89,w1,w29],[w2,w90,w3,w1,w29],[w91,w2,w3,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 14) (nx := s7_x_3) (decHints s7_P 69 [12759562729562311475,12784790315257173186,13218312458680144829,2067434189592860856,5425431142530629915,12731875918724459281,4]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w14,w2,w3,w44,w29],[w92,w2,w3,w1,w29],[w2,w3,w93,w1,w29],[w59,w2,w3,w1,w94],[w30,w2,w3,w1,w29],[w2,w95,w3,w1,w29],[w2,w96,w3,w1,w29],[w59,w2,w3,w1,w97],[w98,w2,w3,w1,w27],[w22,w59,w3,w1,w27],[w99,w2,w3,w1,w29],[w2,w3,w1,w100,w29],[w2,w3,w1,w101,w29],[w2,w3,w102,w1,w29],[w21,w2,w3,w103,w29],[w2,w104,w3,w1,w29],[w2,w3,w1,w105,w29],[w106,w2,w3,w1,w29],[w107,w2,w3,w1,w29],[w2,w17,w3,w67,w29],[w21,w2,w3,w67,w29],[w2,w108,w3,w67,w29],[w109,w2,w3,w67,w29],[w2,w3,w110,w1,w29],[w111,w2,w3,w1,w29],[w112,w2,w3,w1,w29],[w66,w2,w3,w1,w43],[w113,w2,w3,w1,w29],[w33,w2,w3,w24,w27],[w33,w3,w24,w27],[w22,w2,w3,w24,w27],[w22,w3,w24,w27],[w2,w114,w3,w24,w27],[w35,w2,w3,w24,w27],[w2,w23,w1,w29,w27],[w32,w2,w1,w29,w27],[w22,w33,w3,w1,w29],[w33,w23,w1,w29,w27],[w32,w33,w1,w29,w27],[w33,w114,w3,w1,w29],[w35,w33,w3,w1,w29],[w22,w114,w3,w1,w29],[w35,w22,w3,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 14) (nx := s7_x_3) (decHints s7_P 73 [1255619270898750648,1672813139860864532,12763123036813622427,3709591461589759543,1016049560037075724,13509410322323176476,55752528268]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ s7_d_4_1)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 s7_l_4_1)
def s7_x_4 := toC16 s7_d_4
set_option maxHeartbeats 0 in
theorem s7_n_4 : 107 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w2,w3,w1,w36,w29],[w2,w3,w1,w29,w37],[w14,w12,w3,w1,w29],[w66,w12,w3,w1,w29],[w12,w2,w3,w24,w1,w29],[w12,w2,w3,w1,w29,w27],[w45,w12,w2,w3,w1,w29],[w48,w12,w2,w3,w1,w29],[w18,w2,w0,w1,w29],[w115,w2,w0,w1,w29],[w46,w2,w3,w1,w29],[w47,w2,w3,w1,w29],[w2,w3,w0,w24,w1,w29],[w2,w3,w0,w1,w29,w27],[w45,w2,w3,w0,w1,w29],[w48,w2,w3,w0,w1,w29],[w2,w3,w1,w6,w29],[w2,w3,w1,w29,w116],[w4,w2,w3,w24,w1,w29],[w4,w2,w3,w1,w29,w27],[w45,w4,w2,w3,w1,w29],[w48,w4,w2,w3,w1,w29],[w2,w3,w1,w56,w29],[w2,w3,w1,w29,w57],[w5,w13,w3,w1,w29],[w5,w59,w3,w1,w29],[w5,w2,w1,w60,w29],[w5,w2,w1,w29,w58],[w5,w2,w3,w24,w1,w29],[w5,w2,w3,w1,w29,w27],[w45,w5,w2,w3,w1,w29],[w48,w5,w2,w3,w1,w29],[w2,w117,w1,w29],[w11,w2,w1,w29],[w2,w3,w1,w29,w118],[w66,w13,w3,w1,w29],[w13,w2,w85,w3,w1,w29],[w13,w2,w3,w1,w29,w58],[w115,w13,w2,w3,w1,w29],[w78,w13,w2,w3,w1,w29],[w13,w2,w3,w29,w27],[w2,w85,w3,w1,w8,w29],[w2,w3,w1,w8,w29,w58],[w115,w2,w3,w1,w8,w29],[w78,w2,w3,w1,w8,w29],[w119,w2,w3,w1,w29],[w2,w3,w1,w29,w79],[w9,w2,w85,w3,w1,w29],[w9,w2,w3,w1,w29,w58],[w115,w9,w2,w3,w1,w29],[w9,w78,w2,w3,w1,w29],[w9,w2,w3,w29,w27],[w45,w9,w2,w3,w29],[w2,w3,w1,w29,w84],[w2,w3,w1,w84],[w2,w38,w3,w1],[w14,w59,w3,w1,w29],[w14,w2,w85,w3,w1,w29],[w14,w2,w3,w1,w29,w58],[w115,w14,w2,w3,w1,w29],[w78,w14,w2,w3,w1,w29],[w2,w120,w1,w29],[w88,w2,w1,w29],[w2,w3,w1,w121,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 107) (nx := s7_x_4) (decHints s7_P 914 [8286962175221787499,6573063247494263555,538181274335019355,4949474897773774340,5418675649827963152,5026881766650027,7260412971553622471,1850994942037564161,88033413567615611,8861752058274951729,7383445627216138791,244180517812114177,3685655820614288195,13846960318988951042,3701260921315372033,11820872664391240384,1015764832338637571,4864838744695648275,3604856915877749227,1376906325808701746,4543869416055243133,8318201370738098993,2164041428165866003,12503703467696590977,13357732645318963762,13957713838697290561,593068982878130623,14321957004697669193,4343354759454054082,13639000502654550379,1563529448074733124,10520442846556995988,15582229334478149440,11609802723594960,10377157702775854921,1302737952845507956,2171267313518603026,2387373613689960625,7016922880972786577,216775814681790849,1167508732630532371,17374430029305126001,1448543884571599137,4684152764205351711,4756066194797040055,7052932880100908570,4554099106050535649,2248266203488448666,2829510711130927976,72305203701035539,16227087603189883128,4708693880921498096,17398557322049073649,1541041564599411139,50931793223811854,72919065179857427,5834558517452814352,72339280321726279,16285034054959566865,50122530866381297,12685232822876680203,13883195645199013376,12370063265696842006,4540670417869082443,17311933744873010701,1121405051500846051,1121403874684131367,12779832218689487205,12782718106034128405,2213825385382703486,3559346059062153195,6995272690248003889,205571]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w59,w2,w17,w3,w1,w29],[w59,w2,w3,w1,w60,w29],[w18,w59,w2,w3,w1,w29],[w21,w59,w2,w3,w1,w29],[w59,w2,w3,w1,w27],[w2,w17,w3,w1,w29,w122],[w2,w3,w1,w60,w29,w122],[w18,w2,w3,w1,w29,w122],[w21,w2,w3,w1,w29,w122],[w123,w2,w3,w1,w29],[w2,w3,w1,w103,w29],[w124,w2,w17,w3,w1,w29],[w124,w2,w3,w1,w60,w29],[w124,w18,w2,w3,w1,w29],[w124,w21,w2,w3,w1,w29],[w124,w2,w3,w1,w27],[w124,w48,w2,w3,w1],[w2,w3,w1,w67,w29],[w2,w3,w67,w29],[w39,w2,w3,w29],[w66,w2,w17,w3,w1,w29],[w66,w2,w3,w1,w60,w29],[w18,w66,w2,w3,w1,w29],[w21,w66,w2,w3,w1,w29],[w2,w3,w1,w29,w94],[w125,w3,w1,w29],[w126,w3,w1,w29],[w61,w2,w3,w1,w29],[w2,w3,w1,w29,w43],[w2,w3,w1,w29,w97],[w2,w3,w1,w69,w29],[w127,w3,w1,w29],[w128,w3,w1,w29],[w62,w2,w3,w1,w29],[w2,w3,w1,w44,w29],[w2,w3,w1,w72,w29],[w2,w3,w24,w27],[w33,w2,w3,w1,w29,w27],[w33,w3,w1,w29,w27],[w33,w3,w1,w29],[w22,w2,w3,w1,w29,w27],[w22,w3,w1,w29,w27],[w22,w3,w1,w29],[w2,w114,w3,w1,w29,w27],[w35,w2,w3,w1,w29,w27],[w2,w3,w1,w29,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 107) (nx := s7_x_4) (decHints s7_P 681 [11846735318715855345,1374425823385415985,1085387451484894224,1355920974119281769,10403509344508394270,6354636450839195650,1369484544668005123,795733201592218435,4843534482003779971,1162336559059600145,17366305610540491864,3102735110835024148,9430821354147602776,9273107406144976907,216510413808063249,3693857421227798289,3733766670178989366,3401241295555989505,423934305969263979,17441367161148137691,10859110207019053714,8229997335958277936,9804103359161062640,16312953636281977217,1376160934944453168,1964049044109103596,4818907874013757124,8142529275573232691,3694285690653320738,2605174123968563963,1159836268325184310,15141984915797795904,2537557401091518783,10490031702300571187,5586800405029945745,14448326559007013344,4771579413985832978,1375584956667085773,17528898216092988272,7148394739062215424,2390808641217438563,4540740302031483410,5702177197817536033,1377556257448092924,14708221262362980300,4552966960508583683,4256774185924377374,3920531064446738817,9948224042666373947,14559998022546043852,1438960825529530684,11267446629919326691,17547057326386289715,17671969078593863491,3464274364478731123,881684345271152]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
set_option maxHeartbeats 0 in
theorem s7_n_5 : 110 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := [[w12,w2,w3,w1,w29],[w2,w3,w0,w1,w29],[w4,w2,w3,w1,w29],[w5,w2,w3,w1,w29],[w13,w2,w3,w1,w29],[w2,w3,w1,w8,w29],[w9,w2,w3,w1,w29],[w14,w2,w3,w1,w29],[w59,w2,w3,w1,w29],[w2,w3,w1,w29,w122],[w124,w2,w3,w1,w29],[w66,w2,w3,w1,w29],[w2,w17,w3,w1,w29],[w2,w3,w1,w60,w29],[w18,w2,w3,w1,w29],[w21,w2,w3,w1,w29],[w2,w85,w3,w1,w29],[w2,w3,w1,w29,w58],[w115,w2,w3,w1,w29],[w78,w2,w3,w1,w29],[w2,w3,w24,w1,w29],[w2,w3,w1,w29,w27],[w45,w2,w3,w1,w29],[w48,w2,w3,w1,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 110) (nx := s7_x_5) (decHints s7_P 1031 [1344908029351298113,1154069396266765477,8394058865700438281,4613858420230222964,5742903765304888800,868637336047509536,1011692936873425664,16209652582792098849,72340451461518401,3317138464492086273,11316985173034077706,18171473436094779616,12041859363704697312,16292089419410428628,1216117009392196928,12466255229909286690,2386627465964556800,3598991631736237342,158514255757181154,68995737421099066,17294755170550887967,4221021402714669840,72437551070793984,17452328234385277729,11669708509715898225,2308673170363888114,3527758921071849952,16293464964385868976,2172441264805335281,11913179071810705745,1009462859179105855,292453639501385873,18383660655174504784,16165196076736140928,3427505600424370263,398661123735652435,11102869555617148418,187198793452262420,5899804576609009934,6378699018642584623,16160006741005119365,17446384545156948128,16145953186661073042,6251835414760132439,5116812659142252133,1099706445092479604,4778567921697989164,2365203572434694882,4630879318070346291,3039739473637276975,2532328240855532324,3506672663429133635,4480981798138816928,2243692733422400938,4774698181972693247,2314865752544670834,16451898971886076457,14049840174096916001,5788640519852802786,17807024014435315817,6935352567860123216,7310765269406999125,17662903459110081892,4701557098987396993,5639982562601340480,11832069068136142981,18025470014444841588,12056053124451444580,6378735315137393183,5068947967375263559,7444241692985918980,1108448260253835844,5973006639380717810,63663294054688086,2598056183195632274,14205007306996203050,3599147667853876780,6282389551489621811,4581008836446361679,6378543146841030405,14205002278628470095,10520975950117941804,8981570612059324642,9823109389698825644,383742624869457445,5716094060407788803,3683979187208261162,6152536281440118114,1378169382]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 24 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 24) (nx := s7_x_6) (decHints s7_P 24 [8898157786904087595,6749801531221801868,1120690130535906575,2527]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T := 9863033681891854560
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,2048,32768]
def s8_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,4,3,2,6,8,5,7,10,9]]
def s8_d_2 : List (List Nat) := [[w45,w2,w129],[w45,w130,w3]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w131,w2,w3,w29],[w45,w59,w2,w3],[w2,w129,w1,w29],[w124,w45,w2,w3],[w132,w2,w3,w29],[w45,w2,w85,w3],[w130,w3,w1,w29],[w115,w45,w2,w3]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [8755]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w12,w2,w3,w1,w29],[w59,w2,w3,w1,w29],[w124,w2,w3,w1,w29],[w2,w85,w3,w1,w29],[w115,w2,w3,w1,w29],[w45,w2,w3,w29]]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 19 [2308553752144257793,2405]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 6 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 6) (nx := s8_x_4) (decHints s8_P 22 [5899740878201689107,102630532]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T := 9114861777597660798
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64]
def s9_QM : List Nat := [1,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s9_d_2 : List (List Nat) := [[w12,w0,w1],[w2,w3,w6],[w2,w3,w133],[w2,w3,w56],[w2,w19,w3],[w13,w3,w8],[w2,w7,w1],[w2,w15,w1],[w2,w134,w1],[w135,w2,w1],[w2,w17,w60],[w136,w3,w1],[w16,w3,w1],[w137,w3,w1],[w138,w3,w1]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 15 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w12,w2,w3,w1],[w2,w3,w0,w1],[w4,w2,w3,w1],[w5,w2,w3,w1],[w13,w2,w3,w1],[w2,w3,w1,w8],[w9,w2,w3,w1],[w14,w2,w3,w1],[w2,w17,w3,w1],[w2,w3,w1,w60],[w18,w2,w3,w1],[w21,w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 15) (nx := s9_x_2) (decHints s9_P 18 [802390081202897664,3877659]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 12 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 12) (nx := s9_x_3) (decHints s9_P 12 [196441185604656]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T := 9150891124380827390
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s10_QM : List Nat := [1,256,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 13 3 8 78536544841 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T := 574780672900204538
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s11_d_4 : List (List Nat) := [[w59,w2,w3,w1,w29],[w2,w3,w1,w29,w122]]
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 5 [132128]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 2 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 2) (nx := s11_x_4) (decHints s11_P 18 [144171698001813984,1970782]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T := 3182967604875373612
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32]
def s12_QM : List Nat := [1,2,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w3,w139],[w134,w1]]
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w3,w0,w1],[w4,w3,w1],[w13,w3,w1],[w14,w3,w1]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T := 3155945594787998668
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[1,3,2],false),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(65280,4,[1,2,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(3,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(3,[(3,0,2)]),(0,[(0,1,2)]),(1,[(0,2,1)]),(2,[]),(3,[]),(0,[(3,1,2)]),(1,[(3,2,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,8,9,11,13],[0,1,4,5,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,256,512,2048,8192]
def s13_QM : List Nat := [1,2,16,32,1024,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 13 13 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,0,1,2,3,9,10,13,7,8,5,6,11,12,14,15],[16,17,18]]
def s13_d_4 : List (List Nat) := [[w78,w2,w85,w3,w1]]
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [1]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w59,w3,w1,w29],[w66,w3,w1,w29],[w2,w85,w3,w1,w29],[w78,w2,w3,w1,w29],[w2,w3,w24,w29],[w48,w2,w3,w29]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 92 [4845928038069905377,9082083743117696544,8205685257800786209,1010834103736606976,3738049897288969735,7234017282210267989,35468809295999056]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 6 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 6) (nx := s13_x_5) (decHints s13_P 28 [6030903128098939169,13114600130672375142,7]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T := 3083886901221665484
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(43690,4,[1,3,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,512,2048,8192]
def s14_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T := 2016517502770355196
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[2,3,0],false),(65280,3,[2,1,0],true),(52275,4,[0,2,1],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,2,1)]),(2,[(0,0,2)]),(4,[]),(3,[(3,2,1)]),(2,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,1,0)]),(5,[]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096]
def s15_QM : List Nat := [1,2,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,6,14,15,4,5,16,7,17,18,19,11,8],[20,22,23,9,10,21,24,12,25,26,13,27,28]]
def s15_d_3 : List (List Nat) := [[w30,w3,w1,w29],[w111,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w59,w3,w1,w60,w29],[w78,w59,w3,w1,w29],[w48,w59,w3,w1,w29],[w66,w3,w1,w60,w29],[w78,w66,w3,w1,w29],[w48,w66,w3,w1,w29],[w125,w3,w1,w60,w29],[w126,w3,w1,w60,w29],[w78,w2,w1,w60,w29],[w48,w2,w3,w60,w29],[w2,w3,w1,w140,w29],[w62,w2,w3,w1,w29],[w2,w3,w1,w72,w29],[w35,w2,w3,w1,w29],[w2,w3,w141,w1,w29]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 10 [69558427984]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 15 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w59,w3,w1,w29],[w66,w3,w1,w29],[w2,w3,w1,w60,w29],[w2,w3,w1,w29,w58],[w78,w2,w3,w1,w29],[w2,w3,w1,w29,w27],[w48,w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 15) (nx := s15_x_4) (decHints s15_P 145 [10973134048999184864,12991279228791949281,6559970288827909297,1018695372726013968,14644374185340774067,3750989694905877571,12840889606641230884,3693856256267854782,3760858636449238962,14051530051699139084,4766975238470906801,34]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 7 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 7) (nx := s15_x_5) (decHints s15_P 26 [10547713245656911888,25652371236369187]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T := 13744632839234567870
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,128]
def s16_QM : List Nat := [1,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 3 6 2 4 1365 4095 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w14,w0],[w5,w8]]
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w2,w0,w1],[w5,w2,w1],[w2,w3,w8],[w14,w2,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 4 [272]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [12816]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 2012576792965946350
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (39321,4,[0,3,2],false) := mkEqSlice (src := 0) (dst := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(13107,4,[0,3,2],false),(39321,4,[0,3,2],false),(65280,3,[2,1,0],true)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1),(3,0,2)]),(0,[(3,0,1)]),(2,[]),(1,[(1,0,1)]),(3,[]),(1,[(3,0,2)]),(1,[]),(0,[]),(4,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s17_QM : List Nat := [1,16,1024,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,4,10,11,7,8,9,1,2,5,6,12]]
def s17_d_3 : List (List Nat) := [[w59,w0,w1,w29],[w66,w0,w1,w29]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 3 [2048]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w2,w0,w1,w29],[w59,w2,w3,w1,w29],[w66,w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 20 [151435746209563161,737795]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 26 [13219232589057757969,1691070943526929]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T := 3327647950551526958
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32]
def s18_QM : List Nat := [1,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w2,w3,w1]]
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T := 1934888513964743386
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (255,4,[1,0,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(255,4,[1,0,2],false),(65280,4,[0,1,2],false),(39321,4,[0,2,3],false),(52428,3,[0,2,3],false),(61680,3,[3,0,1],true)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(2,1,3)]),(1,[(0,1,2),(1,0,3)]),(0,[(0,1,0)]),(2,[]),(1,[]),(3,[]),(0,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(4,[]),(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s19_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[4,5,2,6,3,7,10,0,12,13,14,11,1,8,9,15],[16,17]]
def s19_d_3 : List (List Nat) := [[w142,w3,w1,w29],[w17,w20,w1,w29],[w142,w17,w1,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 3 [29111]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w12,w2,w3,w1,w29],[w13,w2,w3,w1,w29],[w14,w2,w3,w1,w29],[w2,w17,w3,w1,w29],[w2,w17,w1,w29],[w21,w2,w1,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 22 [6004162147155716162,992678193]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 6 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (decHints s19_P 28 [6578386876458681368,50138692486345057,526]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T := 3169456599831686140
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s20_B s12_B s12_L (by decide +kernel)
def s20_Z : List SliceD := [(13107,4,[0,2,3],false),(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(43690,5,[1,2,3],false),(65280,4,[1,2,0],true),(52275,4,[0,2,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(2,[]),(3,[]),(2,[(0,0,2)]),(4,[]),(0,[]),(3,[(1,0,1)]),(5,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,8,9,11,13],[0,1,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,256,512,2048,8192]
def s20_QM : List Nat := [1,2,1024,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 12 12 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,5,8,2,6,9,12,10,7,14,15,11,13,0,3,4],[16,17,18]]
def s20_d_3 : List (List Nat) := [[w30,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [43]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w59,w3,w1,w60,w29],[w125,w3,w1,w60,w29],[w78,w2,w1,w60,w29],[w48,w2,w3,w60,w29],[w2,w3,w1,w140,w29],[w2,w3,w1,w72,w29],[w2,w3,w141,w1,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 11 [1129409242444640]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 7 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w59,w3,w1,w29],[w2,w3,w1,w60,w29],[w78,w2,w3,w1,w29],[w48,w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 7) (nx := s20_x_4) (decHints s20_P 84 [2893601396020692960,3991442730314133877,2475749663086351121,3679641767457865739,13236928403285956898,4821470728294960]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 4 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w2,w3,w1,w29]]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 4) (nx := s20_x_5) (decHints s20_P 26 [12773339253765587008,11072847368529]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T := 1998398650652015868
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1426085120,4,[2,4,1],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (5570645,4,[2,1,4],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (4042322160,6,[3,4,1,0],true) := mkSlice (w := 4) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (3233857728,4,[3,4,0],true) := mkSlice (w := 6) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (572662306,4,[2,4,3],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (855651072,4,[2,4,0],false) := mkSlice (w := 8) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (4026593280,3,[4,1,0],true) := mkSlice (w := 12) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (4027576335,8,[0,1,2,4],false) := mkEqSlice (src := 2) (dst := 3) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (2576980377,6,[0,2,4,3],false) := mkEqSlice (src := 0) (dst := 1) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_13 : SliceProp true s21_R s21_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_14 : SliceProp true s21_R s21_T (1431655765,6,[2,3,4,1],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_15 : SliceProp true s21_R s21_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_16 : SliceProp true s21_R s21_T (4278255360,8,[0,1,2,4],false) := mkSlice (w := 8) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_17 : SliceProp true s21_R s21_T (3284386755,7,[0,4,3,1],false) := mkEqSlice (src := 1) (dst := 2) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_18 : SliceProp true s21_R s21_T (3435934515,5,[0,2,3,1],false) := mkEqSlice (src := 1) (dst := 4) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_19 : SliceProp true s21_R s21_T (4278190080,3,[2,1,0],true) := mkSlice (w := 24) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_20 : SliceProp true s21_R s21_T (4278190335,7,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_21 : SliceProp true s21_R s21_T (3422604288,4,[2,4,0],true) := mkSlice (w := 10) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_22 : SliceProp true s21_R s21_T (2779096485,6,[0,1,3,4],false) := mkEqSlice (src := 0) (dst := 2) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_23 : SliceProp true s21_R s21_T (4042264335,6,[1,0,2,3],false) := mkEqSlice (src := 2) (dst := 4) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_24 : SliceProp true s21_R s21_T (2857740885,7,[0,1,2,4],false) := mkEqSlice (src := 0) (dst := 3) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_25 : SliceProp true s21_R s21_T (3425946675,7,[0,2,4,1],false) := mkEqSlice (src := 1) (dst := 3) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(251662080,4,[0,1,4],false),(1426085120,4,[2,4,1],false),(2852170240,4,[1,2,4],false),(21845,4,[1,2,3],false),(5570645,4,[2,1,4],false),(4042322160,6,[3,4,1,0],true),(3233857728,4,[3,4,0],true),(572662306,4,[2,4,3],false),(4042260480,3,[3,1,0],true),(855651072,4,[2,4,0],false),(4026593280,3,[4,1,0],true),(4027576335,8,[0,1,2,4],false),(2576980377,6,[0,2,4,3],false),(65280,4,[0,1,2],false),(1431655765,6,[2,3,4,1],false),(983055,4,[0,1,4],false),(4278255360,8,[0,1,2,4],false),(3284386755,7,[0,4,3,1],false),(3435934515,5,[0,2,3,1],false),(4278190080,3,[2,1,0],true),(4278190335,7,[0,1,2,3],false),(3422604288,4,[2,4,0],true),(2779096485,6,[0,1,3,4],false),(4042264335,6,[1,0,2,3],false),(2857740885,7,[0,1,2,4],false),(3425946675,7,[0,2,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_25
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,2,0)]),(0,[(3,0,1)]),(4,[(3,1,0)]),(2,[(2,0,2)]),(5,[(3,3,2),(0,3,1)]),(4,[(1,1,0)]),(5,[(3,3,2),(3,3,1)]),(6,[]),(0,[(0,0,1)]),(5,[(3,3,2),(3,3,1),(3,5,0)]),(2,[(1,1,0)]),(7,[(3,2,0)]),(8,[]),(4,[(3,1,0),(1,3,2)]),(5,[(3,3,2),(3,3,0),(3,5,1)]),(9,[(2,0,2)]),(3,[(0,1,2)]),(7,[(0,0,2)]),(9,[(3,2,1)]),(10,[]),(0,[(3,0,2)]),(0,[(0,0,2),(3,3,1)]),(11,[(0,2,3),(1,2,3),(3,0,5),(1,6,4)]),(0,[(0,0,1),(3,3,2)]),(5,[(2,2,3)]),(4,[(1,0,2)]),(9,[]),(11,[(3,0,1),(3,4,3),(3,5,2)]),(11,[(3,0,1),(2,2,3),(1,5,4)]),(4,[]),(0,[(0,0,2)]),(11,[(3,0,1),(3,4,2),(3,0,3)]),(7,[(0,2,1)]),(3,[]),(12,[(0,0,2)]),(13,[(0,0,2)]),(7,[]),(9,[(0,2,0)]),(14,[(3,3,0)]),(15,[(3,0,1)]),(12,[(0,1,3)]),(11,[(3,0,1),(3,0,3),(3,5,2),(1,1,3)]),(13,[(3,0,1)]),(12,[(1,0,2),(0,3,4)]),(14,[(3,3,0),(1,4,2)]),(5,[(3,3,2),(0,3,0)]),(5,[(3,3,2),(3,3,0)]),(2,[(1,0,2)]),(16,[(3,0,1),(0,0,2),(1,1,3)]),(11,[(3,0,1),(1,1,3),(3,2,5)]),(15,[(0,0,2)]),(5,[(0,3,1),(3,4,2)]),(4,[(2,0,2)]),(17,[(0,0,1),(3,4,3),(0,3,2)]),(5,[(0,3,1)]),(5,[(3,3,1)]),(17,[(3,0,1),(0,3,2)]),(12,[(0,0,3)]),(5,[(3,3,1),(3,4,0)]),(17,[(0,0,1),(0,3,2)]),(17,[(3,0,1),(0,3,2),(1,4,5)]),(5,[(0,3,0),(3,4,2)]),(5,[(0,3,0)]),(5,[(3,3,0),(3,4,1)]),(16,[(2,1,3),(1,4,2)]),(5,[(0,0,1)]),(18,[(0,1,2)]),(16,[(1,1,3),(3,0,4),(2,2,3)]),(19,[]),(4,[(2,0,2),(1,3,1)]),(11,[(3,1,3),(1,4,2)]),(11,[(0,2,3),(1,2,3),(3,0,5)]),(11,[(0,2,3),(1,2,3),(0,1,5)]),(11,[(0,2,3),(1,2,3),(3,1,5)]),(11,[(0,2,3),(1,2,3),(3,4,5)]),(13,[]),(11,[(0,0,1),(3,4,3),(3,0,2)]),(11,[(0,0,1),(3,0,3),(3,5,2)]),(14,[(1,3,0)]),(16,[(3,0,1),(2,2,3)]),(16,[(0,0,1),(1,2,3),(3,4,5)]),(16,[(0,0,1),(2,2,3),(1,5,4)]),(15,[(0,0,1)]),(16,[(1,0,1),(2,1,2)]),(16,[(1,0,1),(1,1,2),(2,5,3)]),(14,[(0,3,0)]),(16,[(3,0,1),(2,2,3),(1,5,4)]),(11,[(3,0,1),(3,4,3)]),(11,[(3,0,1),(2,2,3)]),(11,[(3,0,1),(3,4,2)]),(20,[(3,0,3)]),(16,[(3,0,1),(0,0,2),(1,2,3)]),(14,[(2,3,0)]),(12,[(1,0,2)]),(11,[(3,0,1),(3,0,3)]),(16,[(3,0,1),(1,1,2),(2,5,3)]),(16,[(3,0,1),(1,1,3),(0,0,5)]),(21,[]),(11,[(3,0,1),(2,1,3)]),(16,[(3,0,1),(0,0,2)]),(16,[(3,0,1),(3,2,3)]),(16,[(3,0,1),(1,2,3),(3,4,5)]),(16,[(0,0,2),(3,4,1),(3,0,3)]),(16,[(0,0,2),(2,1,3),(1,5,4)]),(15,[]),(11,[(3,0,2),(3,4,1),(0,0,3)]),(16,[(3,0,2),(0,0,3),(3,5,1)]),(17,[(0,0,1),(3,4,3)]),(16,[(0,0,3),(1,1,2),(3,4,5)]),(16,[(0,0,3),(3,1,2),(1,5,4)]),(17,[(3,0,1)]),(16,[(0,0,3),(3,1,2),(1,5,3)]),(17,[(1,0,1),(0,3,2)]),(16,[(1,2,3),(3,0,4)]),(15,[(3,0,2)]),(3,[(2,1,2)]),(11,[(2,0,3),(3,1,2),(1,4,5)]),(17,[(2,0,1),(0,3,2)]),(11,[(3,0,3),(3,4,1)]),(16,[(3,0,3),(1,4,2)]),(16,[(3,0,3),(1,1,2),(3,4,5)]),(16,[(3,0,3),(3,1,2),(1,5,4)]),(17,[(0,0,1)]),(16,[(0,0,2),(3,0,3)]),(5,[(3,3,0)]),(18,[]),(16,[(3,0,2),(1,1,3)]),(16,[(0,0,2),(1,1,3)]),(11,[(1,1,3),(3,2,4)]),(22,[]),(11,[(2,1,3),(1,4,0)]),(16,[(3,1,2),(1,4,3)]),(5,[]),(20,[(3,2,3)]),(16,[(2,1,2),(1,4,3)]),(16,[(0,2,3),(1,2,3)]),(16,[(1,2,3),(0,0,4)]),(16,[(1,2,3),(0,1,4)]),(23,[(2,2,3)]),(16,[(1,2,3),(3,1,4)]),(14,[]),(16,[(0,0,1),(1,4,3)]),(12,[]),(16,[(0,0,1),(3,0,2)]),(16,[(0,0,1),(3,0,3)]),(16,[(3,0,1),(1,1,3)]),(16,[(3,0,1)]),(16,[(0,0,1),(1,2,3)]),(16,[(0,0,1),(2,2,3)]),(16,[(1,0,1),(2,1,3)]),(16,[(1,0,1),(2,4,3)]),(16,[(1,1,3),(3,0,4)]),(20,[]),(17,[]),(24,[]),(16,[(1,0,1),(2,2,3)]),(11,[(2,0,1),(1,4,3)]),(11,[(3,0,1)]),(16,[(3,0,1),(1,4,3)]),(16,[(3,0,1),(0,0,3)]),(16,[(3,0,1),(1,1,2)]),(16,[(3,0,1),(0,2,3)]),(16,[(3,0,1),(1,2,3)]),(25,[]),(16,[(0,0,2),(1,4,1)]),(11,[(0,0,2),(3,4,1)]),(11,[(0,0,2),(1,4,3)]),(16,[(3,0,3),(3,4,2)]),(16,[(0,0,2),(2,1,3)]),(16,[(0,0,2),(1,2,3)]),(11,[(2,1,3)]),(11,[(2,2,3)]),(11,[(3,0,2),(1,4,3)]),(16,[(3,0,2),(1,4,3)]),(11,[(3,0,2),(0,0,3)]),(16,[(3,0,2),(3,1,3)]),(16,[(0,0,3),(1,4,1)]),(16,[(0,0,3),(3,4,1)]),(11,[(0,0,3),(0,1,2)]),(16,[(0,0,3),(1,1,2)]),(16,[(0,0,3),(3,1,2)]),(16,[(3,0,3)]),(16,[(1,0,3),(1,1,2)]),(11,[(1,0,3)]),(17,[(1,0,1)]),(16,[(1,0,3),(3,1,2)]),(11,[(2,0,3),(0,1,2)]),(17,[(2,0,1)]),(16,[(2,0,3),(3,1,2)]),(11,[(3,0,3)]),(16,[(3,0,3),(1,1,2)]),(16,[(3,0,3),(3,1,2)]),(16,[(3,1,2)]),(16,[(1,1,2),(3,0,4)]),(11,[(0,1,3)]),(16,[(2,1,2)]),(16,[(1,1,2),(2,4,3)]),(17,[(0,3,2)]),(16,[(1,1,3),(0,0,4)]),(16,[(3,0,2)]),(16,[(0,0,2)]),(16,[(0,1,2)]),(16,[(3,2,3)]),(16,[(1,2,3)]),(16,[(0,2,3)]),(23,[]),(16,[(0,0,1)]),(16,[(1,0,1)]),(16,[(2,0,1)]),(11,[]),(16,[(1,0,2)]),(16,[(0,0,3)]),(16,[(1,0,3)]),(16,[(2,0,3)]),(16,[(1,1,2)]),(16,[(2,1,3)]),(16,[(0,1,3)]),(16,[(3,1,3)]),(16,[(1,1,3)]),(16,[(2,2,3)]),(16,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15,16,17,19,20,21,23,24,25,27,28],[0,1,8,9,14,18,22,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456]
def s21_QM : List Nat := [1,2,256,512,16384,262144,4194304,67108864,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 224 224 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,10,2,15,1,36,3,19,29,14,20,32,5,7,39,22],[4,135,8,143,27,13,18,78,6,23,57,58,67,107,100,42],[9,33,11,71,54,41,28,35,55,149,16,38,81,116,61,156],[12,228,224,229,122,227,230,238,245,24,47,232,234,236,240,250],[148,239,241,243,246,249,277,45,335,349,368,402,420,421,82,225],[231,237,242,244,226,269,293,331,345,348,351,370,373,65,68,466],[88,113,184,206,31,251,252,254,258,275,276,278,287,309,318,326],[350,352,353,354,355,360,363,375,377,379,382,406,412,212,248,37],[257,260,262,265,272,274,279,284,306,311,312,319,325,332,341,356],[357,361,362,369,426,442,460,95,132,154,173,221,233,235,259,261],[264,271,281,282,283,290,292,294,295,301,302,303,316,320,322,329],[330,338,339,342,344,346,59,366,371,372,374,376,383,386,388,389],[390,391,392,401,403,415,424,433,434,438,439,440,441,444,464,465],[467,89,554,134,145,157,200,26,255,268,285,288,289,296,298,307],[308,310,313,323,324,327,328,333,334,336,337,340,343,364,365,367],[378,380,62,398,405,407,410,416,417,422,425,431,432,437,443,446],[452,455,456,457,458,459,469,470,471,358,512]]
def s21_d_2 : List (List Nat) := [[w143,w5,w144]]
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w145,w5,w146,w147],[w148,w149,w24,w147],[w5,w150,w24,w147],[w151,w152,w153,w24],[w143,w5,w154,w147],[w5,w155,w1,w147],[w154,w153,w3,w147],[w145,w5,w156,w147],[w5,w155,w156,w147],[w5,w157,w24,w147],[w158,w145,w5,w159],[w5,w152,w24,w160],[w5,w161,w24,w147],[w143,w5,w162,w24],[w5,w144,w60,w147],[w143,w5,w163,w164],[w5,w165,w24,w147],[w143,w5,w166,w24],[w5,w165,w166,w24],[w143,w167,w5,w168],[w143,w2,w169,w24],[w145,w5,w166,w1],[w170,w163,w153,w147],[w166,w153,w3,w24],[w143,w144,w2,w3],[w171,w172,w24,w147],[w167,w173,w172,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 2 [7805]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 27 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w174,w2,w3,w24,w147],[w143,w175,w2,w3,w24],[w176,w2,w3,w24,w147],[w175,w2,w3,w24,w177],[w158,w178,w2,w3,w24],[w2,w179,w24,w60,w147],[w143,w2,w0,w24,w164],[w2,w0,w24,w180,w147],[w143,w167,w2,w0,w24],[w170,w2,w181,w1,w147],[w182,w2,w0,w24,w147],[w183,w26,w2,w3,w147],[w184,w2,w3,w24,w147],[w185,w2,w186,w3,w24],[w5,w187,w3,w24,w147],[w188,w2,w19,w3,w147],[w2,w186,w3,w24,w189],[w5,w152,w3,w24,w189],[w145,w5,w2,w19,w147],[w188,w5,w2,w60,w147],[w143,w5,w2,w24,w190],[w191,w5,w2,w24,w147],[w192,w5,w2,w1,w147],[w193,w194,w3,w1,w147],[w193,w194,w3,w1,w190],[w188,w21,w2,w3,w147],[w5,w195,w2,w24,w147],[w143,w5,w2,w186,w24],[w195,w2,w3,w24,w147],[w143,w2,w186,w3,w24],[w2,w196,w3,w24,w147],[w2,w186,w3,w24,w177],[w5,w197,w198,w1,w147],[w5,w198,w24,w1,w147],[w5,w199,w24,w60,w147],[w5,w200,w1,w147,w201],[w5,w146,w24,w147,w201],[w151,w5,w146,w24,w147],[w5,w149,w3,w24,w147],[w148,w149,w1,w29,w147],[w5,w149,w24,w147],[w143,w5,w152,w24,w147],[w5,w150,w1,w29,w147],[w5,w152,w3,w24,w177],[w145,w5,w152,w1,w147],[w151,w5,w152,w24,w202],[w151,w152,w153,w1,w29],[w152,w153,w3,w24,w147],[w5,w203,w3,w24,w147],[w5,w204,w3,w24,w147],[w5,w152,w205,w24,w147],[w5,w154,w60,w147],[w5,w154,w1,w147,w201],[w5,w154,w3,w147,w202],[w143,w5,w156,w29,w147],[w5,w156,w24,w147,w201],[w156,w153,w3,w29,w147],[w5,w154,w206,w147],[w5,w154,w156,w147,w201],[w5,w207,w156,w29,w147],[w5,w156,w208,w147,w201],[w143,w5,w209,w1,w147],[w5,w210,w1,w147,w201],[w209,w153,w3,w1,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 27) (nx := s21_x_3) (decHints s21_P 51 [3133902128426656832,6655330118664303647,13956903378817308625,15840805681567749559,10788314318598436565,21346837060349277]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w5,w211,w212,w1,w147],[w5,w212,w24,w147],[w143,w5,w159,w24,w147],[w5,w157,w1,w29,w147],[w145,w5,w159,w1,w147],[w158,w5,w159,w24,w201],[w5,w213,w24,w1,w147],[w159,w153,w3,w24,w147],[w5,w159,w205,w24,w147],[w5,w152,w1,w29,w160],[w5,w2,w24,w147,w160],[w5,w214,w24,w60,w147],[w5,w215,w24,w147],[w5,w162,w24,w60,w147],[w5,w163,w60,w147,w164],[w143,w5,w163,w24,w147],[w5,w216,w24,w147],[w5,w166,w24,w60,w147],[w5,w166,w24,w60],[w167,w5,w168,w60,w147],[w143,w5,w168,w24,w147],[w2,w169,w24,w60,w147],[w143,w5,w2,w24,w164],[w143,w167,w5,w2,w24],[w143,w5,w217,w24,w147],[w143,w5,w218,w24,w147],[w143,w5,w219,w1,w147],[w5,w220,w24,w1,w147],[w145,w5,w163,w1,w147],[w5,w39,w24,w147,w201],[w5,w166,w24,w1,w201],[w5,w221,w24,w1,w147],[w145,w5,w168,w1,w147],[w145,w5,w222,w1,w147],[w145,w5,w223,w1,w147],[w158,w145,w5,w2,w147],[w184,w2,w24,w147,w201],[w5,w224,w24,w1,w147],[w151,w2,w153,w24,w147],[w151,w184,w2,w24,w147],[w225,w2,w3,w24,w147],[w170,w5,w162,w1,w147],[w5,w163,w1,w147,w226],[w170,w5,w163,w147,w202],[w5,w144,w3,w1,w147],[w163,w153,w3,w24,w147],[w5,w227,w3,w24,w147],[w5,w166,w3,w24,w202],[w5,w166,w228,w24,w1],[w168,w153,w3,w24,w147],[w5,w229,w3,w24,w147],[w170,w2,w153,w24,w147],[w182,w5,w2,w24,w147],[w184,w2,w3,w24,w164],[w167,w184,w2,w3,w24],[w158,w2,w3,w230,w147],[w5,w231,w205,w24,w147],[w5,w232,w205,w24,w147],[w5,w233,w2,w24,w147],[w234,w11,w2,w1,w147],[w143,w235,w2,w24,w147],[w235,w2,w24,w147,w177],[w145,w235,w2,w1,w147],[w236,w235,w2,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 27) (nx := s21_x_3) (decHints s21_P 92 [3129205217505139627,3584039634863464333,1953255036460792923,14797609437817166716,12341095489102476815,13958642135981035355,13532637069050973687,17618353389210499087,15480798329695641473,15767401215971888637,1088982227566835128,1008191762000186873,412377408701591825,16475]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_2 : List (List Nat) := [[w235,w2,w205,w24,w147],[w235,w2,w196,w24,w147],[w235,w195,w2,w24,w147],[w146,w237,w3,w24,w147],[w145,w146,w2,w3,w147],[w21,w238,w3,w24,w147],[w239,w2,w3,w24,w147],[w239,w2,w3,w24,w177],[w151,w236,w152,w2,w24],[w240,w2,w3,w24,w147],[w2,w241,w205,w24,w147],[w236,w2,w3,w242,w147],[w236,w2,w3,w243,w147],[w2,w3,w205,w243,w147],[w236,w244,w2,w24,w147],[w244,w2,w205,w24,w147],[w143,w154,w2,w3,w147],[w155,w2,w3,w1,w147],[w236,w154,w2,w3,w147],[w145,w156,w2,w3,w147],[w154,w125,w3,w206,w147],[w154,w2,w206,w147,w201],[w155,w156,w2,w3,w147],[w163,w212,w3,w24,w147],[w143,w2,w3,w245,w147],[w159,w215,w3,w24,w147],[w246,w2,w3,w24,w147],[w159,w2,w3,w24,w247],[w2,w3,w245,w147,w177],[w248,w2,w3,w24,w147],[w158,w2,w3,w245,w201],[w158,w145,w159,w2,w3],[w249,w2,w3,w1,w147],[w250,w3,w245,w147],[w158,w173,w3,w245,w147],[w2,w251,w3,w245,w147],[w236,w2,w3,w245,w147],[w2,w3,w205,w245,w147],[w143,w252,w2,w24,w147],[w161,w2,w3,w24,w147],[w143,w162,w2,w3,w24],[w144,w2,w3,w60,w147],[w143,w163,w2,w3,w164],[w143,w2,w253,w24,w147],[w254,w2,w3,w24,w147],[w165,w2,w3,w24,w147],[w143,w2,w166,w3,w24],[w165,w2,w166,w3,w24],[w168,w2,w3,w180,w147],[w143,w167,w168,w2,w3],[w167,w255,w2,w3,w147],[w2,w256,w3,w24,w147],[w143,w257,w2,w3,w24],[w143,w2,w3,w24,w258],[w259,w3,w24,w147],[w171,w3,w24,w147],[w143,w260,w2,w3,w147],[w2,w3,w261,w147,w177],[w2,w3,w24,w262,w177],[w2,w3,w24,w258,w177],[w2,w3,w24,w263,w147],[w21,w2,w3,w262,w164],[w255,w2,w24,w258,w147],[w167,w21,w173,w3,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 27) (nx := s21_x_3) (decHints s21_P 44 [13051159936418841213,5427134393366915845,1090626135268856031,1095768132062896626,3817842411184271606,5425618884056561679]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_3 : List (List Nat) := [[w158,w264,w3,w24,w147],[w265,w3,w24,w266,w147],[w158,w167,w237,w3,w24],[w237,w267,w3,w24,w147],[w145,w252,w2,w1,w147],[w145,w2,w166,w3,w1],[w145,w268,w2,w3,w147],[w158,w269,w2,w3,w147],[w2,w270,w205,w24,w147],[w271,w2,w3,w24,w147],[w151,w272,w2,w3,w24],[w2,w273,w3,w24,w147],[w158,w274,w173,w3,w24],[w2,w275,w3,w24,w147],[w236,w252,w2,w24,w147],[w252,w2,w275,w24,w147],[w163,w2,w3,w276,w147],[w170,w236,w163,w2,w147],[w173,w144,w3,w1,w147],[w277,w2,w3,w24,w147],[w2,w278,w3,w24,w147],[w2,w253,w205,w24,w147],[w236,w2,w3,w24,w279],[w280,w3,w1,w262,w147],[w2,w3,w1,w262,w226],[w236,w2,w3,w24,w262],[w158,w281,w280,w3,w147],[w2,w3,w1,w282,w147],[w283,w2,w3,w24,w147],[w236,w284,w2,w24,w147],[w236,w2,w3,w24,w285],[w236,w2,w166,w3,w24],[w286,w2,w3,w24,w147],[w287,w3,w24,w147,w288],[w287,w286,w3,w24,w147],[w289,w2,w3,w1,w147],[w170,w272,w2,w3,w147],[w290,w236,w2,w24,w147],[w173,w3,w1,w291,w147],[w173,w3,w1,w291,w164],[w292,w173,w3,w293,w1],[w294,w3,w205,w24,w147],[w173,w172,w24,w147,w164],[w167,w173,w250,w3,w147],[w158,w292,w173,w3,w24],[w173,w203,w3,w24,w164],[w173,w172,w24,w147],[w173,w203,w3,w24,w147],[w173,w3,w205,w24,w147],[w2,w295,w205,w24,w147],[w236,w2,w296,w24,w147],[w236,w2,w297,w24,w147],[w272,w2,w297,w3,w24],[w2,w297,w205,w24,w147],[w298,w2,w205,w24,w147],[w299,w2,w205,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 27) (nx := s21_x_3) (decHints s21_P 35 [5425467223865937922,16076702303065849521,8362942683840461072,3751476030858727339,2]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := ((s21_d_4_0 ++ s21_d_4_1) ++ (s21_d_4_2 ++ s21_d_4_3))
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append s21_l_4_0 s21_l_4_1) (LevelN_append s21_l_4_2 s21_l_4_3))
def s21_x_4 := toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4 : 248 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w2,w3,w24,w147,w300],[w159,w10,w3,w24,w147],[w21,w2,w3,w24,w147,w301],[w158,w2,w3,w24,w301],[w14,w175,w3,w24,w1,w147],[w174,w2,w3,w1,w29,w147],[w175,w2,w3,w24,w60,w147],[w143,w175,w2,w3,w1,w29],[w176,w2,w3,w1,w29,w147],[w175,w2,w3,w1,w29,w177],[w21,w175,w2,w3,w24,w147],[w158,w175,w2,w3,w24,w1],[w158,w175,w2,w3,w24],[w158,w178,w2,w3,w1,w29],[w12,w156,w3,w24,w147],[w12,w154,w156,w3,w147],[w302,w12,w3,w1,w147],[w303,w2,w3,w24,w147],[w143,w12,w2,w3,w24,w147],[w2,w304,w3,w24,w147],[w12,w2,w3,w24,w147,w177],[w305,w2,w3,w24,w147],[w306,w2,w3,w24,w1,w147],[w158,w306,w2,w3,w24,w147],[w306,w2,w3,w24,w147],[w158,w12,w231,w3,w24,w147],[w2,w0,w24,w60,w147,w164],[w167,w2,w0,w24,w60,w147],[w143,w2,w0,w24,w147],[w2,w0,w24,w307,w1,w147],[w151,w158,w2,w0,w24,w147],[w151,w2,w308,w1,w29,w147],[w2,w3,w309,w24,w1,w164],[w310,w167,w2,w3,w24,w1],[w2,w0,w24,w1,w147,w226],[w170,w167,w2,w0,w1,w147],[w158,w170,w2,w0,w24,w147],[w158,w26,w2,w3,w24,w147],[w26,w2,w3,w1,w147,w311],[w26,w2,w3,w1,w312,w147],[w158,w26,w2,w3,w147],[w2,w3,w179,w24,w1,w147],[w158,w2,w3,w0,w24,w164],[w2,w3,w181,w24,w1,w147],[w158,w167,w2,w3,w0,w24],[w158,w2,w313,w0,w24,w147],[w158,w2,w3,w308,w24,w147],[w158,w314,w2,w3,w24,w147],[w315,w2,w3,w56,w29,w147],[w184,w2,w3,w1,w29,w147],[w2,w186,w3,w24,w56,w147],[w185,w2,w186,w3,w1,w29],[w5,w146,w3,w56,w29,w147],[w5,w187,w3,w1,w29,w147],[w5,w152,w3,w24,w56,w147],[w5,w163,w3,w24,w56,w147],[w185,w5,w2,w3,w24,w147],[w2,w19,w3,w24,w147,w190],[w2,w186,w3,w1,w29,w189],[w2,w19,w186,w3,w24,w147],[w5,w152,w3,w1,w29,w189],[w5,w152,w19,w3,w24,w147],[w5,w2,w3,w24,w147,w189],[w316,w5,w2,w3,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 247 [4748764542003229155,16390589929680281140,2252353773061840752,17810519406064538100,15897647274293423561,16320045026872818806,97709316945444001,15743277370868707872,1950534844256852791,12804635622274939438,8154631326762511665,14394638537185099851,14395599164551492279,13653534022968001287,12761039635645329793,16212995011401027097,2644934628887500530,12682893621408436847,10591921923855226612,15039242511303256955,10589574750463136188,12158516104131344,1959329798462436879,3527287120821186810,1153590289821995]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w5,w2,w19,w24,w147,w201],[w2,w19,w3,w24,w31,w147],[w5,w2,w19,w24,w317,w147],[w152,w19,w3,w24,w147],[w152,w19,w3,w29,w147,w202],[w159,w19,w3,w24,w147],[w159,w19,w3,w29,w147,w202],[w2,w3,w24,w147,w189],[w2,w3,w1,w318,w147],[w5,w319,w3,w1,w29,w190],[w5,w2,w24,w60,w147,w190],[w5,w2,w320,w60,w29,w147],[w143,w5,w2,w1,w29,w190],[w191,w5,w2,w1,w29,w147],[w5,w2,w1,w60,w321,w147],[w5,w2,w1,w321,w147,w201],[w188,w5,w2,w3,w1,w147],[w322,w5,w2,w3,w1,w147],[w194,w3,w1,w29,w147],[w194,w3,w1,w29,w190],[w159,w3,w24,w1,w190],[w159,w3,w1,w321,w190],[w237,w3,w1,w321,w147],[w21,w2,w3,w24,w147,w190],[w167,w2,w3,w24,w1,w190],[w188,w2,w3,w1,w147],[w315,w5,w2,w3,w24,w147],[w5,w195,w2,w1,w29,w147],[w5,w2,w186,w24,w60,w147],[w143,w5,w2,w186,w1,w29],[w14,w186,w3,w24,w1,w147],[w195,w2,w3,w1,w29,w147],[w2,w186,w3,w24,w60,w147],[w143,w2,w186,w3,w1,w29],[w2,w196,w3,w1,w29,w147],[w2,w186,w3,w1,w29,w177],[w21,w2,w186,w3,w24,w147],[w168,w186,w3,w24,w1,w147],[w2,w186,w3,w24,w1,w164],[w5,w323,w3,w1,w147],[w5,w319,w3,w24,w1,w147],[w5,w324,w1,w29,w147],[w5,w198,w1,w29,w147],[w151,w5,w13,w24,w1,w147],[w5,w325,w3,w24,w1,w147],[w5,w326,w1,w29,w147],[w5,w199,w1,w60,w29,w147],[w5,w199,w1,w29,w147,w201],[w5,w3,w200,w199,w1,w147],[w5,w3,w200,w1,w147],[w5,w3,w199,w24,w1,w147],[w5,w146,w1,w29,w147,w201],[w151,w5,w146,w1,w29,w147],[w5,w146,w3,w24,w147],[w5,w149,w3,w1,w29,w147],[w5,w152,w3,w24,w60,w147],[w5,w149,w1,w29,w147],[w5,w152,w24,w60,w147],[w143,w5,w152,w1,w29,w147],[w5,w327,w1,w29,w147],[w5,w152,w1,w29,w147,w328],[w5,w152,w3,w1,w29,w177],[w21,w5,w152,w3,w24,w147],[w5,w152,w24,w1,w147,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 299 [12803909791980137243,14066643459375227314,6636949198328684982,4594270713844511546,2353736804751977262,9293091157213673248,7914093346238412831,1108152983541583739,4968087088295442008,11759991757190870261,16293520095318237986,3521991861692654432,17368465336721145931,18027699244645821248,12894570697694821026,11512032836362039519,8192287535342338813,2185888292686266894,6031521727688104994,1005797511785349599,11724472004595963266,15200997592710492513,13123740051229077349,1564363993161419840,1021020734122999087,6563350243576147931,13208876679691652894,1021033014593277713,1980408400981618555,8010631787549776683,17489649656130815925,12876832246959398020,13094140058315113922,3164335524663008754]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w5,w152,w1,w208,w147,w201],[w151,w5,w152,w24,w1,w147],[w151,w5,w152,w1,w29,w202],[w5,w152,w3,w24,w147,w202],[w158,w5,w152,w3,w24,w147],[w152,w153,w3,w1,w29,w147],[w5,w203,w3,w1,w29,w147],[w5,w204,w3,w1,w29,w147],[w5,w152,w205,w1,w29,w147],[w5,w154,w3,w1,w147],[w5,w156,w60,w29,w147],[w5,w156,w1,w29,w147,w201],[w5,w156,w3,w24,w147],[w5,w156,w3,w29,w147,w202],[w5,w156,w206,w29,w147],[w5,w154,w156,w3,w147],[w5,w156,w29,w147,w201],[w5,w209,w1,w60,w147],[w5,w209,w1,w147,w201],[w5,w209,w3,w1,w147,w202],[w5,w212,w1,w29,w147],[w5,w159,w24,w60,w147],[w143,w5,w159,w1,w29,w147],[w5,w159,w24,w1,w147,w201],[w158,w5,w159,w1,w29,w201],[w5,w159,w1,w208,w147,w201],[w5,w159,w24,w1,w317,w147],[w5,w159,w3,w24,w147,w202],[w158,w5,w159,w3,w24,w147],[w159,w153,w3,w1,w29,w147],[w5,w159,w205,w1,w29,w147],[w5,w163,w3,w24,w60,w147],[w143,w5,w2,w3,w24,w147],[w5,w2,w1,w29,w147,w160],[w5,w2,w304,w24,w147],[w5,w2,w24,w31,w60,w147],[w5,w163,w24,w60,w147],[w5,w168,w24,w60,w147],[w5,w2,w24,w60,w147,w164],[w167,w5,w2,w24,w60,w147],[w143,w5,w2,w24,w147],[w143,w5,w217,w1,w29,w147],[w143,w5,w218,w1,w29,w147],[w5,w329,w1,w29,w147,w328],[w5,w2,w3,w24,w147,w177],[w21,w2,w3,w24,w31,w147],[w5,w163,w24,w1,w147,w201],[w5,w168,w24,w1,w147,w201],[w145,w5,w2,w24,w1,w147],[w145,w5,w2,w1,w147],[w158,w5,w2,w24,w147,w201],[w184,w2,w1,w29,w147,w201],[w5,w2,w24,w307,w1,w147],[w151,w5,w163,w24,w1,w147],[w151,w5,w2,w24,w147,w202],[w151,w158,w5,w2,w24,w147],[w151,w2,w153,w1,w29,w147],[w151,w184,w2,w1,w29,w147],[w168,w3,w1,w31,w147],[w158,w2,w3,w24,w31,w147],[w158,w330,w2,w3,w24,w147],[w5,w3,w214,w24,w1,w147],[w5,w162,w3,w24,w1,w147],[w170,w5,w163,w1,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 454 [18023202242095538124,17964602107318624285,4691148896795306913,7789344902977815007,1957463922778770209,6621124581977185058,13099482281187159899,6655013904713102789,18108794825162579035,1564931473979261453,3077354606127592881,12847745390156976607,13094056879772252106,2864537869643789509,12751297719425885618,13983105575402631003,12366246927744462684,16561345232191060829,1287960220695722482,17383659108814405886,1056962408269089712,6636892659580448604,12347651555848819036,17711168345760291755,17709777785958660890,17508429620624436134,6679396179514358607,1008263019357740892,17516131104373599202,10733023565541216214,9303858151850971823,3095316216994021695,16082700820146794779,3106098011681398256,17603076576915626795,16090149100982099258,16552911963080211233,16642414851678998000,3521634549910003547,13241064192962791408,16550783464753721573,12635857819826068976,8008520220628159988,13486991121313150911,18325000970715233195,12879090397805010240,17703377431336972562,16069967512438730628,4440326889377430065,6557842153964174383,9201731389687269979,6860094048640896497,9158055210124257264,1454907954470067698,12617801831571463950,12649194847151561464,12695893233738364073,12319486425585101693,2716421491278224887,2843377416984470091,13092563054061008304,16642066290590212005,11942039328343308891,100888588787291]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_3 : List (List Nat) := [[w5,w163,w3,w1,w147,w164],[w5,w163,w3,w24,w147,w202],[w5,w166,w3,w24,w1,w147],[w5,w166,w3,w24,w1],[w167,w5,w168,w3,w1,w147],[w5,w168,w3,w24,w147,w202],[w158,w5,w2,w24,w317,w147],[w331,w5,w2,w24,w1,w147],[w5,w2,w24,w1,w147,w226],[w170,w167,w5,w2,w1,w147],[w170,w5,w2,w24,w147,w202],[w158,w170,w5,w2,w24,w147],[w2,w169,w3,w24,w1,w147],[w158,w5,w2,w3,w24,w164],[w332,w2,w3,w24,w1,w147],[w158,w167,w5,w2,w3,w24],[w5,w2,w153,w3,w24,w147],[w2,w153,w3,w24,w147],[w184,w2,w3,w24,w1,w147],[w158,w184,w2,w3,w24,w147],[w5,w184,w2,w3,w24,w147],[w184,w2,w3,w24,w147],[w158,w333,w2,w3,w24,w147],[w158,w5,w231,w3,w24,w147],[w158,w5,w232,w3,w24,w147],[w158,w5,w2,w205,w24,w147],[w5,w2,w205,w24,w147],[w158,w5,w2,w313,w24,w147],[w5,w231,w205,w1,w29,w147],[w5,w232,w205,w1,w29,w147],[w5,w232,w313,w1,w29,w147],[w5,w233,w2,w1,w29,w147],[w11,w2,w24,w1,w147,w334],[w11,w2,w1,w335,w147,w334],[w11,w159,w24,w1,w147],[w244,w13,w3,w24,w1,w147],[w13,w3,w1,w245,w147],[w197,w198,w2,w3,w1,w147],[w198,w2,w3,w24,w1,w147],[w13,w270,w3,w24,w1,w147],[w135,w152,w3,w24,w1,w147],[w336,w3,w1,w29,w147],[w337,w3,w1,w338,w147],[w339,w2,w3,w1,w338,w147],[w235,w14,w24,w1,w147],[w152,w326,w3,w1,w29,w147],[w14,w3,w1,w245,w147],[w158,w2,w340,w24,w147],[w235,w2,w24,w60,w147],[w143,w235,w2,w1,w29,w147],[w235,w2,w1,w29,w147,w177],[w21,w235,w2,w24,w1,w147],[w21,w235,w2,w24,w147],[w235,w2,w24,w1,w147,w201],[w235,w2,w341,w1,w29,w147],[w235,w2,w1,w208,w147,w201],[w235,w2,w3,w24,w147,w202],[w158,w235,w2,w3,w24,w147],[w236,w235,w2,w1,w29,w147],[w235,w2,w205,w1,w29,w147],[w235,w2,w24,w342,w147],[w158,w235,w2,w342,w29,w147],[w235,w2,w343,w24,w1,w147],[w235,w2,w343,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 316 [14624800934746610471,17703934968769534705,1956177488023327517,6602529653899833122,17807900820439940431,16098113638135804234,3104288008358531376,2267547775317815473,4540389585753672700,9152074596272322034,18085522747310649608,13022634596495717999,13092531735743107076,12635793315374039301,2015694569175231225,9151545273066553088,1239334436258042361,12879082357542312795,17352925164372426777,14700518093998869159,16462276114150853830,2876475418453374401,5704811682700681335,12817862821747641253,15691354859179746097,1459477037988651966,13957420195473618718,2297391928693548985,8899972656463077630,11825919921210920772,13669694865024565019,17436191935303566913,18383556299938794287,13406789051129494371,13410484785980087447,3521780773308971463,8]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_4 : List (List Nat) := [[w235,w2,w343,w29,w147,w202],[w158,w235,w2,w343,w29,w147],[w235,w2,w24,w147,w202],[w158,w235,w2,w24,w1,w147],[w158,w235,w2,w24,w147],[w235,w2,w196,w1,w29,w147],[w235,w195,w2,w1,w29,w147],[w146,w237,w3,w1,w29,w147],[w146,w2,w3,w24,w147,w201],[w151,w146,w2,w3,w24,w147],[w21,w238,w3,w1,w29,w147],[w238,w3,w24,w1,w147],[w21,w152,w3,w24,w147,w344],[w149,w2,w3,w24,w147],[w143,w152,w2,w3,w24,w147],[w2,w345,w3,w24,w1,w147],[w2,w345,w3,w24,w147],[w152,w137,w3,w24,w1,w147],[w152,w2,w3,w24,w147,w177],[w152,w2,w3,w24,w1,w177],[w152,w2,w3,w24,w177],[w237,w152,w3,w1,w208,w147],[w237,w152,w3,w24,w1,w147],[w145,w152,w2,w3,w1,w147],[w210,w2,w346,w3,w1,w147],[w2,w346,w3,w24,w1,w147],[w152,w2,w3,w24,w347,w147],[w151,w152,w2,w3,w24,w202],[w151,w236,w152,w2,w1,w29],[w203,w2,w3,w24,w147],[w236,w152,w2,w3,w24,w147],[w158,w2,w204,w3,w24,w147],[w2,w204,w3,w24,w147],[w152,w2,w3,w205,w24,w147],[w348,w2,w204,w3,w1,w147],[w349,w2,w3,w24,w147,w344],[w350,w21,w2,w3,w24,w147],[w173,w3,w24,w1,w147],[w236,w2,w3,w24,w147,w344],[w2,w3,w205,w24,w147,w344],[w2,w241,w24,w60,w147],[w2,w241,w3,w24,w147,w202],[w158,w2,w241,w3,w24,w147],[w240,w2,w3,w1,w29,w147],[w2,w241,w205,w1,w29,w147],[w159,w3,w242,w1,w147],[w2,w3,w242,w60,w147],[w2,w3,w242,w147,w202],[w236,w2,w3,w351,w29,w147],[w159,w3,w1,w352,w201],[w353,w159,w3,w1,w147],[w126,w3,w1,w352,w147],[w237,w3,w1,w352,w147],[w270,w3,w1,w352,w147],[w337,w3,w1,w352,w147],[w236,w2,w3,w1,w352,w147],[w354,w159,w3,w1,w29,w147],[w355,w21,w159,w3,w24,w147],[w2,w17,w3,w243,w1,w147],[w2,w3,w243,w60,w147],[w354,w2,w3,w24,w1,w147],[w355,w2,w3,w24,w177],[w21,w2,w3,w243,w1,w147],[w21,w2,w3,w243,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 359 [14539797142343279033,16105991359182958811,4575040221334489136,4559418545875682295,8599047821375856393,18121172018748741107,1348748582161608827,12933066368371068539,7789966207445156071,12804500932129309700,1347051353602524225,3949586509622410767,14663715992900607939,18229502553353100799,6048696309904755905,5098934553571968497,117378040363426015,12944464905199811836,3741217297549893919,11817198168498698172,8147538887784071475,4544136479090226028,2555541484174257942,13236943397008391722,12914488859856418738,6874164795580573170,3694205048382240631,16357127586174930555,220125797861614449,3919009963177623310,15223551250118479134,3765610945849964064,18104204644663288780,8877073215300299605,2162625099871748323,56604183478499]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_5 : List (List Nat) := [[w2,w3,w243,w147,w202],[w158,w2,w3,w243,w147],[w355,w236,w2,w3,w24,w147],[w355,w2,w3,w205,w24,w147],[w244,w163,w3,w24,w1,w147],[w244,w2,w3,w24,w147,w202],[w158,w244,w2,w3,w24,w147],[w236,w244,w2,w1,w29,w147],[w244,w2,w205,w1,w29,w147],[w154,w156,w2,w3,w356,w147],[w154,w2,w3,w356,w147],[w156,w2,w3,w1,w245,w147],[w2,w3,w1,w245,w147],[w156,w2,w3,w24,w245,w147],[w156,w2,w3,w245,w147],[w154,w156,w2,w3,w245,w147],[w154,w2,w3,w60,w147],[w154,w2,w3,w1,w147,w201],[w154,w2,w3,w147,w202],[w143,w156,w2,w3,w29,w147],[w156,w2,w3,w24,w147,w201],[w236,w156,w2,w3,w29,w147],[w154,w2,w3,w206,w147],[w156,w125,w3,w206,w29,w147],[w156,w2,w206,w29,w147,w201],[w154,w156,w2,w3,w147,w201],[w207,w156,w2,w3,w29,w147],[w156,w2,w3,w208,w147,w201],[w143,w209,w2,w3,w1,w147],[w210,w2,w3,w1,w147,w201],[w236,w209,w2,w3,w1,w147],[w211,w212,w2,w3,w1,w147],[w212,w2,w3,w24,w147],[w2,w3,w245,w60,w147],[w159,w163,w3,w24,w60,w147],[w349,w159,w2,w3,w24,w147],[w143,w159,w2,w3,w24,w147],[w357,w2,w3,w24,w1,w147],[w357,w2,w3,w24,w147],[w159,w2,w3,w24,w147,w177],[w21,w2,w3,w1,w245,w147],[w21,w2,w3,w24,w245,w147],[w21,w2,w3,w245,w147],[w2,w346,w3,w1,w208,w147],[w2,w3,w1,w245,w147,w201],[w145,w159,w2,w3,w1,w147],[w158,w159,w2,w3,w24,w201],[w358,w159,w2,w3,w1,w147],[w163,w3,w1,w245,w147],[w158,w2,w3,w24,w245,w147],[w173,w3,w1,w245,w147],[w359,w2,w3,w1,w245,w147],[w2,w3,w245,w147,w202],[w158,w2,w3,w1,w245,w147],[w158,w2,w3,w245,w147],[w252,w159,w24,w1,w147],[w168,w159,w3,w24,w147,w202],[w213,w2,w3,w24,w1,w147],[w158,w159,w2,w3,w24,w164],[w236,w159,w2,w3,w24,w147],[w158,w203,w2,w3,w24,w147],[w159,w2,w3,w205,w24,w147],[w126,w3,w1,w360,w147],[w126,w361,w362,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 417 [1023371608001868003,270064181480518335,5472011845086685994,2814229845410348919,8246093597892454951,8074434552535884002,2819507491906922274,11594439183965824798,6849710312932228655,1112617822789038840,4607446302383226235,7122425389039758096,8573353594417184815,18378976366809886335,12947869784208464871,17311013431239032938,14730235990991972230,14730731081986732272,3513000818494156610,12302349921737615872,11870005046836195759,13449079221334293067,15274736541882076052,5840588500507538879,12588135384353902587,13834209982582759723,1017896729564937222,16099227556431769264,16288946023557938992,13776756777434640486,13185835009153823920,16075871213762605455,12588882444624658561,2338691400367305338,3072060920686398222,12934864965303487262,13202571364535847796,1005586169218167012,17579645630971323123,3995225232568382647,13532313037679586317,17550466111208650500,5257901214074483458,241185418521328]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_6 : List (List Nat) := [[w363,w2,w3,w24,w147],[w143,w2,w364,w3,w24,w147],[w2,w3,w24,w365,w147],[w252,w2,w24,w60,w147],[w215,w2,w3,w24,w147],[w162,w2,w3,w24,w60,w147],[w163,w2,w3,w60,w147,w164],[w143,w163,w2,w3,w24,w147],[w143,w2,w3,w24,w366,w147],[w2,w253,w24,w60,w147],[w2,w3,w24,w262,w60,w147],[w143,w281,w2,w3,w24,w147],[w2,w216,w3,w24,w147],[w2,w3,w24,w60,w285],[w2,w166,w3,w24,w60,w147],[w2,w166,w3,w24,w60],[w167,w168,w2,w3,w60,w147],[w143,w168,w2,w3,w24,w147],[w255,w2,w3,w24,w147],[w257,w2,w3,w24,w60,w147],[w167,w2,w367,w3,w60,w147],[w143,w2,w367,w3,w24,w147],[w2,w3,w24,w258,w60,w147],[w170,w2,w3,w293,w60,w147],[w143,w170,w2,w3,w24,w147],[w368,w2,w3,w24,w147],[w2,w3,w293,w60,w164],[w143,w2,w3,w293,w24,w147],[w294,w3,w24,w60,w147],[w173,w3,w24,w60,w147],[w2,w295,w24,w60,w147],[w143,w2,w3,w24,w164],[w2,w3,w24,w369,w147],[w2,w3,w24,w180,w147],[w143,w167,w2,w3,w24,w147],[w143,w167,w2,w3,w24],[w143,w2,w217,w3,w24,w147],[w143,w218,w2,w3,w24,w147],[w143,w2,w3,w24,w180,w147],[w143,w219,w2,w3,w1,w147],[w370,w2,w3,w24,w147,w177],[w371,w2,w3,w24,w147,w177],[w2,w364,w3,w24,w147,w177],[w2,w3,w24,w366,w147,w177],[w281,w2,w3,w24,w147,w177],[w170,w2,w3,w24,w147,w177],[w167,w2,w3,w24,w147,w177],[w372,w2,w3,w24,w147,w177],[w21,w2,w3,w24,w373,w147],[w21,w2,w3,w24,w307,w147],[w167,w21,w2,w3,w366,w147],[w21,w2,w3,w24,w147,w279],[w21,w2,w3,w24,w262,w147],[w281,w21,w2,w3,w147,w164],[w21,w2,w3,w24,w147,w226],[w21,w2,w3,w24,w258,w147],[w170,w167,w21,w2,w3,w147],[w170,w255,w2,w24,w147],[w170,w21,w2,w24,w147,w226],[w170,w21,w2,w24,w258,w147],[w21,w294,w3,w24,w147,w164],[w21,w294,w3,w24,w147],[w21,w173,w3,w24,w147,w164],[w21,w173,w3,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 415 [76580577166998016,8863131873958375696,8888118026035046330,16121495213406290479,7562301148748581921,13794411438015053423,6408963735353686695,5425615022640298227,13020393036681259899,16081030094446873495,12084489866609736833,755197375902518907,8878767158998020894,1377521918944686083,13312398666036797227,17456198067216687335,2159900293509216285,15572876381649564425,9868987174065085939,106687501740020704,2159914911179741710,17562635127259904841,4301184604492744989,12684308847072774591,3674998539944658871,3668097557479698480,12302339823186849871,10715092328570397498,11219490569077830115,12114109807348331491,556110214530655051,845464813522662206,5418660701800177200,17910617689727906577,12673676397613354996,11753831043657567799,13837751717858173169,5407626007580565823,220114621287702003,723567342604493582,18271631091956335387,5697229672291162397,12745189080251358977,10511311996851328951,12913024865939465278,3722973853831541217,10370563650035004194,10]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_7 : List (List Nat) := [[w167,w21,w2,w3,w147,w164],[w167,w374,w2,w3,w24,w147],[w374,w2,w3,w24,w147],[w375,w2,w3,w24,w376,w147],[w377,w2,w3,w24,w373,w147],[w378,w237,w1,w29,w147],[w378,w2,w1,w208,w147],[w378,w2,w24,w1,w147],[w158,w2,w364,w24,w201],[w264,w3,w24,w1,w147],[w158,w2,w3,w24,w373,w147],[w379,w2,w3,w24,w1,w147],[w158,w2,w364,w3,w24,w164],[w2,w3,w380,w24,w1,w147],[w381,w2,w364,w3,w24,w202],[w382,w2,w3,w24,w147],[w158,w383,w3,w24,w147],[w237,w163,w3,w24,w1,w147],[w281,w237,w3,w24,w1,w147],[w158,w237,w2,w3,w24,w147],[w237,w265,w3,w24,w147],[w158,w237,w265,w3,w29,w147],[w237,w3,w24,w1,w266,w147],[w237,w384,w3,w24,w1,w147],[w237,w3,w293,w24,w1,w147],[w167,w237,w3,w24,w1,w147],[w158,w237,w3,w24,w147],[w237,w267,w3,w1,w29,w147],[w252,w2,w24,w1,w147,w201],[w131,w2,w3,w24,w147,w201],[w220,w2,w3,w24,w1,w147],[w145,w163,w2,w3,w1,w147],[w2,w253,w24,w1,w147,w201],[w2,w3,w24,w1,w262,w201],[w2,w3,w24,w1,w385,w147],[w39,w2,w3,w24,w147,w201],[w2,w166,w3,w24,w1,w201],[w2,w221,w3,w24,w1,w147],[w145,w168,w2,w3,w1,w147],[w386,w2,w3,w24,w1,w147],[w145,w2,w3,w293,w1,w147],[w2,w3,w387,w24,w1,w147],[w158,w167,w2,w3,w24,w201],[w158,w145,w2,w3,w24,w147],[w145,w2,w222,w3,w1,w147],[w145,w223,w2,w3,w1,w147],[w158,w145,w2,w3,w147],[w163,w270,w3,w24,w1,w147],[w269,w2,w3,w1,w147],[w2,w270,w3,w24,w147,w202],[w158,w2,w270,w3,w24,w147],[w2,w270,w205,w1,w29,w147],[w2,w3,w388,w24,w389,w147],[w2,w3,w24,w307,w347,w147],[w158,w2,w3,w24,w307,w147],[w390,w3,w24,w1,w147],[w224,w2,w3,w24,w1,w147],[w151,w131,w2,w3,w24,w147],[w391,w2,w3,w24,w1,w147],[w151,w2,w3,w293,w24,w202],[w151,w158,w167,w2,w3,w24],[w151,w236,w2,w24,w147],[w151,w2,w205,w24,w147],[w158,w2,w3,w24,w392,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_7 : LevelN true s21_T 5 s21_d_5_7 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 289 [13970186604122796800,12034383171213463503,8579692745676681953,13218674739646437137,193791945638136820,8291132098328899627,3032953583656255763,7792032133993795504,1309913701278720481,17483500562166112042,16082655686354483741,16073893133202354849,1162564431482257472,1725194288844632107,72623066399945908,2234378275050959071,16153022489778458098,630506907734515504,5405215666126942251,2239470023772860976,17549105947236841457,12260117619826960920,832907203166986059,4304240093012926943,16366823362292658219,3756279103326695425,12770342996628484827,5413510901076276,7370513]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_8 : List (List Nat) := [[w393,w2,w3,w24,w1,w147],[w274,w39,w2,w3,w24,w147],[w274,w2,w3,w24,w1,w285],[w274,w173,w3,w24,w1,w147],[w158,w274,w2,w3,w24,w164],[w158,w382,w2,w3,w24,w147],[w252,w2,w3,w24,w147,w202],[w252,w2,w24,w1,w147,w394],[w252,w2,w24,w147,w202],[w170,w162,w2,w3,w1,w147],[w163,w2,w3,w1,w147,w226],[w170,w163,w2,w3,w147,w202],[w144,w2,w3,w1,w147,w164],[w144,w2,w3,w1,w147],[w173,w163,w3,w1,w147,w164],[w173,w163,w3,w1,w147],[w227,w2,w3,w24,w147],[w236,w163,w2,w3,w24,w147],[w236,w2,w3,w24,w366,w147],[w2,w3,w205,w24,w366,w147],[w2,w253,w3,w24,w147,w202],[w158,w2,w253,w3,w24,w147],[w2,w3,w24,w279,w202],[w170,w2,w3,w1,w262,w147],[w2,w3,w1,w262,w164],[w2,w3,w24,w262,w202],[w281,w280,w3,w1,w147],[w281,w2,w3,w1,w147,w226],[w158,w281,w170,w2,w3,w147],[w281,w173,w3,w1,w147],[w158,w281,w2,w3,w164],[w281,w236,w2,w3,w24,w147],[w281,w2,w3,w205,w24,w147],[w167,w284,w2,w3,w1,w147],[w284,w2,w3,w24,w147,w202],[w2,w3,w24,w285,w202],[w173,w3,w24,w1,w285],[w395,w2,w3,w24,w1,w285],[w2,w166,w3,w24,w202],[w2,w166,w3,w228,w24,w1],[w2,w229,w3,w24,w147],[w236,w168,w2,w3,w24,w147],[w396,w3,w24,w1,w147],[w167,w2,w3,w397,w1,w147],[w167,w2,w367,w3,w147,w202],[w398,w2,w3,w24,w147],[w158,w399,w3,w24,w147],[w158,w287,w2,w3,w24,w147],[w287,w400,w3,w24,w147],[w287,w3,w24,w1,w147,w401],[w287,w402,w3,w24,w1,w147],[w158,w287,w3,w24,w147],[w167,w2,w280,w3,w1,w147],[w2,w280,w3,w24,w147,w202],[w158,w2,w280,w3,w24,w147],[w170,w2,w3,w1,w403,w147],[w170,w2,w3,w293,w147,w202],[w158,w170,w167,w2,w3,w147],[w2,w3,w24,w276,w147],[w170,w236,w2,w24,w147],[w170,w182,w2,w3,w24,w147],[w182,w2,w3,w24,w147],[w290,w2,w3,w24,w147,w202],[w173,w3,w293,w1,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_8 : LevelN true s21_T 5 s21_d_5_8 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 407 [3472629405407182891,3102032225892169707,12583584042357465567,4674455216854266020,1004307174826380528,9651293097713139716,905155291441571199,508220074454118576,16100844443307210526,13659394696041990529,8584554811161518718,12642131993210972074,2085687924565635085,12791364220036455921,14917243438355914226,5732801077201276466,17632919652956156063,8192527897122101533,1870318463817829134,10325386929264872311,4391185171810525199,153253290009030912,17633645818461792802,1009596954322247656,3967022418822869003,1958538085260381998,16104044829190857379,1130930327392354880,4674492253475876621,15834663435524357122,15789040930914173200,3614758700886914255,1260009401980346398,16103882780268618052,12741287751978188993,6565155282651296021,16094486352945564507,13092345794857906881,8163672291610064053,14917556996283195171,1014067568677281557,14479970971110361869,13767769228360876107,16094772090567859712,8592502068666922689,56779701543795]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_9 : List (List Nat) := [[w2,w295,w3,w293,w1,w147],[w173,w3,w293,w1,w164],[w2,w295,w3,w293,w1,w164],[w292,w2,w3,w293,w1,w164],[w236,w2,w3,w293,w24,w147],[w272,w2,w3,w24,w147],[w294,w295,w3,w24,w1,w147],[w292,w294,w3,w24,w1,w147],[w158,w294,w3,w24,w164],[w158,w294,w3,w24,w147],[w158,w173,w2,w3,w24,w164],[w158,w173,w2,w3,w24,w147],[w173,w250,w3,w24,w147,w164],[w292,w173,w3,w24,w1,w147],[w167,w173,w3,w1,w147],[w158,w173,w3,w24,w164],[w173,w3,w24,w356,w147],[w173,w250,w3,w24,w147],[w158,w173,w3,w24,w147],[w167,w2,w295,w3,w1,w147],[w158,w2,w295,w3,w24,w164],[w158,w2,w295,w3,w24,w147],[w158,w292,w2,w3,w24,w164],[w2,w3,w205,w24,w147,w164],[w2,w296,w3,w24,w147,w202],[w381,w236,w2,w3,w24,w147],[w158,w167,w2,w3,w404,w24],[w2,w297,w3,w24,w147,w202],[w158,w167,w2,w297,w3,w24],[w158,w2,w297,w3,w24,w147],[w167,w236,w2,w3,w24,w147],[w167,w2,w3,w205,w24,w147],[w167,w272,w2,w3,w24],[w2,w231,w3,w205,w24,w147],[w158,w298,w2,w3,w24,w147],[w158,w405,w2,w231,w3,w147],[w158,w405,w2,w3,w147],[w232,w2,w3,w205,w24,w147],[w158,w299,w2,w3,w24,w147],[w158,w406,w2,w3,w24,w147],[w158,w2,w3,w407,w24,w147],[w298,w2,w205,w1,w29,w147],[w299,w2,w205,w1,w29,w147],[w406,w232,w3,w1,w29,w147],[w232,w3,w407,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_9 : LevelN true s21_T 5 s21_d_5_9 := levelStep_fast (nl := 248) (nx := s21_x_4) (decHints s21_P 275 [16951187050664424240,16951188148207164187,16083199671980126435,58851306138254144,14988292099816562161,10806208018757660160,7796694333545045808,3978716722823545571,13579324257250588879,8102547322340836528,16943449785506250183,15635195521619671759,17542555134140248871,13020720007216227240,2525995249083563470,17632333827247581746,2160297640584157213,16117537212041702124,17357732933168742337,5418897006650996520,6859188158720064435,228330399802035451,8089292986295241515,17336875947795279915,2003843129493479612,5556862390178089359,512512709309292295,14920430719558536967,3448895928761553661,231722233]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (((s21_d_5_0 ++ s21_d_5_1) ++ (s21_d_5_2 ++ (s21_d_5_3 ++ s21_d_5_4))) ++ ((s21_d_5_5 ++ s21_d_5_6) ++ (s21_d_5_7 ++ (s21_d_5_8 ++ s21_d_5_9))))
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append (LevelN_append s21_l_5_0 s21_l_5_1) (LevelN_append s21_l_5_2 (LevelN_append s21_l_5_3 s21_l_5_4))) (LevelN_append (LevelN_append s21_l_5_5 s21_l_5_6) (LevelN_append s21_l_5_7 (LevelN_append s21_l_5_8 s21_l_5_9))))
def s21_x_5 := toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5 : 621 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w2,w3,w1,w29,w147,w300],[w159,w10,w3,w1,w29,w147],[w10,w2,w3,w24,w147],[w21,w2,w3,w1,w29,w147,w301],[w2,w3,w24,w1,w147,w301],[w158,w2,w3,w1,w29,w301],[w14,w175,w3,w1,w29,w147],[w175,w2,w3,w1,w60,w29,w147],[w21,w175,w2,w3,w1,w29,w147],[w175,w2,w3,w24,w1,w147],[w158,w175,w2,w3,w1,w29],[w12,w3,w408,w1,w147],[w14,w12,w3,w24,w1,w147],[w12,w156,w3,w1,w29,w147],[w12,w156,w3,w29,w147],[w12,w209,w3,w1,w147],[w159,w12,w3,w24,w1,w147],[w303,w2,w3,w1,w29,w147],[w12,w2,w3,w24,w60,w147],[w143,w12,w2,w3,w1,w29,w147],[w2,w304,w3,w1,w29,w147],[w12,w2,w3,w1,w29,w147,w177],[w21,w12,w2,w3,w24,w147],[w5,w2,w1,w29,w147,w201],[w409,w2,w3,w1,w29,w147],[w12,w2,w3,w24,w147,w202],[w158,w12,w2,w3,w24,w1,w147],[w158,w12,w2,w3,w24,w147],[w305,w2,w3,w1,w29,w147],[w158,w306,w2,w3,w1,w29,w147],[w306,w2,w3,w1,w29,w147],[w158,w12,w231,w3,w1,w29,w147],[w158,w5,w2,w3,w1,w29,w147],[w5,w3,w408,w1,w147],[w5,w3,w309,w1,w29,w147],[w2,w0,w24,w60,w147],[w143,w2,w0,w1,w29,w147],[w2,w0,w1,w29,w147,w328],[w151,w2,w0,w24,w1,w147],[w151,w158,w2,w0,w1,w29,w147],[w2,w3,w410,w1,w147],[w2,w3,w408,w309,w1,w147],[w310,w2,w3,w408,w1,w147],[w411,w2,w3,w1,w147],[w310,w2,w3,w1,w29,w147],[w2,w3,w309,w24,w1,w147],[w237,w3,w1,w29,w147],[w310,w2,w3,w24,w1,w147],[w170,w2,w0,w24,w1,w147],[w26,w2,w3,w24,w1,w147],[w26,w2,w3,w1,w147],[w2,w3,w0,w24,w1,w147,w164],[w167,w2,w3,w0,w24,w1,w147],[w158,w2,w3,w0,w24,w147],[w412,w2,w3,w1,w29,w147],[w158,w2,w313,w0,w1,w29,w147],[w158,w2,w3,w308,w1,w29,w147],[w2,w3,w308,w1,w29,w147],[w2,w3,w24,w1,w147,w413],[w2,w3,w414,w24,w1,w147],[w158,w4,w2,w3,w24,w147],[w158,w314,w2,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w415],[w416,w152,w3,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1521 [1813704019503493984,806254148682022144,2469202668894770400,2300191077936393028,9047170067341426356,8390404146905301216,446384240748004383,1388027084414064131,4905008471599166018,3101522068167990043,7607761806877011987,3919631689571217846,1252760141983243278,4806099625331854148,14554683966309718420,4271899728346286859,17726184648006175677,11606411912357615126,4613703702644028592,12038398693101472628,17442285704894421828,12876268206642447713,2809320146598666082,12980515615859150812,16232136023696556353,12853591860177146209,8939154542623266337,12088419148456509991,6206659952816427373,13240778307263338438,14036891541800731713,6226162059261828903,13241117619946137542,364213390169380803,7590319241719207548,4662367052154283302,800270407635854347,10644576252369772978,1950471390753281595,4957755617428839287,11760059621392168738,18051859310146634,1599729701217116676,8867046370901865905,8897716145125791503,8916418316488087472,1259620013406611377,5905234245316331295,1273144374808626975,4632708692364209288,1346966847592864516,4715041973322494251,17415844111739522883,1952344817448065920,1986634649318392078,1275004876707967247,16232121314537709153,2455096342650991280,12682611725103817028,8350049227230159425,12766316755253938945,16246661400286318962,1173821644130950081,17356593123079680769,4690394519764684663,3994831133903101460,8970168901966459821,1347211948644097143,4612841605601569538,1536660817936979473,14207559818870382012,4620695691658726903,7301481460630821636,15893471713172113020,3747107986209633103,2319899857173667708,16290121419730293058,7070112525728644637,6563202696753521218,16695295778374148699,13454427709905547538,3319178973836680727,11743052531974426847,11177395601437553121,11177401215821411297,17356617072923396497,15787102523898323373,3448065925872546267,12833954922075656636,1648350521445441569,1252388696276230368,16290661310111211846,4689410796346761568,16216935738624852518,16149381790418669088,2468500490529283617,16285051622349227028,16216939045749657106,12754322444364158066,8070977327703993106,16221440161813197025,4765967436524429601,2317993713096201233,1373058366282260766,1922244996859894596,3958859239531741610,2315417625223521521,4472719983816962091,5424288105828649762,17631611370860514082,1302123132288453492,798667371065319602,17510028287989072114,11619744564045296260,11741850843964371495,11669356504452920496,1015299219920908304,7933072211055391,2157560055052136209,2450032964651622304,1377562872945574320,2157506976912510465,15704404019778687456,1309160023856448032,4688860817998628654,1459922928003384068,12690600651655365185,2179750101225898100,8133857229203239025,13938947692330598417,16303650905082229885,5620689757535276688,5702439401031881458,42617663529908]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w2,w186,w3,w1,w56,w29,w147],[w5,w152,w3,w1,w56,w29,w147],[w5,w2,w3,w24,w56,w147],[w158,w5,w2,w3,w56,w29,w147],[w185,w5,w2,w3,w1,w29,w147],[w2,w19,w3,w1,w29,w147,w190],[w2,w19,w186,w3,w1,w29,w147],[w5,w152,w19,w3,w1,w29,w147],[w5,w2,w3,w1,w29,w147,w189],[w316,w5,w2,w3,w1,w29,w147],[w5,w2,w19,w1,w29,w147,w201],[w5,w2,w19,w3,w24,w1,w147],[w5,w2,w19,w3,w24,w147],[w5,w2,w19,w3,w29,w147,w202],[w158,w5,w2,w19,w3,w29,w147],[w152,w19,w3,w1,w29,w147],[w159,w19,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w189],[w2,w19,w3,w24,w147],[w2,w19,w3,w29,w147,w202],[w2,w417,w3,w29,w147],[w418,w2,w3,w24,w1,w147],[w5,w13,w3,w1,w29,w147,w190],[w5,w152,w3,w1,w29,w147,w190],[w5,w2,w1,w60,w29,w147,w190],[w5,w2,w1,w29,w147,w190,w201],[w5,w2,w3,w24,w1,w147,w190],[w5,w2,w3,w320,w1,w29,w147],[w5,w2,w3,w1,w321,w147,w190],[w5,w2,w3,w1,w321,w147],[w152,w3,w1,w29,w147,w190],[w159,w3,w1,w29,w147,w190],[w159,w3,w1,w29,w190],[w237,w3,w1,w29,w147,w190],[w21,w2,w3,w1,w29,w147,w190],[w2,w3,w24,w1,w147,w190],[w2,w3,w1,w321,w147,w190],[w419,w152,w3,w1,w29,w147],[w419,w2,w3,w24,w1,w147],[w315,w5,w2,w3,w1,w29,w147],[w5,w2,w186,w1,w60,w29,w147],[w5,w2,w186,w3,w24,w1,w147],[w14,w186,w3,w1,w29,w147],[w2,w186,w3,w1,w60,w29,w147],[w21,w2,w186,w3,w1,w29,w147],[w2,w186,w3,w24,w1,w147],[w5,w319,w3,w1,w29,w147],[w5,w13,w1,w29,w147,w201],[w151,w5,w13,w1,w29,w147],[w5,w13,w3,w24,w1,w147],[w5,w13,w3,w29,w147,w202],[w158,w5,w13,w3,w29,w147],[w5,w325,w3,w1,w29,w147],[w5,w14,w1,w29,w147,w201],[w5,w14,w3,w24,w1,w147],[w5,w3,w199,w1,w29,w147],[w5,w146,w3,w1,w29,w147],[w5,w152,w3,w1,w60,w29,w147],[w5,w152,w1,w60,w29,w147],[w18,w5,w152,w1,w29,w147],[w21,w5,w152,w3,w1,w29,w147],[w5,w152,w3,w1,w29,w147,w201],[w5,w152,w1,w29,w147,w201],[w151,w5,w152,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1209 [7635337537236206178,7795220105747364431,284900143083614961,1331698463805416459,1347967231632286496,1237253132066620402,6559789897503150634,3896776989417885919,6017490971474730543,7809325387459134128,17870712710600069154,6651608522781573782,5697663931242225467,4785635431776694860,12992668394522195009,2716251304728656306,12831052389517800027,13361941977665482497,12797875126682066469,12029466315786037785,5827537049430395642,16917432000700277260,1955200419605128896,3115131311928601627,13182518533493300076,16310326307055788652,3107253626211177265,4774731377904699122,3449993640872687154,2440699338756399536,18005409867471395619,13183775543715619030,1013418630926441583,2162258189675978512,2441067022297989602,2368930971886160398,8836751274818019627,5269738526280741415,12836471846445781937,17559274065254986835,16641570426751529501,9259208778881613679,12619282359249745115,89808323952198051,842769035861962787,16304728263223304740,7075825764553339488,17794297312748208354,5850702631424458936,806621397936061989,6429404083782558491,15352194084272022345,2171783101044248546,17446436854738082105,2529071259501060643,3482212864942543635,2463552631615863632,12560311977688455923,217034039861789091,216509989449823051,2356335053608526379,2586023002691531558,1018699916761948674,10327102334313811,2495877316150956722,670914582699175987,17490492294396239707,11886075967120061213,3593619692825225583,13354653001250904058,7076269462279860915,5827420356186650242,12637162058670798378,8169373878103017576,5404524547728876351,9160885084623695879,1041526831145523954,5931545656788206609,6648626900716532261,6175943348422923612,3521622845821094667,3121242240875304275,9174877038288638251,13138044778248844629,16123437899820522941,12779908716737943584,1034439623953832725,13092346041279557858,1250615638697031097,16565662152871776742,16298064230797234448,5646139979950319024,12993132667905908965,6862176696740290085,1032363220588518178,4256276731888120145,2439562500255107825,17357536116954161682,2734348141206835763,3032529733325773659,4905632846294833938,12635793491984891311,13479034537152327470,5023115965344445509,13796766144199505332,1928963800308233648,15974057535467128820,12877398488777929393,6677514764357382610,12101984450602798635,5899651683049333803,13573632861578453691,10719910397226496690,16209217794047945564,1099075901488185109,6633616980561868125,3110792169602628366,5716110554968421951,17677672228771246772,13904652588046939403,22591]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_2 : List (List Nat) := [[w5,w152,w3,w24,w1,w147],[w5,w152,w3,w1,w29,w147,w202],[w158,w5,w152,w3,w1,w29,w147],[w5,w156,w3,w1,w29,w147],[w5,w156,w3,w29,w147],[w5,w209,w3,w1,w147],[w5,w159,w1,w60,w29,w147],[w5,w159,w1,w29,w147,w201],[w5,w159,w3,w24,w1,w147],[w5,w159,w3,w1,w29,w147,w202],[w158,w5,w159,w3,w1,w29,w147],[w5,w2,w3,w24,w60,w147],[w143,w5,w2,w3,w1,w29,w147],[w5,w2,w304,w1,w29,w147],[w5,w2,w24,w60,w147],[w143,w5,w2,w1,w29,w147],[w5,w2,w1,w29,w147,w328],[w5,w2,w3,w1,w29,w147,w177],[w21,w5,w2,w3,w24,w147],[w5,w2,w3,w1,w208,w147],[w5,w383,w1,w29,w147,w201],[w5,w237,w1,w29,w147,w201],[w5,w2,w24,w1,w147,w201],[w158,w5,w2,w1,w29,w147,w201],[w5,w2,w1,w208,w147,w201],[w151,w5,w2,w24,w1,w147],[w151,w5,w2,w1,w29,w147,w202],[w151,w158,w5,w2,w1,w29,w147],[w5,w2,w3,w24,w1,w31,w147],[w2,w3,w24,w1,w31,w147],[w330,w2,w3,w24,w1,w147],[w5,w163,w3,w24,w1,w147],[w5,w168,w3,w24,w1,w147],[w5,w2,w24,w1,w317,w147],[w170,w5,w2,w24,w1,w147],[w5,w2,w3,w24,w1,w147,w164],[w167,w5,w2,w3,w24,w1,w147],[w5,w2,w3,w24,w420,w1,w147],[w5,w2,w3,w24,w147,w202],[w158,w5,w2,w3,w24,w1,w147],[w158,w5,w2,w3,w24,w147],[w5,w2,w3,w1,w421,w29,w147],[w2,w3,w1,w421,w29,w147],[w5,w2,w1,w422,w29,w147],[w5,w2,w153,w3,w1,w29,w147],[w2,w153,w3,w1,w29,w147],[w158,w184,w2,w3,w1,w29,w147],[w5,w184,w2,w3,w1,w29,w147],[w184,w2,w3,w1,w29,w147],[w158,w333,w2,w3,w1,w29,w147],[w158,w5,w231,w3,w1,w29,w147],[w158,w5,w232,w3,w1,w29,w147],[w158,w5,w2,w205,w1,w29,w147],[w5,w2,w205,w1,w29,w147],[w158,w5,w2,w313,w1,w29,w147],[w5,w423,w2,w3,w1,w29,w147],[w423,w2,w3,w1,w29,w147],[w5,w2,w424,w1,w29,w147],[w151,w2,w117,w1,w29,w147],[w425,w2,w3,w1,w29,w147],[w2,w426,w117,w1,w147],[w425,w2,w117,w1,w29,w147],[w2,w117,w24,w1,w147],[w2,w3,w1,w29,w147,w334]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_2 : LevelN true s21_T 6 s21_d_6_2 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1536 [285628595362117247,16216111173621698463,3888208126232866992,3157571658991733538,17343560383112279359,14938815939904561043,3621097781364229118,17704050613579899359,6562126317129622085,6580922776748237403,4565307911837801275,13788665410895590331,17561142305675695539,6565725710109465543,11461445074434765759,16313721073981859131,17562133349053447061,13913111114248599810,13098080402353599941,9177398553850803642,1034750030074997438,4256455745450618795,17358545300654806629,4967576900123766720,17680107430702283839,16290128825964904384,17522133869630763632,16313715373865230938,6677250486869685680,18320399932364013871,4322736420537430379,6791248315286420863,1870118436141621471,12760596639388120043,3722241696537970615,1880518355246887551,11646616199386242033,2523689282887031729,2157524671102311234,11174637613362123016,17402435921167257259,1013796667202968550,2952593043221503867,10338883735083002779,3110750921436489651,18066113751659813803,10338955190555155218,16081079908414175670,9358365805129431857,2160639163179608906,2742114246020799443,8715134742426024575,9914845077697174427,4268174267680143798,3142275843879345652,5624775972978619198,8140850620557634322,2054168382220098395,18017450882343049998,6582874732702137060,12817638240385344831,12745575512012128433,16581717369619792096,13033714547857248529,16505153054378822417,1217417817103602960,1217954258219646484,14123041118494783679,1193980627856395028,11723321809588656271,10328331930834606321,4328274119271391056,3320853967905636156,16089853437053376536,11664783428317521041,8357205340642060922,1021009516998540730,5754289977988079579,11192212248412086096,3080196465922511327,9358377062963541170,6610147023581881363,17634584634956558427,50861080096462877,13339086716716272427,3107566350959276855,6566911430310756897,16074742026887899810,13039524400641457553,12889965530179139419,12174842069212798453,17924145489313640847,2475814268650341531,17501757765844667937,6980398164887081493,6573599534035701286,9358298998323395163,1250630641022345903,16551205475210694880,11649505950448005441,16077497806769296049,13407579633961535393,765631365199870386,1034608072105921184,16111064437986408971,17452086217020849057,1553496339919129117,16869906143845937338,17315015664755323431,14945476559418554356,2277591219805627136,1671803355367829779,16248018862298829489,1017320470487227376,17378154196398709087,2453774607282435597,11212656143687000331,202463100269616897,1869169737130246463,536457505240360433,8176060204995809759,16135261391357851057,14977316473557613473,6558848217222554624,3603442927855088130,7072369952451926830,1459524400920789009,12815887822455395525,1315685792051540546,17680998056639651630,12701447353701553949,12876354429292490850,14481431113116016402,1450224079875346961,2323861814901415412,13092547622885923586,15634687970923300037,1630183189067396767,10565233682113317888,12816998315720465152,17482692321252232445,2157525072612023069,12772563912117715451,16338847946542204341,14956455575275968944,2612442255299641364,7602790856004674,5827986857903923227,1014458245108688401,12975392874785231813,1945584730408110778,2598970670784032993,12694287281068970306,2167939396350881793,292752946986959284,12733365112717468772,12997406533758292065,1945584730408110778,1449620393955512801,524459212762255681,7926864269412270366,4770503023766343169,3703648856065872434,3466365107446678192,2448]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_3 : List (List Nat) := [[w11,w2,w1,w29,w147,w201],[w11,w2,w3,w24,w1,w147],[w11,w2,w1,w29,w147,w334],[w11,w159,w1,w29,w147],[w11,w2,w24,w1,w147],[w2,w3,w24,w1,w147,w427],[w156,w2,w3,w29,w147],[w323,w2,w3,w1,w147],[w319,w2,w3,w24,w1,w147],[w244,w13,w3,w1,w29,w147],[w159,w13,w3,w24,w1,w147],[w324,w2,w3,w1,w29,w147],[w237,w13,w3,w1,w29,w147],[w198,w2,w3,w1,w29,w147],[w13,w270,w3,w1,w29,w147],[w151,w13,w2,w3,w24,w1,w147],[w337,w13,w3,w29,w147],[w151,w2,w7,w1,w29,w147],[w428,w2,w3,w1,w29,w147],[w429,w2,w3,w1,w29,w147],[w158,w430,w2,w3,w29,w147],[w158,w9,w2,w313,w3,w29,w147],[w2,w3,w1,w29,w147,w431],[w135,w152,w3,w1,w29,w147],[w135,w2,w3,w24,w1,w147],[w14,w152,w3,w1,w29,w147,w432],[w152,w3,w1,w29,w147,w432],[w159,w3,w1,w29,w147,w432],[w337,w3,w1,w29,w147,w432],[w339,w2,w3,w1,w29,w147,w432],[w2,w3,w24,w1,w147,w432],[w2,w3,w1,w338,w147,w432],[w2,w3,w1,w29,w147,w432],[w433,w152,w3,w1,w29,w147],[w2,w325,w3,w24,w1,w147],[w14,w3,w1,w434,w29,w147],[w235,w14,w1,w29,w147],[w14,w152,w3,w1,w29,w147,w201],[w14,w152,w3,w24,w1,w147],[w14,w159,w3,w24,w1,w147],[w2,w326,w3,w1,w29,w147],[w435,w2,w3,w1,w29,w147],[w151,w2,w340,w1,w29,w147],[w2,w436,w340,w1,w147],[w2,w340,w24,w1,w147],[w158,w2,w340,w1,w29,w147],[w235,w2,w1,w60,w29,w147],[w21,w235,w2,w1,w29,w147],[w235,w2,w1,w29,w147,w201],[w235,w2,w3,w24,w1,w147],[w235,w2,w3,w1,w29,w147,w202],[w158,w235,w2,w3,w1,w29,w147],[w235,w2,w1,w342,w29,w147],[w235,w2,w343,w1,w29,w147],[w235,w2,w24,w1,w147],[w235,w2,w1,w29,w147,w202],[w158,w235,w2,w1,w29,w147],[w146,w2,w3,w1,w29,w147,w201],[w151,w146,w2,w3,w1,w29,w147],[w146,w2,w3,w24,w147],[w238,w3,w1,w29,w147],[w21,w152,w3,w1,w29,w147,w344],[w152,w3,w24,w1,w147,w344],[w152,w2,w3,w1,w29,w147,w437]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_3 : LevelN true s21_T 6 s21_d_6_3 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1661 [4258506671247189521,1945749769267884049,72424848676196368,3317476874857428766,5769112915556735745,4991032482148554392,3100741666226813249,121609405328372400,11436264297627818248,14291772874800815940,1028240482085287509,6671535240739151851,333622662619116998,549652319954836286,7927111459600905310,4761223187179561115,3665990432700433202,16293462573423394305,1953227295490973185,121790706966639028,12317542940385090334,6934766098378145968,1257667881334015573,74078553601148682,32615965619058494,17663774439770890805,9371414413630145037,6698180014635430741,18018467008170078439,4966076427526417437,459648998317375863,662058832490574512,1015110164929254673,12777522775559782693,4766023509236596259,2157271685301067865,1945737617816099676,7393036967461847312,6423071665247666655,4765567228552554645,17309235381456235764,11394426748743455852,7053233372173788438,1237130240872818321,7224127999957195739,279534339140793008,12682611685832527906,6944607669299974465,4051881106851565569,3701977143857791811,6888538960921559728,13573623993432547900,5503644472455905827,8302137427746489378,2476999449103552290,4266366959862096443,2529627923768689379,16367094054920594254,2553027864130806336,12910428365530402451,3573893150637493794,2540912217269391153,4026239070232580900,2537547497729962187,14541896813896735538,3675832344825285692,10439979677541147872,5930678530475135246,2473937319178741967,11607784111026218019,16187924650839274208,2540797181370302578,10643054697236860451,5013559424074726381,4313054104504752910,15951995366350443995,17456150116617015006,14946377616414465053,6890701743643836855,2453101781307405499,2480633519626546427,3030398250334686753,12745797235325919051,1315685847374375584,13673455211185781518,12682611725103554819,76633916555956993,16573354037293900464,12817638462423176528,1842495456451605569,1448823946984427873,12746423226361712961,2167950006312612113,12975223557215117590,16220686524806863681,8192243095492759985,2167451062563107297,1537523942246587238,1590158932463049774,13014351488427229227,8907162973420378957,4937083304722269087,5252901366828484123,3414208186902961115,10294897463230074356,1232724959942105592,4992689353362663785,14769762732840170715,854823809627250588,12686149925307171252,1233997478013567140,11579240676050225735,16094170324049635867,10168552122334803153,4031481124134441439,15122996417986861381,13627322444463227064,12798418654188167391,12950551295413754002,9816505625871686723,11275760925077642393,12990704257220858335,9915969565523680353,9816701058160479668,6980371572234394521,13329843396212285294,13018290111233531377,18072133838382538929,5164449545599315229,18035240030245755659,8192243095492129973,2158316995108272583,16112130204364293966,12994234411310736865,16275934957541317453,11248600341750204866,2159929383513601035,7371756748524281710,16131082381034210331,2160801952452927969,11271890519633943614,16275806190116712549,13812540880446168567,16185407030659447554,12973475524836384787,17806677979298805232,7305929834610265629,4909575279227528037,6968265694846595899,7190916813363918387,12546454780869109299,2158194159200821727,1953229869867201470,1155743891079651]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_4 : List (List Nat) := [[w152,w2,w17,w3,w24,w1,w147],[w149,w2,w3,w1,w29,w147],[w126,w152,w3,w1,w29,w147],[w152,w2,w3,w24,w60,w147],[w143,w152,w2,w3,w1,w29,w147],[w2,w327,w3,w1,w29,w147],[w152,w136,w3,w1,w29,w147],[w152,w2,w3,w1,w29,w147,w328],[w2,w345,w3,w1,w29,w147],[w152,w137,w3,w1,w29,w147],[w152,w2,w3,w1,w29,w147,w177],[w152,w2,w3,w1,w29,w177],[w21,w152,w2,w3,w24,w1,w147],[w21,w152,w2,w3,w24,w147],[w237,w152,w3,w1,w29,w147,w201],[w237,w152,w3,w1,w29,w147],[w152,w2,w3,w24,w1,w147,w201],[w152,w2,w3,w341,w1,w29,w147],[w152,w2,w3,w1,w208,w147,w201],[w2,w346,w3,w1,w29,w147],[w152,w2,w3,w347,w1,w29,w147],[w151,w152,w2,w3,w24,w1,w147],[w151,w152,w2,w3,w1,w29,w202],[w152,w2,w3,w24,w147,w202],[w158,w152,w2,w3,w24,w1,w147],[w158,w152,w2,w3,w24,w147],[w203,w2,w3,w1,w29,w147],[w337,w152,w3,w1,w29,w147],[w236,w152,w2,w3,w1,w29,w147],[w158,w2,w204,w3,w1,w29,w147],[w2,w204,w3,w1,w29,w147],[w152,w2,w3,w205,w1,w29,w147],[w159,w3,w24,w1,w147,w344],[w2,w3,w24,w60,w147,w344],[w21,w2,w3,w24,w1,w147,w344],[w21,w2,w3,w24,w147,w344],[w2,w3,w1,w208,w147,w344],[w2,w438,w3,w24,w1,w147],[w2,w3,w24,w1,w317,w147,w344],[w2,w3,w24,w1,w147,w439],[w350,w2,w3,w24,w1,w147],[w2,w3,w24,w147,w344,w202],[w158,w2,w3,w24,w147,w344],[w236,w2,w3,w1,w29,w147,w344],[w2,w3,w205,w1,w29,w147,w344],[w151,w2,w440,w1,w29,w147],[w2,w241,w1,w60,w29,w147],[w2,w241,w1,w29,w147,w201],[w2,w241,w3,w24,w1,w147],[w2,w241,w3,w1,w29,w147,w202],[w158,w2,w241,w3,w1,w29,w147],[w159,w3,w351,w1,w29,w147],[w2,w3,w351,w60,w29,w147],[w2,w3,w242,w1,w147],[w2,w3,w351,w29,w147,w202],[w159,w3,w1,w352,w147],[w2,w3,w1,w60,w352,w147],[w18,w2,w3,w1,w352,w147],[w2,w3,w1,w352,w147,w201],[w151,w2,w3,w1,w352,w147],[w353,w2,w3,w1,w147],[w2,w3,w1,w352,w147,w202],[w355,w21,w159,w3,w1,w29,w147],[w355,w159,w3,w1,w29,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_4 : LevelN true s21_T 6 s21_d_6_4 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1441 [2608066612181402640,1036073123672498939,3107958739159427844,18157273416213601569,17848028876410773277,3612419281607450141,3124156272025345426,1233558792757730091,8865256359016954747,16005229815186664315,16698537198225963643,8933764502981689264,4669918215742913531,4778004605398458130,14263069023052882866,7602790851653860,10534183083486941723,2572156488178187359,16283213135025857092,3521723015295665218,12701281568206593093,2159979331363909633,1947540692362271742,4747357210841629356,17428696547220924100,2158388837045432609,14177349016781402927,15476283737576243156,14119311649044368895,16073279385147219455,4548059613197766625,18116885095083515671,12689737413876743152,17852062747204484081,13240437721452719901,347304531848139233,16263975017227754267,10642363527509974512,16315455420928225759,1248545278740996656,2806269892094321119,17650163902936366321,8935062435184471837,1448791291911523569,4926689461443284431,6075150223774204485,12692848289896445243,14627886997589394098,13398735996675431168,18435137766678399004,2161643476333080349,2159264494687199663,14924358897590468031,2159210040227787231,12747165289047777165,3709778156402449919,17428925881207225207,1387337070346533838,16139612918189908447,13767554583642472433,18166941966149858375,9061328340921737073,15885101249614253680,2668683564953575479,17672129451814225422,18101034934979180268,2532830380431630268,16238047524810794043,4480715160053594448,4699493167266986905,18226595101569842498,343969849220001565,16092210310177299952,5984709325752133473,3310222966902561075,18489442025806624,17394832559107326148,17458836200257535261,16319409123171110957,12914840155945054832,3310481779988855607,3112744782728988976,2535809179464006523,2157702993846862644,11649183919163186126,5647990794399713793,1036306640768546353,32844759371228196,4224731661569036983,2829165523953938979,3612206490520379922,2450551018774278771,301744138597568880,2594881851388271394,3562597379235279666,4374968876413411121,2553591511227509566,8589333036515001140,17726840171208847665,5116897739286863917,12745581514895267428,11040584420996432706,1233484592035264435,5301830905999143987,46355704980980290,11579074668743299770,3311345543351033658,3310756613442428816,1173540341268059056,16949863306980679440,4989622908031516339,2175840314921577268,16181434437244034333,4841422436159127601,16101548118985716747,3967123727258094850,3702487690843316339,5311961114096693,216278759910682096,4779767479627727374,8133276403560155973,7138537407681675445,3608191738120630453,2608742095657526070,13899177395235975972,4012953756020772410,2621998898796038939,1959316740017800002,4378030781522720267,3751830489702552832,16588670857781650468,3693868965024185904,16385859277135147572,3905690479263171617,4746827322774927052,3922880595416506158,4851281017612733939,4378437901788267075,3526369067519782387,4774012534951666531,13466289861461750528,3716939820683431422,2531745450781584953,33218939999078]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_5 : List (List Nat) := [[w355,w159,w3,w24,w1,w147],[w355,w2,w17,w3,w24,w1,w147],[w2,w3,w1,w441,w29,w147],[w355,w126,w3,w1,w29,w147],[w355,w2,w3,w24,w60,w147],[w442,w2,w3,w1,w29,w147],[w354,w2,w3,w1,w29,w147],[w355,w2,w3,w1,w29,w177],[w355,w21,w2,w3,w24,w1,w147],[w355,w21,w2,w3,w24,w147],[w355,w237,w3,w1,w29,w147],[w355,w270,w3,w1,w29,w147],[w2,w3,w243,w1,w147],[w355,w2,w3,w24,w147,w202],[w355,w158,w2,w3,w24,w147],[w355,w337,w3,w1,w29,w147],[w355,w236,w2,w3,w1,w29,w147],[w355,w231,w3,w1,w29,w147],[w355,w2,w3,w205,w1,w29,w147],[w244,w2,w3,w24,w1,w147],[w244,w2,w3,w1,w29,w147,w202],[w158,w244,w2,w3,w1,w29,w147],[w156,w2,w3,w356,w29,w147],[w209,w2,w3,w1,w356,w147],[w159,w2,w3,w24,w356,w147],[w209,w2,w3,w356,w147],[w159,w2,w3,w443,w356,w147],[w159,w154,w156,w2,w3,w1,w147],[w159,w154,w2,w3,w1,w147],[w159,w156,w2,w3,w24,w1,w147],[w159,w156,w2,w3,w24,w147],[w156,w209,w2,w3,w147],[w159,w154,w156,w2,w3,w147],[w154,w2,w3,w1,w147],[w156,w2,w3,w60,w29,w147],[w156,w2,w3,w1,w29,w147,w201],[w156,w2,w3,w24,w147],[w156,w2,w3,w29,w147,w202],[w156,w2,w3,w206,w29,w147],[w154,w156,w2,w3,w147],[w156,w2,w3,w29,w147,w201],[w302,w2,w3,w1,w147],[w209,w2,w3,w1,w60,w147],[w209,w2,w3,w1,w147,w201],[w209,w2,w3,w1,w147,w202],[w212,w2,w3,w1,w29,w147],[w159,w2,w3,w24,w60,w147],[w143,w159,w2,w3,w1,w29,w147],[w357,w2,w3,w1,w29,w147],[w159,w2,w3,w1,w29,w147,w177],[w21,w159,w2,w3,w24,w1,w147],[w21,w159,w2,w3,w24,w147],[w2,w346,w3,w1,w29,w147,w201],[w159,w2,w3,w24,w1,w147,w201],[w158,w159,w2,w3,w1,w29,w201],[w159,w2,w3,w341,w1,w29,w147],[w159,w2,w3,w1,w208,w147,w201],[w159,w2,w3,w1,w208,w147],[w159,w2,w3,w24,w1,w245,w147],[w159,w2,w3,w1,w245,w147],[w2,w3,w24,w1,w245,w147],[w2,w3,w1,w245,w147],[w444,w2,w3,w24,w1,w147],[w159,w163,w3,w24,w1,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_5 : LevelN true s21_T 6 s21_d_6_5 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1680 [16135005733260484467,16083558472710569218,3310217208135104786,302624238081257633,50015560603447300,13335600732823465987,1359844293597115061,13236380466643602979,1359941380834779047,12877970579030259643,12902385432438995762,297874431944129329,3521869541311971396,3725384621935168283,1946751587573825603,4040537745567783680,1296253225682415091,153171092497761072,233363508911350320,12754441732134539999,1946039308918158081,17378812282567504142,16088119258365565723,13290367953772951664,1811324578881728737,4696676286774449041,2538232828217476130,3756637479460794930,12978037893225460277,5425460362001204033,16085471244045180699,3466491022298447378,157048980032827460,206903036660035059,3310201810571277065,1024303051159122928,64102022394016567,14054048744252846099,3310676791090359805,1811418155700208434,3310764623165305745,16073708818877506145,2512783678291296274,3180423147825197618,4705138867801703394,2603717351625719833,45793747153865474,13970065038805987604,3311591442752147107,16110032279617845602,186633256856057634,3310398167700181133,17449497549484518242,7001798770525639213,13347423953118736421,2738296326120546499,5900349093588737853,13334635289128359202,7302061485104642963,11334190966671295830,8248096479128828962,17789912468834869874,4293586665380176505,2381883401160713145,14013508526884041258,12263832241481130688,2512731356813817634,1020576254155760681,12826289645928188458,8622829653950784113,4766814739787603755,17440798747118013991,8583863286945010221,8206246877424659106,6238527516762448386,16079703784394777189,11498303319830298402,11705543894026030631,2355871752260816506,151752060304749083,11615592064829566448,40692788495249415,17562554977799385823,864730377515746933,1599672804786963136,12966074618251259384,13889114499512983333,3231066658038697476,8205601570029748007,3310152520883778271,6220944385352327203,5993720511485191717,17296366280709816544,9168110218360415021,16150948824120221548,3315423571907653105,16069967197969969350,17802168794558105138,3312159100685677152,10605400669980424851,4255437872447930571,7595641495597969167,12703531720660438030,16149383861881575692,2161967289486810657,12957331645302435963,4299718539747662624,13340702517927692383,3311226104944741523,2002715547330991811,16513769763780768479,2572190953603527600,11042065687535053161,12957331925012181180,6081785794678364992,3665811182521041419,2612304134503974494,3139765420148401187,13190462814142279152,13455264422712056576,3727697220649936883,13853881381050960275,3311476178432504000,12766484499344173588,12369056869260397730,13406268598869228203,906141475788782391,14065549855971099359,2325033883013426680,12722917690387378690,1008453046885265409,1005783619900160855,8133438314834485191,17594843426533933084,16100967163723019309,9151537553500801090,14663625871773065131,1218988921763873440,12296003431220355233,1991078031608453888,3486031417433461471,16097018263417263029,3665864323306928962,4341363516808290065,928917988917054247,4818663623206976383,7208895537373782286,16128285237128126230,6993638100363901762,17345159612145407592,7836516287003415821,3405529507092805324,8246566809452720306,11334190969087213794,50351232969269026,3073458424213080946,2819344485724353090,1958304014402588235,12196556254283610651,12875915256121926049,31897791359885332,13969927612474225268,8237892027553079166,11620095504503501323,16115210580947124959,5405647403235636050,16088315772918694557,2813425368393708882,2390039887193186574,2497824504652963842,373223412068119271,16317999376854434279,16664703061800428338,1]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_6 : List (List Nat) := [[w168,w159,w3,w24,w1,w147],[w159,w2,w3,w24,w1,w317,w147],[w159,w2,w3,w24,w1,w147,w164],[w159,w2,w3,w24,w147,w202],[w158,w159,w2,w3,w24,w1,w147],[w158,w159,w2,w3,w24,w147],[w236,w159,w2,w3,w1,w29,w147],[w158,w203,w2,w3,w1,w29,w147],[w159,w2,w3,w205,w1,w29,w147],[w445,w2,w3,w1,w29,w147],[w446,w3,w1,w29,w147],[w151,w125,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w447],[w126,w3,w1,w29,w147,w447],[w126,w361,w3,w1,w29,w147],[w363,w2,w3,w1,w29,w147],[w2,w364,w3,w24,w60,w147],[w143,w2,w364,w3,w1,w29,w147],[w2,w3,w1,w365,w29,w147],[w151,w2,w3,w24,w60,w147],[w163,w2,w3,w24,w60,w147],[w2,w3,w24,w366,w60,w147],[w281,w2,w3,w24,w60,w147],[w168,w2,w3,w24,w60,w147],[w2,w367,w3,w24,w60,w147],[w170,w2,w3,w24,w60,w147],[w2,w3,w293,w24,w60,w147],[w2,w3,w24,w60,w147,w164],[w381,w2,w3,w24,w60,w147],[w167,w2,w3,w24,w60,w147],[w143,w2,w3,w24,w147],[w143,w2,w217,w3,w1,w29,w147],[w143,w218,w2,w3,w1,w29,w147],[w448,w2,w3,w1,w29,w147],[w329,w2,w3,w1,w29,w147,w328],[w449,w2,w3,w1,w29,w147],[w2,w137,w3,w24,w1,w147],[w370,w2,w3,w1,w29,w147,w177],[w371,w2,w3,w1,w29,w147,w177],[w2,w364,w3,w1,w29,w147,w177],[w2,w3,w24,w1,w147,w177],[w2,w3,w24,w147,w177],[w2,w3,w450,w24,w1,w147],[w21,w2,w364,w3,w24,w147],[w151,w21,w2,w3,w24,w147],[w21,w2,w3,w24,w366,w147],[w281,w21,w2,w3,w24,w147],[w170,w21,w2,w3,w24,w147],[w170,w21,w2,w24,w147],[w21,w2,w3,w24,w147,w164],[w167,w21,w2,w3,w24,w147],[w2,w3,w451,w24,w1,w147],[w151,w2,w364,w24,w1,w147],[w2,w364,w3,w24,w376,w147],[w377,w2,w364,w3,w24,w1,w147],[w377,w2,w364,w3,w24,w147],[w377,w2,w3,w24,w147],[w378,w2,w3,w1,w29,w147],[w2,w364,w3,w1,w208,w147],[w378,w2,w3,w1,w29],[w237,w364,w1,w29,w147,w201],[w378,w2,w1,w29,w147,w201],[w378,w2,w1,w29,w147],[w2,w364,w24,w1,w147,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_6 : LevelN true s21_T 6 s21_d_6_6 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1608 [1008439571972762914,1958543237574701799,341913287802692266,17471080976895578625,2842248210130094775,3310452710106803703,16070941694577307730,9097130299548922418,16072234860176495327,4589386879169493842,930960966304476658,3311058260093326047,17372410647025516501,7290748710020997677,8322290835658309751,1092023051511672307,3665674060241838608,3696139040730248133,3310644002431172886,5710331231457120898,4617387261176393202,1144496089510969860,1288612363739733520,3110604587275510302,1590163254539469233,1484233100568355377,2308994394267591444,3571652004594720800,16514122739040302514,17951964813523564002,3124156272025400621,4765986779761367851,1945584737425842177,445284815035437744,12687503961234242321,3321986393377448100,17372074136789170963,1225267244312041005,1950382092505711280,1403780010422442752,11592588894590219440,553996749167997409,3390651292650045712,8887341424287559154,17848012143110229774,3390658574284716834,13214369597813566962,11636078440364048615,13237407210188505211,7124496319166259890,16116051762803617800,4014029648435853666,8897713974487998331,5425565418841749424,11533853934529497979,3462250927603183840,7124666220498739935,8865247925138155455,16070864306540947386,8865256358433128304,16073593429807313019,11736402013016228466,13074757947129528577,17526336297592404647,2162026961560495917,9740706875496591803,17847900596346059643,17501119191146172466,3473102467727810354,18118789660733502175,8877522192707194688,3311174541630108430,1374475789998358743,16378237964451513163,3135403859417443826,3521990901247750368,8897713974364111583,13449913301404421635,3103741781405733287,5433868030194764619,3312318037707748063,5417883451665697607,3311051921040793358,3310161202363888456,8277478798160425750,9358228439764504091,16106611657876142320,17527695148055395170,1761715687469827117,4283731460513424095,4048158283981091551,16074247430926627875,11462578354364401538,3594511880995479028,1009404636262122644,10484699951121173283,4831801942163856882,12840008974338113812,2162044489896702496,2729217813258559234,1288199922027538176,9430330027030097680,3311028976749379608,17298619200916480408,1013328617557671709,1288048048104018219,9358217800474234369,2157444321329209100,16127722263179026223,685355505734776642,1374064276592406001,13511980294352369,13799837411440493279,1346824190407478796,1153359114549461264,1910334495008370170,723159724431882779,445277614670717153,727663324050467355,63518898694234593,121844271588565115,10583179505233369902,11651123664255689138,10583207581741854747,56345504224672516,17338956619221950491,18014680103276717869,17428948670572292397,74883455182231597,16071256756774346753,16113897177735694738,13410556456715922066,203521814212829345,14496507627780103982,16134477692260946655,11736132146306224018,117901791498264320,1881284302801642207,14627774181931147169,1946279475696295680,733506233945751579,8837226243827836672,1018975711152599559,12760729027970339191,17819460806189200283,1277636076568525357,738152438869066423,4467983207617569503,8205735641460346369,4765967298017222686,121644653654445587,6438002758813880752,7003345227693432345,7016940734615618529,16580108776921009249,13285079699115347472,6620744148328745915,4473660883877324347,5845216437040910645,10103084786095428961,6202524416051129841,16071110599366467429,7305232433035117888,13265250309512258920,8133913670005757468,3320122177669240593,81898647027]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_7 : List (List Nat) := [[w158,w2,w364,w1,w29,w201],[w2,w364,w1,w208,w147,w201],[w2,w364,w3,w24,w1,w373,w147],[w2,w3,w24,w1,w373,w147],[w452,w2,w3,w24,w1,w147],[w375,w2,w364,w3,w24,w1,w147],[w2,w364,w3,w24,w1,w147,w164],[w381,w2,w364,w3,w24,w1,w147],[w2,w364,w3,w24,w147,w202],[w158,w2,w364,w3,w24,w1,w147],[w158,w2,w364,w3,w24,w147],[w382,w2,w3,w1,w29,w147],[w237,w383,w3,w1,w29,w147],[w383,w3,w1,w208,w147],[w151,w383,w3,w1,w29,w147],[w383,w3,w24,w1,w147],[w158,w383,w3,w1,w29,w147],[w237,w2,w3,w1,w208,w147],[w237,w2,w3,w24,w1,w147],[w158,w237,w2,w3,w1,w29,w147],[w237,w3,w1,w208,w147],[w237,w265,w3,w1,w29,w147],[w237,w3,w24,w1,w147],[w237,w3,w420,w1,w29,w147],[w158,w237,w3,w1,w29,w147],[w151,w2,w3,w1,w208,w147],[w163,w2,w3,w24,w1,w147,w201],[w2,w3,w24,w1,w366,w147,w201],[w281,w2,w3,w24,w1,w147,w201],[w168,w2,w3,w24,w1,w147,w201],[w2,w3,w293,w24,w1,w147,w201],[w167,w2,w3,w24,w1,w147,w201],[w2,w3,w453,w1,w147],[w145,w2,w3,w24,w1,w147],[w145,w2,w3,w1,w147],[w158,w2,w3,w24,w147,w201],[w454,w2,w3,w1,w29,w147],[w2,w313,w1,w29,w147,w201],[w358,w2,w3,w1,w147],[w2,w270,w3,w24,w1,w147],[w2,w270,w3,w1,w29,w147,w202],[w158,w2,w270,w3,w1,w29,w147],[w151,w2,w3,w24,w389,w147],[w151,w2,w3,w24,w347,w147],[w2,w3,w24,w347,w147],[w2,w3,w347,w29,w147,w202],[w151,w274,w2,w24,w1,w147],[w151,w2,w3,w24,w307,w1,w147],[w2,w3,w24,w307,w1,w147],[w455,w2,w3,w24,w1,w147],[w151,w2,w3,w388,w24,w1,w147],[w151,w163,w2,w3,w24,w1,w147],[w151,w281,w2,w3,w24,w1,w147],[w151,w2,w3,w293,w24,w1,w147],[w151,w167,w2,w3,w24,w1,w147],[w151,w2,w3,w24,w147,w202],[w151,w158,w2,w3,w24,w147],[w151,w2,w3,w420,w29,w202],[w151,w456,w3,w1,w29,w147],[w151,w236,w2,w1,w29,w147],[w151,w2,w205,w1,w29,w147],[w2,w457,w3,w24,w1,w147],[w2,w458,w3,w24,w147],[w2,w3,w24,w1,w392,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_7 : LevelN true s21_T 6 s21_d_6_7 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1388 [5842968965542012433,1217729024782994449,6980967647250682086,5345197401629090179,5414488612500126480,723159744296624863,93215504466660099,1153390093939159115,3103744324100637220,13496012219080994823,11736103169806229360,15970573223341514619,1373948074944049200,1295398357829711024,1256801070457753107,3595862324296089872,3311005614987206403,12700754016865293194,439945504666353682,1295398406150229600,1954021716984664422,16223406296457812804,1252389000950063697,13122189010136031510,6995885799793303137,7040082867349741851,1275716826699285332,4689406192129750286,798282007843651761,1029038546244826164,4686890354101826331,16220633367373026357,1228125891282036304,10095696071161372950,14469154957491910248,1216554418076327420,9590704924045378,16078328816092660274,2532977781078303410,3607295594767393297,16229616196613903650,2158135458092600517,7209686003560210783,4264370914848805394,16078098417204470705,2387230727659988146,1301865416488301279,13697401257363550943,1851787809274065122,3594244352768139038,13487702623504245329,16078467717752086819,4674478796224468544,4379203162727984630,9286813360016199910,14640623749949382934,10087696886220816607,157620686701669876,1304673558115058203,16087211649168098015,17315015667318997698,3310163645491783693,7795150557785743196,10122036833816637663,229556234950787807,12725815713565897665,79676867290607092,1009155964209929054,1171538495641879009,1010128690439262465,5475020283261685811,3310509931135950667,16090160999219016588,16213769944267275458,3311048089086201329,9159743168109011340,2216579974247407411,3463283575618781998,12889046927348531697,3579004842979225872,1201385722806313695,1435572897491841040,1946314458063192612,3522208881676655360,63479632498858043,135615969922040192,16221419687722027806,14929365553496858113,17632190684677681702,12259119254674083117,2681098828522905378,16078610251607360176,12691182393912938962,3310229359217683967,15194921611504624429,13478731701200945460,3878407464138978065,4301836027039460880,11761979318489190817,11501631811014890464,1009109444871986696,11736120173566951686,1022625192904561431,16072779384346244272,8074569587525718495,3696130602025481392,76807807115113648,2869601255193501515,3103739925986741059,2177978204078419971,3310351355509420107,157520776413512589,12478899093261967265,3502725162225868867,14042150168221713199,16085963826444677895,1157710199888753106,16070234945124217131,18289926563125345265,1635703948309675309,16070874486720638977,3597582191272408786,17523809254466588984,6129926933161823533,7368825834736786963,5827969372120068785,15785445632913793302,3312609993431148251,14051251950698041821,15195017695729660180,1315739464677335326,16223134650225160706,8205591583197831792,135475232382189598,12754477686175594270,12703248353710247444,7698725920530]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_8 : List (List Nat) := [[w274,w2,w3,w24,w1,w366,w147],[w274,w168,w2,w3,w24,w1,w147],[w274,w2,w3,w24,w1,w147,w164],[w381,w274,w2,w3,w24,w1,w147],[w158,w274,w2,w3,w24,w147],[w158,w382,w2,w3,w1,w29,w147],[w2,w459,w24,w1,w147],[w252,w2,w3,w24,w1,w147],[w252,w2,w24,w1,w147],[w2,w3,w24,w1,w147,w460],[w162,w2,w3,w24,w1,w147],[w170,w163,w2,w3,w1,w147],[w163,w2,w3,w1,w147,w164],[w163,w2,w3,w24,w147,w202],[w167,w2,w3,w1,w366,w147],[w2,w3,w24,w366,w147,w202],[w158,w2,w3,w24,w366,w147],[w2,w253,w3,w24,w1,w147],[w2,w3,w24,w1,w147,w279],[w2,w3,w24,w1,w262,w147],[w281,w170,w2,w3,w1,w147],[w281,w2,w3,w1,w147,w164],[w281,w2,w3,w24,w147,w202],[w158,w281,w2,w3,w24,w147],[w284,w2,w3,w24,w1,w147],[w2,w3,w24,w1,w147,w285],[w2,w3,w24,w1,w285],[w2,w166,w3,w24,w1,w147],[w2,w166,w3,w24,w1],[w167,w168,w2,w3,w1,w147],[w168,w2,w3,w24,w147,w202],[w2,w3,w24,w1,w147,w461],[w257,w2,w3,w24,w1,w147],[w167,w2,w367,w3,w1,w147],[w2,w367,w3,w24,w147,w202],[w399,w3,w24,w1,w147],[w287,w2,w3,w24,w1,w147],[w287,w3,w24,w1,w147],[w158,w2,w3,w24,w317,w147],[w2,w3,w24,w1,w462,w147],[w331,w2,w3,w24,w1,w147],[w2,w280,w3,w24,w1,w147],[w170,w2,w3,w24,w1,w147,w226],[w2,w3,w24,w1,w147,w226],[w170,w2,w3,w24,w1,w258,w147],[w2,w3,w24,w1,w258,w147],[w170,w2,w3,w293,w1,w147],[w170,w167,w2,w3,w1,w147],[w170,w2,w3,w24,w147,w202],[w158,w170,w2,w3,w24,w147],[w2,w3,w24,w1,w147,w463],[w2,w3,w464,w24,w1,w147],[w290,w2,w3,w24,w1,w147],[w2,w3,w293,w1,w147,w164],[w2,w3,w293,w1,w164],[w2,w3,w293,w24,w147,w202],[w294,w3,w24,w1,w147,w164],[w294,w3,w24,w1,w147],[w173,w2,w3,w24,w1,w147,w164],[w173,w2,w3,w24,w1,w147],[w173,w3,w24,w1,w147,w164],[w173,w3,w24,w1,w147],[w2,w295,w3,w24,w1,w147,w164],[w2,w295,w3,w24,w1,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_8 : LevelN true s21_T 6 s21_d_6_8 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 1930 [1216780047719968843,17429738765288413984,3312355941792820781,15826457786988754750,1295398357512876080,18243501623256080775,8422539654163493121,16145757694835159142,1009103189469251397,16159518055530889697,13423619925610598564,8205618092007678112,4642698774809719519,17802170100229211306,17818222845461429805,4674892741277152557,3562403535510520643,2469063393710140929,4467860268315709812,11398030406925753847,1010792065099195103,3310392707677563402,11398033276117060270,3310156764378886634,18222372265029730494,8192249052200951341,3314617302169547303,517358832742735974,640319761350131984,17802498370213184270,3310184144181266395,2517520022196334526,1977997261061714944,2967296773534769163,3581236298433710859,1491179983204124423,3984360889488957259,17500706999831841651,1010776964799270403,3708448241408602588,5405517907578978823,13201018121561546754,14042129725157325476,4926707047436600480,1375694900606214176,3959472434429588292,16969194953306210819,3312383090734932000,2030544682761772966,17819379273841706055,12828223655686672173,1014634035146841972,17500789143059607554,765858925981332135,12730002693817314804,17500740151436848628,2817875681303294584,11930843879817737394,337894144623445770,3996020320085546782,3132802057404609247,13023219037854780203,17573128533507517940,3310452491805524029,3310392499691259743,297870958308323535,11538911875840412238,17366970045620423179,2428015457257660477,16083374834421343043,9803759548927943394,3738040733345526752,50067506204458497,289320136895830830,4463975487682830142,278942286270029904,1957409935346372099,16145530973224116658,550779319373671923,1955039290500970334,16157259538819494322,279009916587597685,16070882031099145734,16070881995155340770,17798375320861933827,32333826734103313,145204808472649840,6934970581401858846,2448770741373963760,1007619199913953024,17325506362447290359,12916800578715186957,1889826980404339744,3665983096042545171,8277793236372962817,8085982172058738704,278971504933678602,50349662131982603,5129019639672609563,13837235148636282624,4463356415402115355,1207032801422868944,4734439072938923008,12817556201450181649,16244964006172065297,5405445513449324017,1667211480575713282,801963656343826962,1364658792961220786,16094494056060858898,12831845096468979731,2513390183101346069,6562126511267863310,1360105976750085087,4463381707677494257,80502943677018608,1157475760190075248,1346704617990262993,2468220470729312001,12766315175041105940,13970581788093906994,2173587235395646232,145276412930219851,12259685503162388770,16091711062086191906,10583304821192734227,3313400086994683066,16082990105894248366,3796784629080630930,3464159831088234800,18046991775816692400,8585026377647962413,12038139916609549023,8076971767036383368,1431863253958292144,12732574312136830983,12889433172718193408,4463402904170085876,5461464147224972097,12703266187938319155,12736108513903248564,16070162921235106560,1225107419716090131,16074669443993662263,1246298826564639040,1432058086136283408,16123236250018952376,8146457632201116947,3706480115928404959,933053313872520439,4774292488449895937,77370532474785810,1225508080157205566,1009243926473605392,1257032133103338020,16068974372639869607,3977647909971693075,161556961953780703,17510144944709504515,12732153198037477389,3508782260027261105,8277402814747970331,3620317072151481866,756849930773852896,17366776327133230878,15194995694512431421,3388692655564075771,1011762762374856179,12803931064482070541,2585005910324490417,806622944896611126,17357860591395631899,12732831850137171981,807300202213608256,13021227823300391092,10583296656225023681,3706940897087665021,3479937963305697503,12901489043878189824,2171537817953415968,3107486121570994721,3038313526547448353,17500789290650435250,2531598082981948205,17634728207346770602,3508501756566040109,15149532155889971979,3797432940941849419,1026578681255830495,17632334308015485485,16083196692793533741,4463948162338070579,17559176831145390656,17526594875807749933,3742840929420197421,3737762098602827595,16072838011873910578,1005485650540884515,8408277310144560072,12754211780571609600,11219375136599653028,18194787905752277983,21309]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_9 : List (List Nat) := [[w292,w2,w3,w24,w1,w147,w164],[w167,w2,w3,w1,w147,w164],[w158,w2,w3,w24,w147,w164],[w158,w2,w3,w24,w164],[w2,w296,w3,w24,w1,w147],[w381,w2,w3,w24,w147,w202],[w2,w465,w3,w24,w1,w147],[w167,w2,w3,w404,w24,w1,w147],[w167,w2,w297,w3,w24,w1,w147],[w2,w297,w3,w24,w1,w147],[w167,w2,w3,w24,w147,w202],[w158,w167,w2,w3,w24,w147],[w158,w167,w2,w3,w24],[w2,w3,w24,w1,w466,w147],[w467,w2,w3,w24,w1,w147],[w236,w2,w3,w24,w147],[w2,w231,w3,w24,w1,w147],[w2,w313,w3,w24,w1,w147],[w158,w2,w231,w3,w24,w147],[w158,w232,w2,w3,w24,w147],[w158,w2,w3,w205,w24,w147],[w2,w3,w205,w24,w147],[w158,w2,w313,w3,w24,w147],[w468,w3,w420,w1,w29,w147],[w468,w3,w1,w29,w147],[w2,w231,w3,w205,w1,w29,w147],[w158,w298,w2,w3,w1,w29,w147],[w232,w2,w3,w205,w1,w29,w147],[w232,w2,w313,w3,w1,w29,w147],[w158,w299,w2,w3,w1,w29,w147],[w158,w406,w2,w3,w1,w29,w147],[w158,w2,w3,w407,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_9 : LevelN true s21_T 6 s21_d_6_9 := levelStep_fast (nl := 621) (nx := s21_x_5) (decHints s21_P 721 [3548031524039162371,14127213014674514911,3980633761632432247,17339666973312628494,3519578446168798013,5827391866938523696,4451559747128331789,17526078866507247091,4369299930959032893,16146272401587318259,15854075877315895090,17429170380270600671,16083341897032068909,4845294722559638051,2654887304882282291,1288047793757268516,17356929099277140275,507710524471871501,126948573298548481,4463980524904627255,2819817189374222483,2307848660813247090,16655061306696540203,16070168039634246160,5417983406635424307,8622744176867275952,1011668425728079024,4465806625535733777,3737725107107520435,13852497078081422139,13020754307192933195,1095464678701080068,1009883004452202302,14042075289417279239,973022916894338554,4463884846472879902,8131264454936360867,2811129753934724767,297873376867246098,1198486551160488270,10668454538555429632,2246718837335126753,17943431627454739167,16078464154299526941,16081821091548240722,16134161007279807954,2440997181335664947,3315777553558577952,2594285456389718018,12759225578991690020,2162009506569052178,17294035737259144967,1235180312499031968,4890631310388629135,16068967100562216708,4890646893201065283,3674948254295334406,16164613063880601824,17372382610799464467,1375601209718633533,17500708745648464128,206901897368452595,1237941597156552183,9286706024804376832,16070870828189425168,4465058309112663859,8349740754119751556,6582893900731515155,16551110552535849745,2715975955571759888,1563130730637287710,2673242479501373922,17583461711153905700,17376081396675220541,5598501457958839357,10458506586710819807,17439801450045391839,17322038192204522557,16094459566983618665,17366163889818904387,33853]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (((s21_d_6_0 ++ s21_d_6_1) ++ (s21_d_6_2 ++ (s21_d_6_3 ++ s21_d_6_4))) ++ ((s21_d_6_5 ++ s21_d_6_6) ++ (s21_d_6_7 ++ (s21_d_6_8 ++ s21_d_6_9))))
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append (LevelN_append (LevelN_append s21_l_6_0 s21_l_6_1) (LevelN_append s21_l_6_2 (LevelN_append s21_l_6_3 s21_l_6_4))) (LevelN_append (LevelN_append s21_l_6_5 s21_l_6_6) (LevelN_append s21_l_6_7 (LevelN_append s21_l_6_8 s21_l_6_9))))
def s21_x_6 := toC16 s21_d_6
set_option maxHeartbeats 0 in
theorem s21_n_6 : 608 = s21_d_6.length := by decide +kernel
def s21_d_7_0 : List (List Nat) := [[w10,w2,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w301],[w175,w2,w3,w1,w29,w147],[w12,w3,w0,w1,w29,w147],[w14,w12,w3,w1,w29,w147],[w159,w12,w3,w1,w29,w147],[w12,w2,w3,w1,w60,w29,w147],[w21,w12,w2,w3,w1,w29,w147],[w12,w2,w3,w1,w29,w147,w201],[w12,w2,w3,w24,w1,w147],[w12,w2,w3,w1,w29,w147,w202],[w158,w12,w2,w3,w1,w29,w147],[w5,w3,w0,w1,w29,w147],[w2,w0,w1,w60,w29,w147],[w18,w2,w0,w1,w29,w147],[w2,w0,w1,w29,w147,w201],[w151,w2,w0,w1,w29,w147],[w2,w3,w139,w1,w29,w147],[w2,w3,w408,w0,w1,w147],[w2,w3,w408,w1,w147],[w2,w3,w309,w0,w1,w29,w147],[w2,w3,w309,w1,w29,w147],[w2,w3,w1,w29,w147,w469],[w310,w2,w3,w0,w1,w29,w147],[w310,w2,w3,w1,w29,w147],[w470,w2,w3,w1,w29,w147],[w2,w3,w0,w24,w1,w147],[w2,w3,w0,w420,w1,w29,w147],[w158,w2,w3,w0,w1,w29,w147],[w2,w3,w133,w1,w29,w147],[w2,w3,w1,w29,w147,w413],[w2,w3,w414,w1,w29,w147],[w4,w2,w3,w24,w1,w147],[w158,w4,w2,w3,w1,w29,w147],[w416,w2,w3,w1,w29,w147],[w5,w2,w3,w1,w56,w29,w147],[w5,w2,w19,w3,w1,w29,w147],[w2,w19,w3,w1,w29,w147],[w418,w2,w3,w1,w29,w147],[w5,w2,w3,w1,w29,w147,w190],[w2,w3,w1,w29,w147,w190],[w419,w2,w3,w1,w29,w147],[w5,w2,w186,w3,w1,w29,w147],[w2,w186,w3,w1,w29,w147],[w5,w13,w3,w1,w29,w147],[w5,w14,w3,w1,w29,w147],[w5,w152,w3,w1,w29,w147],[w5,w159,w3,w1,w29,w147],[w5,w2,w3,w1,w60,w29,w147],[w5,w2,w1,w60,w29,w147],[w18,w5,w2,w1,w29,w147],[w21,w5,w2,w3,w1,w29,w147],[w5,w2,w3,w1,w29,w147,w201],[w5,w2,w1,w29,w147,w201],[w151,w5,w2,w1,w29,w147],[w274,w5,w2,w3,w1,w29,w147],[w5,w2,w3,w24,w1,w147],[w5,w2,w3,w420,w1,w29,w147],[w5,w2,w3,w1,w29,w147,w202],[w158,w5,w2,w3,w1,w29,w147],[w471,w5,w2,w3,w1,w29,w147],[w2,w3,w117,w1,w29,w147],[w2,w117,w1,w29,w147],[w11,w2,w3,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 608) (nx := s21_x_6) (decHints s21_P 3883 [9286440986985111776,2164051385795468256,2162888168170597892,16181979781386481160,4990909246725021783,4785273909190878526,4064574026741731940,5102773413101463171,461851188053741044,13132693603926541075,4783494485680795712,5864056599590556260,5900853553702112096,14631708431376274564,5188419801674171972,12988784895102125700,12973575374517919932,4704466211476488368,1459976680679943745,2397083748564865614,5205620488174380305,12830272730370728264,1019311305402295360,15367754373430067476,1115794403186253339,12789123160210273346,5949573495114697536,4990184982308016654,6143158442666167122,4868636449572134740,16088146192652194902,16088037579287782672,1243191848766321552,9732023719637850904,4690514495786944512,16229598153103524417,1444277894077609910,1738250265117989700,1964725153440076356,36047495177313750,9804759567634574728,1274959537285184428,9598066366222496129,1465226862537028849,4472327412472947748,1243437786208448795,1948722395679211706,49734513077194816,1654803786965403935,12977979123825905841,8121152287261016241,8210363086531661684,800249033833123601,16258825952722777883,3831437727307071824,17389571620079932499,10439151955876045234,14042570062724941142,12761809780484448507,17356595892661263168,3287361942603968349,4907628992330486331,22536703244886299,1247795430458348876,6148836214249454693,7910450560686212111,2426914361509553681,5629817850901177313,2171067266970297679,1014504096131850721,1923558973129797908,90380615492428033,7273348450353401057,1445114635350619073,10642816925770739646,16213206055423392664,1757826590056509487,1289502099019535631,1264207567883865620,1530136516251155988,6166727227880848206,12745624266431208985,13104158721609259149,13672281671279434525,10439165487831408051,1520124165378241784,15819190549431648735,2441021507977220625,76000798987973856,16149370465442336907,1009138376607028979,5732555806910537217,13898693080495795749,5696526923244380449,801097755347848744,1300166063016714863,4264365828801765554,134862958504907697,2387237736559616187,5972092870249824834,10439103234165597243,1018131335384014361,1216624883854616655,7071897364149395730,7072378072932180516,4259864723803820312,6994197290094256418,1018012536014594129,1608090854451978187,16293493895293969702,2441265600665886225,3139254466933427744,4798882211445083680,5931597025019933730,1302633283678642657,11537642674149473070,1302633561623228642,9601922359470466097,10088628362339803395,5972356199550607883,1247816209061258018,1004907927608094995,1432762955250872729,2172089748216160770,1320164503398130112,2760954382099815906,16216074547266723361,1302115477315395872,3321773396891214002,6264522574950962031,72801899285253650,7417730547998395922,2247027808409805330,2604229669131325214,2306214511995183462,13907415679096533281,798653455337063108,3320316489254374212,17302867220744575823,811786019651289373,16086318090883568913,14177620458697922305,16793343649794490626,77706063927909135,10706232809921708558,2167603688050266336,10687406816454777824,2757439124713062725,7570939395719636548,4937898686212610145,653310443588128991,291485208505697814,7224446994289349092,1262806998379479362,7570939395719636617,289368784368636001,14646997848619748107,16216077151414669665,1226106859357843520,10876497144879251732,4702237515099872788,16464616739917219649,127492640050557360,2370036965801172740,1013789585460814146,5850540954084245781,1590268737588958481,16221398374497255521,16290630762701672672,2381889494419340801,16288097302692831550,2604875945711902992,1268655079316107054,17443048361358039851,11592020465009369766,1216565013253341760,2243355693786605601,2604875946906119979,1852155302563393854,3095420179984253339,4249317332965990879,8008176521299762680,2389159877749569278,17486387185896522240,16180168885631189789,16177739449429597691,12632048638009377155,2788047038500195844,16285609996943290398,9925411508892903920,2467733492157506185,12822366635392587294,16315125339742427106,2605541632050914544,17408815520866586382,17483851100519206778,17401664396634207005,2676589663462150941,428443544361184803,16078487433845691007,9378807741770232129,16074828196139774734,4481539984428036512,17345827486183731504,16069418721928601498,1018130348512493984,2423181920006311456,10512115358647803822,5630030727786473619,14335532600017948149,4477748688455881954,1517454972161155672,17357510863955777688,2469701575830247610,6337235747810452038,6080464376197866066,5864056600512697877,17874259932874935136,9823906055756052673,6155502264148544357,1301857931147498086,1465119788218204763,4675452449028960651,10035815330775195871,6600897928382575941,2211051710650074123,6582967490451582811,4662363709784156145,16289768596272755170,7353801918837315578,6600897928369010914,9795913825679151586,13802158611617919458,8007874112641714353,16497260635343685629,11464115936070411071,17921102247550497097,1018553345616950423,18109501023947923259,13060404787458345953,11592059161905852915,810847511320154290,16081832268382805540,1504809138841854001,2692974612506212578,16301688829465303218,4550108519895874449,1288688510625455658,613036557081444737,10021720939046320256,12745534193438691906,16249411502372428210,1443981989565382529,3101486874061000996,3362952228656683819,3110751060788690767,4806106860096297899,17359885217181703083,18064460074891164173,14408036513039985644,11181201590631246635,11181201659350719275,4183266487019739947,13302387254944128939,13342929381694718648,3142310960989678409,13380967516619905979,620137319135514137,3142276180044651449,16085601932894910763,12878528791000619857,13511566009335724475,2716255908227718072,9651640890629493058,17906320919083094353,9825547128131680311,16213794391223156255,1752328184893989249,2605527288943446094,16251265718832718113,9358922115599298950,4492475821768027921,9822620399365594383,7052371300783034171,1365633099478070359,4545562555249587471,9588029032756874780,15784700045616516924,13320321195847497865,13671109574131271837,10210708032274860989,6163416945429166299,17129682232833588911,4576710235115353472,9647825028930977213,2387260973239875803,1808270215101747522,7018443724856104545,1234294359081910497,3274644058758230202,2788193198369980223,3264841594493345265,17599830603608224319,797331825107971911,12613184106089095567,2356055440606830895,16224492639090747967,212121204165424112,17343610780254175002,6408983955639056413,16068885667999446671,1010252356889033089,7018353577114779665,6582896727882947393,9627431424580998341,12988578271302629809,16236906712727613712,12614141837099204944,12763523721306571460,9358229894819131922,11592003104002859357,10021747183400390133,12760315206252499522,17699391802276780466,11592002322050376024,10083594832181281088,10528835425810743775,11020556786194352368,5699796898481674420,6133358108890978448,13839402323185638896,6580129956940267524,8500613893592930175,3600223161481665435,2478406218640652175,4765056244998188017,11033239513622187553,1004497615034876129,16069602891107750154,1613192972196644704,3110673933158125078,10021706407064297809,1302738857447692785,1360179808293880848,16235724175647506462,12758699810221046768,1013802569852128752,1153204197506616853,4722939050228515072,4991114563002408843,11591984055812362501,16797846194953852183,12685250436452638464,2167040954071073792,12175632825673877760,4686158430736767113,1153969655057219648,9908233677316927899,576702577510042609,134746128]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := [[w11,w2,w1,w29,w147],[w2,w3,w1,w29,w147,w427],[w319,w2,w3,w1,w29,w147],[w159,w13,w3,w1,w29,w147],[w13,w2,w3,w1,w29,w147,w201],[w151,w13,w2,w3,w1,w29,w147],[w13,w2,w3,w24,w1,w147],[w13,w2,w3,w29,w147,w202],[w158,w13,w2,w3,w29,w147],[w2,w472,w3,w1,w29,w147],[w473,w2,w3,w1,w29,w147],[w2,w3,w1,w474,w29,w147],[w475,w2,w3,w1,w29,w147],[w2,w3,w7,w1,w29,w147],[w2,w15,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w476],[w2,w3,w1,w477,w29,w147],[w151,w9,w2,w3,w1,w29,w147],[w158,w9,w2,w3,w29,w147],[w2,w3,w134,w1,w29,w147],[w135,w2,w3,w1,w29,w147],[w478,w2,w3,w1,w29,w147],[w14,w2,w3,w1,w29,w147,w432],[w2,w3,w1,w29,w147,w432],[w433,w2,w3,w1,w29,w147],[w14,w2,w325,w3,w1,w29,w147],[w2,w325,w3,w1,w29,w147],[w14,w152,w3,w1,w29,w147],[w14,w159,w3,w1,w29,w147],[w14,w2,w3,w1,w29,w147,w201],[w274,w14,w2,w3,w1,w29,w147],[w14,w2,w3,w24,w1,w147],[w2,w3,w340,w1,w29,w147],[w2,w340,w1,w29,w147],[w235,w2,w3,w1,w29,w147],[w235,w2,w1,w29,w147],[w146,w2,w3,w1,w29,w147],[w152,w3,w1,w29,w147,w344],[w152,w2,w17,w3,w1,w29,w147],[w152,w2,w3,w1,w60,w29,w147],[w18,w152,w2,w3,w1,w29,w147],[w21,w152,w2,w3,w1,w29,w147],[w152,w2,w3,w1,w29,w147,w201],[w151,w152,w2,w3,w1,w29,w147],[w152,w2,w3,w24,w1,w147],[w152,w2,w3,w1,w29,w147,w202],[w158,w152,w2,w3,w1,w29,w147],[w159,w3,w1,w29,w147,w344],[w2,w3,w1,w60,w29,w147,w344],[w21,w2,w3,w1,w29,w147,w344],[w2,w3,w1,w29,w147,w344,w201],[w2,w438,w3,w1,w29,w147],[w479,w2,w3,w1,w29,w147],[w2,w3,w24,w1,w147,w344],[w2,w3,w1,w29,w147,w344,w202],[w158,w2,w3,w1,w29,w147,w344],[w2,w3,w480,w1,w29,w147],[w2,w3,w440,w1,w29,w147],[w2,w241,w3,w1,w29,w147],[w2,w3,w351,w1,w29,w147],[w2,w3,w1,w352,w147],[w355,w159,w3,w1,w29,w147],[w355,w2,w17,w3,w1,w29,w147],[w355,w2,w3,w1,w60,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 608) (nx := s21_x_6) (decHints s21_P 4043 [9799974194967249844,4612816982193119711,80787312087423156,52267050466938352,16429202097242980363,4910730453379728976,3702152410701169958,17294419609959610470,85574990809831949,3201825910776160,9674899845293146291,360676462875186709,12682629475673481439,4995633312604031824,5048042618325359349,6200049359262892132,383053130821595237,2690338586268231248,12765085173259653717,6056868589934559838,1028299430305854389,12740320869219201247,18353951205224398515,16957581736149992597,6683083797129021029,73521398363949137,5844442920945516769,2604228536246063345,5827955204209384945,5769140812446896144,6366359370468098193,7225232449954100224,6421589566317138182,18139291595203263473,11434422980348066317,11591998216868288785,1049865456020620635,16150466678520397598,16211534464838580464,675386496536936628,7926631050269190974,5788538462623817835,1033020108585169120,7764212801154930283,14946080891555090021,13862608952301194177,16090805871900867595,16163425376273304224,7052768912313045023,1288140913973202533,2383003583015817764,80541091742228769,9286706116392206561,16222614647610638561,1018957068613354115,12754759366725394689,2455061378130185744,2657444503529333025,7078572038522293778,5053679157878547042,9664181805378560514,7363773665375585041,2067757770838389008,806179658165268758,3769528436732879074,3473416675435159064,1319803230041014795,1306926056247207250,2789611844575312670,4909808774531978930,1446817681914467393,16232184791407284964,797152604786378994,16274022104018519044,2379097645185373249,1243297049357852996,1300995007097115364,1733349355265476624,4473271667193365614,7197970550731589704,801097988358555204,7507808860356305220,1599083629462859953,4662988432484802822,4707479946325658416,7197920178582377973,798970095192643140,11335859747528204612,1593346583887504643,3476850063132814161,16074266348584231947,460530506522530737,1517169572110674731,1782051166219964174,10454283082862163441,6102904380436386145,1288078903006593616,6126308783911133198,7018031423137308460,3558126126002143333,1445974416622104678,9027019205656866,72076483341525938,16144014889495571984,4522544964374033,16305568050047881217,2164137958698779665,2492048183413741755,17938877454354612769,1155454852415562674,1157433900493969689,580402561653016584,17501019136034135822,2172388815352955049,12698746658198218208,10050980861202435,4794954764534259458,3183075174023860450,9098617672586464,17605643114098876242,3675731826804204197,13059087874375287728,5543963791089406851,13514157808738048,832040237400260627,50384815635018207,1216010245328539120,135683093446033632,135701853717266974,12744993624154519902,6056784518926318336,16307569445027594891,2622186357908902289,7061854386273789026,7014464335554674720,16144102848283543633,16611145483815761,198685076434605771,22525007608286384,2571906306252332939,802837767067242299,12993379564173335026,5030304777977247923,13168773930095297019,13969973304236622783,1005506415295157173,810847412605946651,16308136469047615012,11394404078778989814,6429893296802478475,16311669302176673010,5872939690290920977,17382488290053129523,16072807441556509052,5845993548494910913,1157473554434950113,1015153744293159312,1225287735277917184,9490883085182107664,1591478645257080312,75999343514018133,16072789410424332046,10234569933481550529,14925125342534348811,7926794531480747526,1779278155048083563,4693107197554739615,13177829675338973505,16257133605415886400,5089312817551696128,2414177137760928064,10035158242212004881,5973052118324448065,12744980980045046100,17603268069789996307,4661749110465968909,1731966395162354699,9410477047321004057,13009004021317732497,10706323933125907608,18166949743138044041,9888207726506534025,11476004766103500888,15122951774933633109,5009022618180505476,1029270826172824459,4957601951169949919,10168562600526524639,292173285046304949,4975916553981526286,16159443881299315595,16113067981483099458,6332269012375853777,2181223559577551328,17524558184609833186,6224878531970325789,12992552730909302562,7044156630755391036,3395222303417713478,4269765480962606005,1227393286362298624,2604325547811013824,1006210110599544684,13899156640922942291,7187694287653716410,1004551065791363899,2159507967590282075,3169214397343248620,2098147460438567745,18239312534584372224,18424861935632382887,12912865427375074845,12952276454577517491,18121353769864642483,16139601116671511323,2160706629382399201,17454560464703531870,13812790420514696733,2158925282953544625,4255369894728973182,10574465527272616073,6862355212539126713,67467011545076668,13875060465000832772,2158023626339953674,12948904183704765086,12546462798149956673,7886049062271312351,16107899092738951877,12949185981001568193,3521723015310211779,18103128740775982005,16005214444290308923,9587624309937385695,14666070944457511839,6052291503440769253,4991452235282783733,13141470589579293250,2242226026402745955,3395135499926560763,17670782798291645451,7368275069891723037,12988861751238589243,9894862416707277745,11293826879529546005,10643478574091931225,18209726610120862003,1216169858916773661,5534723765167016799,12731746631473476016,13627311977714182928,4542795776819130551,795800891136084806,17086077231897112756,16076455437155397812,16276003822550102241,17428665704334106108,824634479727404149,2159741963536826295,14934768755150108575,14627779630995296365,6229592842054906085,4775299066797357925,4282674711963238322,2160548856673025019,6679092214808509311,18110376261175737115,3622089208868237791,16140652522055146994,6895490698806803824,17698955066426348851,13836471022482001181,17684621353056931412,18287132228413903629,18313430173741719325,2171783100257674496,7053478086524954934,3795315289850455603,4121832573970359333,12744968766245518137,12910415712581856761,3905574309013949936,198548375814155094,4903181064754967299,144717378467608075,4313636950648795359,17438746001710594334,16125998228106627853,13456820578187021488,3621548598944271955,3918520015321994898,829565258622382382,7607479395355209203,7071885282861257299,7125365734139650596,582679616077243941,7234303175463928454,7536077689771825297,2766712688780258808,1226683497928869416,7016802841626280214,16312708716214903909,5828046192223871586,8237758893243113750,16072065256195781234,14948277281402601169,206947929586589615,8302157411972734769,16291564884004449783,8081431213685289840,3311148678075908831,795783841944974240,2532189796647712102,17925364653365990165,3122690217956577325,3508357244211258032,6008333118481281247,1018728319169077938,4915231749788636483,6210499216817533707,14056602309070042470,1180052186816589304,16151639114146731536,2748714061383352352,16168827002118278661,1460538838610927707,4702112140726911300,3320354558676649262,4661510254714749663,1842217516400513088,10440482208675349534,5280832596962612290,1731931215734868782,9842822611548571673,16153840742292365535,11457966184629311625,3311702926659809512,5238891741990543121,4818926231714062475,9228122138311213963,374736516144820704,17501019135940943678,7002523338335587085,4811123446321464544,16081352811635641134,811786118875707410,16072039831821168117,3311566025328444690,16092878842971368657,17528946788450782417,3313722730915049773,4779767477583340145,16225892435822400069,6214706760688288779,7148968203365048075,1526439089504469830,76720730229391681,10575794630862122828,4265818801757635145,3691653403597085612,4590253298147319611,1347436119016541715,1347494673167352619,4324355192560763572,4742804120386087984,3725377541632049731,2512862486860981051,7040326062625225524,1587]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := [[w355,w18,w2,w3,w1,w29,w147],[w355,w21,w2,w3,w1,w29,w147],[w355,w2,w3,w1,w29,w147,w201],[w355,w151,w2,w3,w1,w29,w147],[w355,w2,w3,w24,w1,w147],[w355,w2,w3,w1,w29,w147,w202],[w355,w158,w2,w3,w1,w29,w147],[w2,w3,w481,w1,w29,w147],[w244,w2,w3,w1,w29,w147],[w159,w2,w3,w1,w356,w29,w147],[w159,w2,w3,w356,w29,w147],[w2,w3,w356,w29,w147],[w159,w156,w2,w3,w1,w29,w147],[w159,w156,w2,w3,w29,w147],[w156,w2,w3,w1,w29,w147],[w156,w2,w3,w29,w147],[w159,w209,w2,w3,w1,w147],[w209,w2,w3,w1,w147],[w159,w2,w3,w1,w60,w29,w147],[w21,w159,w2,w3,w1,w29,w147],[w159,w2,w3,w1,w29,w147,w201],[w159,w2,w3,w24,w1,w147],[w159,w2,w3,w1,w29,w147,w202],[w158,w159,w2,w3,w1,w29,w147],[w2,w3,w20,w1,w29,w147],[w2,w482,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w437],[w483,w2,w3,w1,w29,w147],[w484,w2,w3,w1,w29,w147],[w2,w17,w3,w60,w29,w147],[w2,w17,w3,w24,w1,w147],[w125,w3,w1,w29,w147],[w126,w2,w3,w1,w29,w147],[w126,w3,w1,w29,w147],[w2,w364,w3,w1,w60,w29,w147],[w151,w2,w3,w1,w60,w29,w147],[w2,w3,w24,w60,w147],[w2,w3,w1,w485,w29,w147],[w143,w2,w3,w1,w29,w147],[w2,w136,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w328],[w2,w3,w1,w486,w29,w147],[w2,w137,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w177],[w2,w3,w450,w1,w29,w147],[w21,w2,w364,w3,w1,w29,w147],[w151,w21,w2,w3,w1,w29,w147],[w21,w2,w3,w24,w1,w147],[w21,w2,w3,w24,w147],[w2,w3,w451,w1,w29,w147],[w151,w2,w364,w1,w29,w147],[w2,w364,w3,w1,w376,w29,w147],[w377,w2,w364,w3,w1,w29,w147],[w377,w2,w3,w1,w29,w147],[w274,w2,w364,w3,w1,w29],[w2,w364,w3,w1,w29,w147,w201],[w2,w364,w3,w1,w29,w201],[w2,w364,w1,w29,w147,w201],[w2,w364,w3,w24,w1,w147],[w2,w364,w3,w1,w29,w147,w202],[w158,w2,w364,w3,w1,w29,w147],[w383,w2,w3,w1,w29,w147,w201],[w383,w3,w1,w29,w147,w201],[w383,w3,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 608) (nx := s21_x_6) (decHints s21_P 3744 [12917244172304597684,3100890032111858450,10461284428918501419,16443120749138551961,10609138644495833904,16117257445142367801,48495903315459760,12397876238299475116,12881643763938405376,4734325215551701939,3972983281642594740,3311187765805101279,17417709900895828961,1384067159862252077,9287285818896909070,4846781476715115324,3842028837621809682,17520168260181291859,806623596056372601,1005204952953602484,3310490230429324441,4087876690712801744,3310766510777956547,12988858390544659122,2177019157117489969,17343715155669725364,2512739259421819181,311080358266997580,13018514475291186195,4662408805906385728,12803772081979306763,4768734839860998320,5130577591190826483,16083211277193911054,17371319714036268322,3310201462632485165,15072977044328428385,17524679613196796979,2604263887627225869,3665704951104024051,16588461933206682672,3693868360911664432,3832565762274570244,13910003242163985,17452630721317363763,12908211479818408749,5996089019019146851,1599731411170876467,2468291540357878305,2172183275330725361,207450224586793697,1733346056728486065,2635392092780765460,10412763794829887774,6379657051302273064,2572209579284927017,2492910147963719208,2464363965763324347,2906285069023704456,3310362202050993704,16072830097253515875,6143721696962881330,10644604699920425538,7125401793811194427,2468606742873818709,17447983866406126934,16329258584537785133,2679119669756112370,7590287360759928286,2172517749155376626,5900396251936268581,1419004565060981330,2672518392977714077,2572183269051998923,1009618182084805120,13349199624856022050,3665696119194817459,6823557502553178700,3256910927516751842,16078525040482464479,2571804131302430258,3310394227188166686,10643053883529962227,2676920907410451954,1009336733551961566,4469838027858120194,16146214025712190175,2369056072970401104,4818585529443672144,6031237852931570434,12253717206175445216,2513097516487930592,4818574182439579728,379110512598577159,2675140678099586389,4288603276192004901,4268886609103728725,3312171984819040482,802471062297240211,5972431587783866594,6226602773697877986,3310341486980227685,801844430534390292,2356894574034612402,11830379742188581387,16092834488529529915,12947990869630438466,2572158116904512274,3310360896112503611,16081293256729246676,17562554978062809666,2572191251838995692,4292839963058356447,2021536556267057353,868614945628898015,8017215530927800516,4251489166965272608,6080687301351056304,3311846962857851660,12718473465349680917,12745252070051483155,13741524502766077123,11390411728510979582,17492226303484737804,3687337531178693933,16091609225948960134,13079518012429431618,16088315756520156668,4275993982607971313,2690040057105175477,6137826740335164196,17349927208896820683,16106330154341829730,18226799059200067922,16114197922436526303,18109782952143495986,13714269201053500717,865276265953963504,18244890310630453983,8120191631605424941,3410033584011420431,14926944979826958119,157046235041237878,4818584010766036474,3312174522409607086,8120661789913545301,3311380336850366663,13043606354421561174,3244092852288170770,16072236959600200528,14650427657928269553,905799824439522613,14079061448292969977,849861903669153984,14204568777336610572,2685182346050022896,7392148091718681123,16073720032362447883,16164826787205154098,6824771962824051792,6220279454980857526,14684925765484831455,153931757293818054,2166304959528828960,18262888641855520,1018306238203162850,2306126860966104613,18051645004906752,12540273292971382294,1161396404557864449,12916273013019651073,3310463764713378835,4730167759016102,1224997790610951681,52088199615361164,292173491166314513,10643660208156106880,2758100735757770899,1224994586533185062,6980591593826156566,1161476806199542113,1153209705872490753,1157706924519592160,17573489644753913982,1215989560578703458,9260492649961885952,16095304184149053920,10232460520437293281,5620789207627972831,1445094102422072833,3336427632948982923,3310516553780172101,7716098500105122230,2603117135396552881,3323691770038853920,1216599879681073887,16275883850962743522,16293480443991232034,7716550597564010897,3325541166230875681,4259875707538989791,12837148660182790434,16079188634010479382,1519544326940009664,17401956423863349654,9358904306168297005,1013436220440654049,16075063111674760696,12875812479643640178,1015561932647633666,16229593246021316952,17874245355177238835,1666071359890592245,17614387142606132079,7743708620799301421,3311238500743582059,8277585526150848272,7727066389826166552,16098982677055566559,18118790159988602560,7740305387498227501,5068262989646164703,2166766154228844070,1590001338379604358,7767326184756876849,3510017359662067921,17597309086071468128,1744027949129201453,224634864508203022,17357167134836834483,1636142760096756096,13897981510093239985,2170527071821766135,1238790557570482492,13972186911056292715,3714362695150671544,2158317230062953100,16285581680226525806,16307782748941189648,1809921351072886256,16291403775684817433,12760596667515203969,4026744988633665011,3617560578512630587,9446442611639395252,13264990624063494273,1225842228445909782,579609962863932300,7089903182425448673,2167751316903322212,3568566246473666822,9325770748801910376,433202502059516363,2170981737106071731,17357436059870429217,9588713178963485,2670108875604115682,11176158573040426766,325067320954322976,17374271773876486176,16275775957590151301,3312154392995438074,9430329963506229013,8659842641812328486,1743201435215008529,685355876986576641,4504701453240816,13847495922144051217,7305228784971546808,7277922967598948964,1225375271132485221,1225003636163087536,2161926961603411990,6917825950273667807,3312421824184930390,1694162048079028519,36047495297186694,9303173351719071256,1159742340977798641,12889673291211474945,2168516309360515099,5201077989844463096,9812776102869905632,94014710922211552,3310711836329766913,1183040899111903106,13398227446086508048,2021764417803368944,11509494859119173376,18267408230450827515,17510804446247970861,16121181337726980653,17417722067824803714,10583179379662243885,10677515945210947618,172708357829015867,5828223070585884898,7053262835893289186,10504797217424811605,7306624458997601171,9670044884363810438,3788336001156082614,9608538890238834875,9322789541453828326,16250312057851810486,7354757720443347255,5864121782503530369,13287467287399799142,9828689851482278843,1842280113133457414,9833941806279946629,16145651233366007910,16177238072127905920,9430680419295223889,395763244155666817,1591474987855963678,10814855839238985238,1996989511705395606,1627371243500296382,1233567251692623381,3537604024856665880,10068003159263286808,16796598925710142961,3321490597614214673,16265082044512181177,7018128115496903044,10583272298316654693,16092787983604081004,2275126828658982290,16240159335787142328,1270823839084000609,4120220862752476033,8825500635135701175,9178135027423017489,11736226297316781552,1554550083093671412,17327931578333991275,3310393810422434093,17955272389858103559,11736223295975534074,16107737532358864374,6153639276944685474,3110581289163822358,1991399266837004368,6981012827518787889,6633223683778340373,10439741504548354833,5844752831419410705,1495200578411914782,13376499116111950606,16240286795825819132,3836090867866726740,2170311799383135571,4702005758466480325,4472327412623007509,17573419666309689627,1527656806536569319,18308678529054450399,2135514436114527495,11736127470117850644,10034381402898371614,1518910107064488676,17604468547262522079,4661519381255265293,1035]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_3 : List (List Nat) := [[w237,w2,w3,w1,w29,w147,w201],[w237,w2,w3,w1,w29,w147],[w237,w3,w1,w29,w147,w201],[w237,w3,w1,w29,w147],[w151,w2,w3,w1,w29,w147,w201],[w151,w2,w3,w1,w29,w201],[w274,w2,w1,w29,w147,w201],[w2,w3,w24,w1,w147,w201],[w2,w3,w420,w1,w29,w147,w201],[w158,w2,w3,w1,w29,w147,w201],[w2,w3,w341,w1,w29,w147],[w2,w3,w1,w208,w147,w201],[w2,w3,w1,w208,w147],[w2,w270,w3,w1,w29,w147],[w151,w2,w3,w1,w389,w29,w147],[w151,w2,w3,w347,w1,w29,w147],[w2,w3,w347,w1,w29,w147],[w151,w274,w2,w3,w1,w29,w147],[w151,w274,w2,w3,w1,w29],[w151,w274,w2,w1,w29,w147],[w151,w2,w3,w24,w1,w147],[w151,w2,w3,w420,w1,w29,w147],[w151,w2,w3,w1,w29,w147,w202],[w151,w158,w2,w3,w1,w29,w147],[w151,w471,w2,w3,w1,w29,w147],[w2,w457,w3,w1,w29,w147],[w2,w458,w3,w1,w29,w147],[w274,w2,w3,w24,w1,w147],[w158,w274,w2,w3,w1,w29,w147],[w163,w2,w3,w24,w1,w147],[w2,w3,w24,w1,w366,w147],[w281,w2,w3,w24,w1,w147],[w168,w2,w3,w24,w1,w147],[w2,w367,w3,w24,w1,w147],[w2,w3,w24,w1,w317,w147],[w170,w2,w3,w24,w1,w147],[w487,w2,w3,w24,w1,w147],[w2,w3,w293,w24,w1,w147],[w2,w3,w24,w1,w147,w164],[w381,w2,w3,w24,w1,w147],[w167,w2,w3,w24,w1,w147],[w2,w3,w24,w420,w1,w147],[w2,w3,w24,w147,w202],[w158,w2,w3,w24,w1,w147],[w158,w2,w3,w24,w147],[w2,w3,w1,w466,w29,w147],[w2,w3,w420,w1,w422,w29,w147],[w2,w3,w1,w422,w29,w147],[w467,w2,w3,w420,w1,w29,w147],[w467,w2,w3,w1,w29,w147],[w158,w2,w3,w420,w29,w147],[w2,w3,w420,w29,w147,w202],[w456,w3,w1,w29,w147],[w337,w2,w3,w1,w29,w147],[w337,w3,w1,w29,w147],[w2,w488,w3,w1,w29,w147],[w236,w2,w3,w1,w29,w147],[w158,w2,w231,w3,w1,w29,w147],[w2,w231,w3,w1,w29,w147],[w158,w232,w2,w3,w1,w29,w147],[w158,w2,w3,w205,w1,w29,w147],[w2,w3,w205,w1,w29,w147],[w158,w2,w313,w3,w1,w29,w147],[w2,w313,w3,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelN true s21_T 7 s21_d_7_3 := levelStep_fast (nl := 608) (nx := s21_x_6) (decHints s21_P 3436 [14448593108376566545,3392251624873603923,17561295124493508113,3216378366176521757,12889042407757308193,4675321224969134369,16285580173202559490,1018853932456873458,10241482612474318369,2166837934809932255,2171494641756639714,1238228085240946453,3725536504305367902,1779425626469309939,3714352580656291710,2399061740623380703,12831339943119888609,4746563271721427235,12763829294491361057,17448830480998808339,17405055700080390629,1518649013076095717,17390994363806614302,3321458855079176749,11181859032140381717,13343629211156462353,2168533874374720411,7018127813200427928,2021576467339941398,16240282511774979606,6116278853029990757,13487712105213195233,2157754027972801247,3310439387306603279,7723094103767048698,16074409069354285537,3310429379413360306,3310458184736497932,1013328866324898092,1294205320216772971,16074861447187084117,3824416319788160946,1377561363220730168,1369376873041891344,3873903902962561971,1156879815480719409,5971545903181771056,1419442096870125910,14042516305586205407,1157440579290541560,3463285894961082640,17428787638626550497,16145423220347892529,877625646310023185,6773710712771560160,14105802936451943937,5971547908375562440,3310957003260627736,1886436365939110171,13924031374672560097,13654651334584098577,810698454101836048,16074403748509209311,14041954368167549586,1351409839458171920,2890797836181126155,3108292700758204206,148867281127006850,1018306243068555490,13347422627864448548,2865097665446223395,16310281790884279582,1347000224198114097,6419896765942792497,12406845493970082065,3570141877925654753,652485606344700209,10773649450241366288,9913286143725608595,4306249947739470771,12817315049446119454,1009847781438737923,16146275675039205377,14712680402835769851,3310573302395565280,16221545711444448921,7019168001511477648,1756711821514463576,13343586810468218990,16265765698823262697,9286241981199646815,3679781973654691664,1591571004500351032,7307201864448497286,1593350810440289054,4018019698865288803,13897907436906062911,16082586128790450229,14041959962266956242,3310352631654869786,18248481738770670028,1228632007756102957,17357332191240986106,10583367327432128301,15194879674088889876,4022522691724374837,63347689568916191,10633250582674026513,1421788602153965849,3311011716849144625,17308091116449649548,12754353680199965741,6178684285274468626,1273724784125877745,15194896756972403481,3311005646532348955,1294206052488831389,2168117289517547963,12767796562163004160,6454521709070385942,12746182217377378617,3883218891132996667,1216971552906752275,64797951525851953,5877445775716264747,1377925336776029665,5630435416547091285,1216608389264724513,144363686576914658,2171264032603001058,7053443155825628438,16213029168476989009,76000327542840833,16145405823793627406,1720635839226060308,796606975613735392,72306071551672801,1291739177445404897,17802216916427063519,3314052421690400301,17501796780823409132,16074722417902566957,2168014191407863266,1247867502470941542,1537527462588645648,1252305136035500814,16171913825547759622,16086304689519209969,16072794990141377216,12689156606186441442,1104190549859266048,320563774918680350,16173502544909039374,16203439030502567410,50014632204247472,12691621054712492574,3310327638908403876,11609140685487938520,1955126162647397087,16347867655894469387,3311465216037953550,17441063991113543934,16205409351754281005,2246716433218865984,4612039283783174939,17500830596173002507,792828903901367107,12731804188145922272,8277417104830756020,18208861977866863798,6858406845447884077,3310267969286729904,16072785279784585087,16077300642766260466,13775932782510209522,2157816998698742495,12829377847889158152,536736762997956385,16149395869239474702,4471778519631736309,2164572333686173707,1004313830696869899,3310392274654060652,17645120933262844159,16095303911969163053,3319399354454769923,1157706902591865311,4629123040997667083,17345054171854814705,63364859673187885,1241869663362326273,16213041142040019167,16069142611105941168,4463315102915958275,4587201954462699904,3310427261506685871,17007493106839761303,12699581418792693242,15005426627026693626,13703873299943608090,11578773334995629242,3310442598569609739,11570555650381382039,12703493730561687969,16068865319240744436,3111620874080531,1431878654465359361,79676879239319042,16146213952379624286,12745212097291411472,49551750670168241,1010806816547801886,1009896198910500609,16946472612541947662,65880485644325599,4464496454879002847,17343608941979099233,13610686230023834594,12731732223266256052,16071951953809158960,12929885054317754387,13924561685674278384,3310990474429141983,3704824159040111543,4545222607446926047,3242875671756857137,27371195550597165,16130783309929373515,2467392088810979619,484188718596563935,12745199306394419920,4468736171178003968,1948681512955134175,12804608049938554891,11736114600580431360,9803763406831743799,16100569938693185280,3312128688138450467,17880380235856469834,36856883344806461,1004328465671118667,4105016728278188252,1005110892010796208,4463191163896530763,17631609050461063952,3312161328236058413,12685721716489641979,12684530045756259828,4466202896163290612,2584870492621076418,94020559790148365,3562594055920427999,4519683726441985,3311710406878290027,17500828920342306782,15145034912651746814,17777591290204218079,9956879338822508605,4463373654654004721,17664207917061234674,17777605215171355197,16141813594192603661,86658069090402480,7732124821781279150,7124469825299023536,11109799767313174020,17323940852978811185,4845292876993667901,27934173608358879,12752557033824305388,17500723366967442511,2512903236423376647,1431969025668558334,15194929835947515649,2584822360553958904,135884510236761859,135761236203536928,10620051013801353363,946845555487809542,5828253862347341856,229772650042507490,1216098609269183766,16146214458967352544,1599168057643696148,10021652736199745326,13836609732227449121,1153253561682178899,72356665764208977,7642028785197449232,1733346056755744992,16145422282974572625,16145932674607231333,10705059672945985122,616995215601078930,4258526771036076830,664660278697330833,367351855666168080,3495075887476253663,2163246681527798240,16168826864576900613,6941846949421244501,7734392935308223744,3311013657416762128,1255572873592837789,13835902896033459027,5238039175831291576,6076170454850374539,1932852471722455521,799020947154955019,2450662855727530164,3323691770039904721,1216599875687330015,17933916328988946914,16222795086870789917,1521696270464917025,12856389606428254571,13771429497551330550,3248134623529775585,2508904212628054635,10979232818987799085,3319186019094608315,1156888602958895120,2396402685508983006,63335035182334241,1733912927952482561,12695081040387914846,3313489779834761951,14331001837166059965,10609900476386116067,8965349106311312,17373255546262390030,16153288988475646088,5971811854820127058,63615551850356960,9376831833563464224,16332882323594940642,13844312275032342593,10642043762670571041,233607021735313440,2666166322701795840,4463264309356548320,15221587388084314307,10328182567115710944,3737706435019410953,3737716334130507267,2157528650956750347,1432163249686648137,302830791377116675,2396233042410856750,18442767397853856016,16178669229633945645,3311237542171377938,2161922435200319949,17564321218690121953,270498556442334013,16145699556024713276,9869061605882847248,1393829093304499023,3316395208479022593,12795452848592486623,13347420284694595859,12817395173093990547,4785203834292619,1771536291901538441,580981978477837808,8]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_4 : List (List Nat) := [[w2,w489,w3,w1,w29,w147],[w2,w3,w424,w1,w29,w147],[w2,w490,w3,w1,w29,w147]]
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelN true s21_T 7 s21_d_7_4 := levelStep_fast (nl := 608) (nx := s21_x_6) (decHints s21_P 150 [9431192800162107874,16285597765388603618,16213592949250982400,1593753865844825633,1448349142912983653,16518179466251473938,797187781072109073,16213381838723416321,1302686069691239255,1826589786121312302,1013327611695075358,10068005980196048400,187]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := ((s21_d_7_0 ++ s21_d_7_1) ++ (s21_d_7_2 ++ (s21_d_7_3 ++ s21_d_7_4)))
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append (LevelN_append s21_l_7_0 s21_l_7_1) (LevelN_append s21_l_7_2 (LevelN_append s21_l_7_3 s21_l_7_4)))
def s21_x_7 := toC16 s21_d_7
set_option maxHeartbeats 0 in
theorem s21_n_7 : 259 = s21_d_7.length := by decide +kernel
def s21_d_8 : List (List Nat) := [[w12,w2,w3,w1,w29,w147],[w2,w3,w0,w1,w29,w147],[w4,w2,w3,w1,w29,w147],[w5,w2,w3,w1,w29,w147],[w13,w2,w3,w1,w29,w147],[w2,w3,w1,w8,w29,w147],[w9,w2,w3,w1,w29,w147],[w14,w2,w3,w1,w29,w147],[w152,w2,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w344],[w355,w2,w3,w1,w29,w147],[w159,w2,w3,w1,w29,w147],[w2,w17,w3,w1,w29,w147],[w2,w3,w1,w60,w29,w147],[w18,w2,w3,w1,w29,w147],[w21,w2,w3,w1,w29,w147],[w2,w364,w3,w1,w29,w147],[w2,w3,w1,w29,w147,w201],[w151,w2,w3,w1,w29,w147],[w274,w2,w3,w1,w29,w147],[w2,w3,w24,w1,w147],[w2,w3,w420,w1,w29,w147],[w2,w3,w1,w29,w147,w202],[w158,w2,w3,w1,w29,w147],[w471,w2,w3,w1,w29,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 259) (nx := s21_x_7) (decHints s21_P 1910 [13310587626739775668,14131249670819375942,12988932778766688065,13297804619330166616,16468334337486195528,15604221023864294896,13078470395823464331,1103577419362866928,15615022293446895345,10025292880256600858,10055150981927330322,4256503844375502609,12858042000304988401,3246522619537812246,17013523030218647567,1006852681267915250,1093545652167855999,12894266364865147428,10034632457655750129,7717116067100275083,4739065874770499252,5489704001929606172,10032765533127570827,16236693696777636255,2157419088825303217,1535469172809483264,9426279352682722315,7721055904035146635,2432537735886992975,17462416192591688428,2934288800026845060,3359557340460462607,10082449259772375691,10734442903740744159,9378995788702618079,17056521844465595128,8031887149435982303,7728999596261611256,1013837655716704363,1006748077760908939,13897828899704320172,5363603194611337995,7749406236465204107,6077805884183611060,12682330526078673375,17297322339074797392,5957995604222196749,13310021540109135883,2790754983768910614,10528838552726440734,12763829418265880242,12784349481261939475,13989572765433293590,2159113950952450849,17776484113133777586,10046196361213402381,12823702432163763892,2039780740420028086,573482460099442356,13009563692560242356,1532682104584760086,12759575091558484766,5722785489823745712,3388596646348851997,12707737256493511613,16069336172104452280,5696577899419601600,4262326894006860543,2372657492542923250,9162769924257001984,17560309019145104129,17293927036653130525,3171315548634000397,16080085876801768256,13009478200643502401,10036746257906972856,17921350198888251844,5621019599248602226,5239009207846734731,10034406496819797774,13006319834714339509,17344982800034477120,18207860564600767525,5931894180119885274,15056249685864567522,12626944312833176306,4280659888292635583,13787857296961273685,12325773988922723824,9175270569939742943,1004961006355639081,1004896624190628477,5240136677876417209,5368162711259548555,13050860758784248715,10034517963128391860,9011131889502179551,12890581177824135348,17434911767912614744,9508518575140501055,10164048508534610239,4662364016068654347,17561592304381186290,4551519898747172381,17776468551404578290,3071213877001961259,3454527117050627887,17461174117464376823,17444678116484969830,6705623129960538738,13654697479075925899,8283592957059330595,18410529663017427247,1193199571219666371,3170833759298842763,12770893474505374464,13892494276271343286,17425536142424415233,15500810938401157211,1736155284189393259,1157439126748853232,10732467077886689324,13310026620446249439,9358316658385557750,14108036964315690672,18383670566358683123,7716550088274604290,17377404402541180113,18001133032338176029,1635206247398752568,12952846367722531644,7715949753113952710,17566801479528189803,12783735508274289933,7718255927213208502,9350013908205089131,17777591351408385899,14778729431676924280,7786147272709525377,12770911066816199560,9331887440969952022,12784336947132150145,12720066263825571606,1780281745357010136,347001531621469035,5570112441037209628,18195069492651590111,13835832184720527697,5552234051805333490,17365946558875375281,18411241949403142173,4327378702210907149,198206831107771888,13291521677647108280,16517945951415654483,10363900589656514433,17914180850152081081,13622817249185807629,16105593052392785141,16107438505052769665,13622808671302945169,6179184275216698303,1120473082872173023,1976993371492060944,500959214845500913,10511375108707710335,1805691180992559293,2157965154304442251,16117240931807256890,17375433955387242641,16070812420050645483,13770757586363881377,17776073964072071455,16070800342390881286,10439081985285421985,1004619290469581771,10205683677434879917,13622808466093750351,14946187941676835832,2054143602186525936,9254653078771928568,4301483274698690363,4289868920505053663,4043660975217556511,2445770165869644792,12469890888549072015,3242415766771118559,17918993819504279183,11597079057847069965,7716021889566447797,14751154509579228849,17316161144440429585,3742796632204623117,13970480903070112949,14483223528441236243,4394616993594867087,5848470924752190641,8431119971503051,2158578661424894431,6875707758298128379,2157557673969526256,17712441958795960092,16138682210093853683,5412754601784635537,13969985852792554447,18000724488820321526,535746040045461420,161857688783680907,15271739677171058027,5328778689293238751,5962768932097688784,17081577444473633679,1004333510761909744,1004312402167510524,13061266138509783292,7748145264506744918,3255402101797363055,13798842309070747695,7716549956319230134,9435570964746981227,17374481761016156881,7749883456495464924,7716551624897343339,13164420931079479054,9436926710775644918,12809036346363629419,17919941583192899270,2161533254050487581,2160832680763100093,1139938390204272861,13887146254645720111,8002452253769210881,7722249042231538418,18279877791770824555,3172423857847848731,3026295786864323584,16069043576488570096,16623963864406363808,6246777182535618033,17396025153113088479,7715477459913743901,2026269941677076843,17777155776396094411,6246798093742111757,16077307398696334795,13164314117844704704,17358756888231791382,398302973197]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_x_8 := toC16 s21_d_8
theorem s21_n_8 : 25 = s21_d_8.length := rfl
def s21_d_9 : List (List Nat) := [[w2,w3,w1,w29,w147]]
set_option maxHeartbeats 0 in
theorem s21_l_9 : LevelN true s21_T 9 s21_d_9 := levelStep_fast (nl := 25) (nx := s21_x_8) (decHints s21_P 42 [13658693837130047357,15051008982297474335,2374082072138416383,14902359349815727647,17807075640893836798,5759238066586836864,5728312614402729202,1067301296882388467]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 10 := lowSearch s21_B s21_l_9 (by decide +kernel)

def stop_T := 1085929437848599290
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,21,29),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689292520605548544,8,[3,0,2,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,10,[3,0,2,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
def stop_Z : List SliceD := [(3689292520605548544,8,[3,0,2,5],false),(3689348814741910323,10,[3,0,2,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,25,27,28,29,30,31,32,36,40,41,42,43,44,45,46,47,48,52,56,57,58,59],[0,2,8,10,16,18,21,22,23,24,26,33,34,35,37,38,39,49,50,51,53,54,55,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,33554432,134217728,268435456,536870912,1073741824,2147483648,4294967296,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,4503599627370496,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,4,256,1024,65536,262144,2097152,4194304,8388608,16777216,67108864,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_10 : List (List Nat) := [[w2,w3,w1,w29,w147,w491]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 30 [135422474397286656,16221404015425880382,128880549377]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17360814635860952325
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 34) (p3 := 42) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127292__k13

theorem PEqualNP.Outside.V_meta_127292__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360814635860952325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360814635860952325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127292__k13.upper, PEqualNP.Outside.V_meta_127292__k13.lower⟩
