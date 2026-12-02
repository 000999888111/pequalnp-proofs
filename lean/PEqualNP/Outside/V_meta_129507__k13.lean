import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129507__k13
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

def w0 : Nat := 0x5050505050505050
def w1 : Nat := 0xeeeeeeeeeeeeeeee
def w2 : Nat := 0x4444444444444444
def w3 : Nat := 0xfafafafafafafafa
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xf0f0f0f0f0f0f0f0
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xf8f8f8f8f8f8f8f8
def w8 : Nat := 0xecececececececec
def w9 : Nat := 0xeaeaeaeaeaeaeaea
def w10 : Nat := 0xfcfcfcfcfcfcfcfc
def w11 : Nat := 0x7070707070707070
def w12 : Nat := 0x8888888888888888
def w13 : Nat := 0x4c4c4c4c4c4c4c4c
def w14 : Nat := 0xa0a0a0a0a0a0a0a0
def w15 : Nat := 0x2a2a2a2a2a2a2a2a
def w16 : Nat := 0xc0c0c0c0c0c0c0c0
def w17 : Nat := 0x2222222222222222
def w18 : Nat := 0xa0a0a0a0a0a0a0a
def w19 : Nat := 0xc0c0c0c0c0c0c0c
def w20 : Nat := 0x3030303030303030
def w21 : Nat := 0xc4c4c4c4c4c4c4c4
def w22 : Nat := 0xa2a2a2a2a2a2a2a2
def w23 : Nat := 0x8c8c8c8c8c8c8c8c
def w24 : Nat := 0x54fc54fc54fc54fc
def w25 : Nat := 0xaa00aa00aa00aa00
def w26 : Nat := 0xa8a8a8a8a8a8a8a8
def w27 : Nat := 0xff00ff00ff00ff00
def w28 : Nat := 0x5454545454545454
def w29 : Nat := 0xfca8fca8fca8fca8
def w30 : Nat := 0xffaaffaaffaaffaa
def w31 : Nat := 0x3322332233223322
def w32 : Nat := 0xfefefefefefefefe
def w33 : Nat := 0xe0e0e0e0e0e0e0e
def w34 : Nat := 0xfe00fe00fe00fe
def w35 : Nat := 0x3232323232323232
def w36 : Nat := 0xf0a0f0a0f0a0f0a
def w37 : Nat := 0x54005400540054
def w38 : Nat := 0xaafeaafeaafeaafe
def w39 : Nat := 0xffeeffeeffeeffee
def w40 : Nat := 0xfffafffafffafffa
def w41 : Nat := 0xfc00fc00fc00fc
def w42 : Nat := 0xffccffccffccffcc
def w43 : Nat := 0xaa00aa00aa00aa
def w44 : Nat := 0xcc00cc00cc00cc
def w45 : Nat := 0x44cc44cc44cc44cc
def w46 : Nat := 0xee00ee00ee00ee00
def w47 : Nat := 0xfa00fa00fa00fa00
def w48 : Nat := 0xfc00fc00fc00fc00
def w49 : Nat := 0xfe00fe00fe00fe00
def w50 : Nat := 0xcccc8888cccc8888
def w51 : Nat := 0xffffaaaaffffaaaa
def w52 : Nat := 0xf0f0a0a0f0f0a0a0
def w53 : Nat := 0x505000005050
def w54 : Nat := 0xff00aa00ff00aa00
def w55 : Nat := 0x3333222233332222
def w56 : Nat := 0xff00aa00ff00aa
def w57 : Nat := 0xe0e0e0e0e0e0e0e0
def w58 : Nat := 0xffff0000ffff0000
def w59 : Nat := 0x3030707030307070
def w60 : Nat := 0xffffeeeeffffeeee
def w61 : Nat := 0x444400004444
def w62 : Nat := 0xbabababababababa
def w63 : Nat := 0x4f444f444f444f44
def w64 : Nat := 0xf000f000f000f00
def w65 : Nat := 0xcc88cc88cc88cc88
def w66 : Nat := 0xffaa0000ffaa0000
def w67 : Nat := 0xcc44cc44cc44cc44
def w68 : Nat := 0xaa22aa22aa22aa22
def w69 : Nat := 0xa0aaa0aaa0aaa0aa
def w70 : Nat := 0xfcfcfcfc00000000
def w71 : Nat := 0xfc10fc10fc10fc10
def w72 : Nat := 0xffffffff00000000
def w73 : Nat := 0xff11aa00ff11aa00
def w74 : Nat := 0x1010505010105050
def w75 : Nat := 0xee00ee44ee00ee44
def w76 : Nat := 0x3333777700000000
def w77 : Nat := 0xffffafaf00000000
def w78 : Nat := 0xff11ff5500000000
def w79 : Nat := 0xff55ff00000000
def w80 : Nat := 0x5050f0f0f0f0
def w81 : Nat := 0xcccccccc00000000
def w82 : Nat := 0xffffaaaa00000000
def w83 : Nat := 0xcccc0c0ccccc0c0c
def w84 : Nat := 0xee00ee00ee00ee
def w85 : Nat := 0xeeee0e0eeeee0e0e
def w86 : Nat := 0xfcfcb8b8fcfcb8b8
def w87 : Nat := 0xfc00fc54fc00fc54
def w88 : Nat := 0x1c1c1c1c1c1c1c1c
def w89 : Nat := 0xeeeeaaaaeeeeaaaa
def w90 : Nat := 0xeeeeaeaeeeeeaeae
def w91 : Nat := 0xeeeeeeee00000000
def w92 : Nat := 0x3232767632327676
def w93 : Nat := 0xfefefefe00000000
def w94 : Nat := 0xdcdc9898dcdc9898
def w95 : Nat := 0xf0f0a0a0f0f0f0f0
def w96 : Nat := 0xccccdddd00000000
def w97 : Nat := 0xf0f0f0f000000000
def w98 : Nat := 0xe0e0e0e000000000
def w99 : Nat := 0xfe00fe54fe00fe54
def w100 : Nat := 0xf010f010f010f010
def w101 : Nat := 0xee00aa00ee00aa
def w102 : Nat := 0xff10ba10ff10ba10
def w103 : Nat := 0x10ff10ba10ff10ba
def w104 : Nat := 0xcccc8c8ccccc8c8c
def w105 : Nat := 0xee00fe50ee00fe50
def w106 : Nat := 0xcccc8888cccccccc
def w107 : Nat := 0x555500000000
def w108 : Nat := 0xff11fa10ff11fa10
def w109 : Nat := 0xfffffafa00000000
def w110 : Nat := 0xee50fe00ee50fe
def w111 : Nat := 0xfcfcecec00000000
def w112 : Nat := 0x3333333300000000
def w113 : Nat := 0xf0f5f5f00000000
def w114 : Nat := 0xee44ee00ee44ee
def w115 : Nat := 0xee00ae00ee00ae00
def w116 : Nat := 0xff00aa00ffffaaaa
def w117 : Nat := 0xfeaafefefeaafefe
def w118 : Nat := 0xcfcfcfcf00000000
def w119 : Nat := 0xffffbbbb00000000
def w120 : Nat := 0xeeeeeeeeaaaaaaaa
def w121 : Nat := 0xf0f00000f0f0
def w122 : Nat := 0xf0f0e0e0f0f0e0e0
def w123 : Nat := 0xffffeeee00000000
def w124 : Nat := 0xeeeee0e0eeeee0e0
def w125 : Nat := 0xccccfcfcccccfcfc
def w126 : Nat := 0xeeeefefeeeeefefe
def w127 : Nat := 0xfcfca8a8fcfca8a8
def w128 : Nat := 0x545400005454
def w129 : Nat := 0xfcfcf8f8fcfcf8f8
def w130 : Nat := 0x1010101010101010
def w131 : Nat := 0x1111111100000000
def w132 : Nat := 0xf0f0f0f00000000
def w133 : Nat := 0xf0f0b0b0f0f0b0b0
def w134 : Nat := 0x1f1f1f1f00000000
def w135 : Nat := 0xff00ff0000000000
def w136 : Nat := 0xff00ff00000000
def w137 : Nat := 0x11ff11ff00000000
def w138 : Nat := 0xfffffafafffffafa
def w139 : Nat := 0xfcfcececfcfcecec
def w140 : Nat := 0xc0c4c4c0c0c4c4c
def w141 : Nat := 0xe0e4e4e0e0e4e4e
def w142 : Nat := 0xccccc8c8ccccc8c8
def w143 : Nat := 0x3333323233333232
def w144 : Nat := 0xeeeeeaeaeeeeeaea
def w145 : Nat := 0xccccdcdcccccdcdc
def w146 : Nat := 0xe0e0e4e4e0e0e4e4
def w147 : Nat := 0xf3f3e2e2f3f3e2e2
def w148 : Nat := 0xcccc0000cccc
def w149 : Nat := 0x5555555500000000
def w150 : Nat := 0xffffe0e0ffffe0e0
def w151 : Nat := 0xe0e00000e0e0
def w152 : Nat := 0x1e1e1e1e1e1e1e1e
def w153 : Nat := 0xffff000000000000
def w154 : Nat := 0xffff00000000
def w155 : Nat := 0xee00ee00eeeeeeee
def w156 : Nat := 0xffffaaaaaaaaaaaa
def w157 : Nat := 0xfe10fe10fe10fe10
def w158 : Nat := 0xfefe0000fefe
def w159 : Nat := 0xeeee0000eeee
def w160 : Nat := 0xe0e0e0e0f0f0f0f0
def w161 : Nat := 0xf0f0e0e00000000
def w162 : Nat := 0xff00ee0000000000
def w163 : Nat := 0xff00ee00000000
def w164 : Nat := 0xaaaafafaaaaafafa
def w165 : Nat := 0x2222323222223232
def w166 : Nat := 0xeaeaaaaaeaeaaaaa
def w167 : Nat := 0x3c3c3c3c3c3c3c3c
def w168 : Nat := 0x3f3f3f3f00000000
def w169 : Nat := 0xaeaeaeaeaeaeaeae
def w170 : Nat := 0x3333666633336666
def w171 : Nat := 0xffffeaea00000000
def w172 : Nat := 0x1414141414141414
def w173 : Nat := 0xaaaaeeeeaaaaeeee
def w174 : Nat := 0xffffccccffffcccc
def w175 : Nat := 0xfffff0f0fffff0f0
def w176 : Nat := 0xf0f0a0a0f0f0a0a
def w177 : Nat := 0xfcfc0000fcfc
def w178 : Nat := 0xffff0e0effff0e0e
def w179 : Nat := 0xf4f40000f4f4
def w180 : Nat := 0x4444f4f44444f4f4
def w181 : Nat := 0xcacacacacacacaca
def w182 : Nat := 0xfafa0000fafa
def w183 : Nat := 0xf0f03030f0f03030
def w184 : Nat := 0xfafa3232fafa3232
def w185 : Nat := 0xccccfefeccccfefe
def w186 : Nat := 0xdcdc0000dcdc
def w187 : Nat := 0x5555444455554444
def w188 : Nat := 0xf0f0c0c0f0f0c0c0
def w189 : Nat := 0x5555505055555050
def w190 : Nat := 0xccccc0c0ccccc0c0
def w191 : Nat := 0x3333303033333030
def w192 : Nat := 0xc0c0d0d0c0c0d0d0
def w193 : Nat := 0xcfcfcececfcfcece
def w194 : Nat := 0xc0c0c4c4c0c0c4c4
def w195 : Nat := 0xa8a8fcfca8a8fcfc
def w196 : Nat := 0x5555000055550000
def w197 : Nat := 0xffffeaeaffffeaea
def w198 : Nat := 0xeaea0000eaea
def w199 : Nat := 0xaaaaeaeaaaaaeaea
def w200 : Nat := 0xaaaafefeaaaafefe
def w201 : Nat := 0xaaaababaaaaababa
def w202 : Nat := 0xfafaeaeafafaeaea
def w203 : Nat := 0xfafababafafababa
def w204 : Nat := 0xbbbbbababbbbbaba
def w205 : Nat := 0x4444545444445454
def w206 : Nat := 0x4040404040404040
def w207 : Nat := 0xf4f4f4f4f4f4f4f4
def w208 : Nat := 0xb0b0b0b0b0b0b0b0
def w209 : Nat := 0xffff4444ffff4444
def w210 : Nat := 0xc8c8c8c8c8c8c8c8
def w211 : Nat := 0xdcdcdcdcdcdcdcdc
def w212 : Nat := 0xffff5050ffff5050
def w213 : Nat := 0xddccddccddccddcc
def w214 : Nat := 0x88cc88cc88cc88cc
def w215 : Nat := 0xa0f0a0f0a0f0a0f0
def w216 : Nat := 0x5500550055005500
def w217 : Nat := 0xffffc0c0ffffc0c0
def w218 : Nat := 0xc0c00000c0c0
def w219 : Nat := 0xffff0c0cffff0c0c
def w220 : Nat := 0xffff3030ffff3030
def w221 : Nat := 0x303000003030
def w222 : Nat := 0xcc00cc00cc00cc00
def w223 : Nat := 0x3300330033003300
def w224 : Nat := 0x30f030f030f030f0
def w225 : Nat := 0xc0f0c0f0c0f0c0f0
def w226 : Nat := 0xf0f0fcfcf0f0fcfc
def w227 : Nat := 0xfcccfcccfcccfccc
def w228 : Nat := 0xccc0ccc0ccc0ccc
def w229 : Nat := 0xcfcccfcccfcccfcc
def w230 : Nat := 0xc0ccc0ccc0ccc0cc
def w231 : Nat := 0xf000f000f000f000

def s0_T : Nat := 0xbebebebebebebebe
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x80]
def s0_QM : List Nat := [0x1,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w1,w5],[w2,w4,w5],[w4,w6,w3],[w0,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [0x110]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x1616161616161616
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x10]
def s1_QM : List Nat := [0x1,0x8,0x20,0x40,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[2,0,1,5,8,3,4,6,7,9,10,11]]
def s1_d_1 : List (List Nat) := [[w1,w7],[w8,w3],[w9,w10]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 3 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w6,w7],[w11,w4,w6],[w12,w1,w5],[w4,w8,w5],[w13,w4,w5],[w14,w6,w3],[w6,w9,w5],[w15,w6,w5],[w4,w16,w10]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 3) (nx := s1_x_1) (decHints s1_P 6 [0x2211]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 9 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w12,w4,w6,w5],[w4,w6,w1,w5],[w17,w4,w6,w5],[w2,w4,w6,w5],[w14,w4,w6,w5],[w4,w6,w5,w3],[w18,w4,w6,w5],[w0,w4,w6,w5],[w4,w16,w6,w5],[w4,w6,w5,w10],[w19,w4,w6,w5],[w20,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 9) (nx := s1_x_2) (decHints s1_P 12 [0x448733650021]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [0xba9487365021]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 0x6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s2_QM : List Nat := [0x1,0x10,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w21],[w22,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w14,w4,w6],[w18,w4,w6],[w4,w16,w6],[w19,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0xe4e4e4e4e4e4e4e4
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x4,0x20,0x40,0x80]
def s3_QM : List Nat := [0x1,0x2,0x8,0x10]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x8,0x20]
def s4_QM : List Nat := [0x1,0x10,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x1414141414141414
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x4,0x10]
def s5_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w1,w3],[w2,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w1,w5],[w2,w4,w5],[w4,w6,w3],[w0,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1010]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x3210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0xa6a6a6a6a6a6a6a6
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,5,7],[0,3,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x20,0x80]
def s6_QM : List Nat := [0x1,0x8,0x10,0x40]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w19,w4]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w16,w6],[w4,w5,w10],[w19,w4,w6],[w19,w4,w5],[w19,w4]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0x0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x43210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x2626262626262626
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x4,0x20]
def s7_QM : List Nat := [0x1,0x8,0x10,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w23,w4],[w6,w9]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w4,w6,w3],[w0,w4,w6],[w4,w16,w6],[w19,w4,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x606060606060606
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x4]
def s8_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w3,w10],[w18,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w6,w5,w3],[w18,w6,w5],[w4,w5,w10],[w19,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xd8d8d8d8d8d8d8d8
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x8,0x10,0x40,0x80]
def s9_QM : List Nat := [0x1,0x2,0x4,0x20]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0xdadadadadadadada
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x8,0x10,0x40,0x80]
def s10_QM : List Nat := [0x1,0x4,0x20]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w11,w4],[w15,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w12,w4,w5],[w17,w4,w5],[w4,w16,w5],[w20,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [0x10]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0xcacacacacacacaca
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x8,0x40,0x80]
def s11_QM : List Nat := [0x1,0x4,0x10,0x20]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 0x6060606060606060
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x20,0x40]
def s12_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w14,w16],[w20,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w14,w6,w5],[w0,w6,w5],[w4,w16,w5],[w20,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 4 [0x1010]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x16be16be16be16be
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true),(0xcccccccccccccccc,3,[0,2,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(3,[(0,0,2)]),(2,[(0,0,2)]),(0,[(1,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,7,9,10,12],[0,6,8,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x80,0x200,0x400,0x1000]
def s13_QM : List Nat := [0x1,0x40,0x100,0x800,0x2000,0x4000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 15 15 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,0,3,1,4,5,12,15,16,17,18,13,19,20,6,9],[7,8,10,11,21,14]]
def s13_d_3 : List (List Nat) := [[w24,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w25,w4,w6,w1,w5],[w17,w25,w4,w6,w5],[w25,w4,w6,w5,w3],[w18,w25,w4,w6,w5],[w25,w4,w6,w5,w10],[w26,w4,w6,w5,w27],[w28,w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 13 [0x314513206734b3b]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 7 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w6,w1,w5,w27],[w17,w4,w6,w5,w27],[w4,w6,w5,w3,w27],[w18,w4,w6,w5,w27],[w25,w4,w6,w5],[w4,w6,w5,w10,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 126 [0x5225525b70e2522,0x252231151335044,0x6b822523113044,0x405242047b90e04,0x4245200311413344,0x30e18ba004031130,0x61b60ba90b68765e,0xab1b9b442b04250b,0x3114133421e020e0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 6 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 6) (nx := s13_x_5) (decHints s13_P 18 [0xb01e11b10a902872,0x5e1022]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 0x2ee02ee02ee02ee
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200]
def s14_QM : List Nat := [0x1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0xeebeeebeeebeeebe
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,7,9,10,11,13,14,15],[0,6,8,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x40,0x100,0x1000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x8e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x216021602160216
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,5,[0,1,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(2,[(1,0,2)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(3,[(1,0,2)]),(0,[(3,0,1)]),(3,[(1,1,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(1,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,4,9],[0,3,5,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x10,0x200]
def s16_QM : List Nat := [0x1,0x8,0x20,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 14 14 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,3,1,2,14,15,17,5,12,16,20,7,22,24,18,19],[21,4,6,23,25,8,9,10,11,13,26,27,28,29]]
def s16_d_2 : List (List Nat) := [[w1,w5,w29],[w6,w3,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w1,w3,w10,w27],[w1,w5,w10,w30],[w31,w1,w5,w30],[w6,w5,w32,w30],[w33,w6,w5,w30],[w34,w4,w6,w5],[w6,w3,w10,w30],[w35,w6,w5,w30],[w36,w6,w3,w30],[w4,w6,w5,w29],[w37,w4,w6,w5],[w4,w38,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 7 [0x545042]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 12 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w6,w1,w5,w3,w27],[w6,w1,w5,w30],[w4,w1,w5,w10,w27],[w4,w6,w5,w32,w27],[w33,w4,w6,w5,w27],[w6,w5,w3,w30],[w4,w6,w3,w10,w27],[w35,w4,w6,w5,w27],[w4,w6,w5,w10,w30],[w4,w6,w5,w30,w39],[w31,w4,w6,w5,w30],[w4,w6,w5,w30,w40],[w36,w4,w6,w5,w30],[w28,w4,w6,w5,w27],[w41,w4,w6,w5,w10],[w41,w4,w6,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 12) (nx := s16_x_3) (decHints s16_P 58 [0x254003b697751124,0xb115b60ba3b4b062,0x716a55b33a4001b0,0x1dbcb901bbab2b8b,0x2b9beb02b01b0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 16 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w4,w6,w1,w5,w27],[w4,w6,w5,w3,w27],[w4,w6,w5,w30],[w4,w6,w5,w10,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 16) (nx := s16_x_4) (decHints s16_P 99 [0x131156b1140e3133,0x21406b6b023b6239,0x632a114b7b10e212,0xe151107b7b0125b3,0x70b71b70e00e14b2,0xa39fb0b9b0b2b78b,0xe230e281b0c1612,0x2c81c8008283238]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 4 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 4) (nx := s16_x_5) (decHints s16_P 19 [0x620e090021523143,0x5e023]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 0x2e6e2e6e2e6e2e6e
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,9,10,11,13],[0,4,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x200,0x400,0x800,0x2000]
def s17_QM : List Nat := [0x1,0x10,0x80,0x100,0x1000,0x4000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0xf1e4f1e4f1e4f1e4
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,5,6,7,8,12,13,14,15],[0,1,3,4,9,10,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x20,0x40,0x80,0x100,0x1000,0x2000,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x2,0x8,0x10,0x200,0x400,0x800]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2,4,3]]
def s18_d_4 : List (List Nat) := [[w4,w6,w5,w27,w42]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x2]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (decHints s18_P 14 [0x42321e13e01e13e0,0x1e1]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0x2a6e2a6e2a6e2a6e
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,9,11,13],[0,4,7,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x200,0x800,0x2000]
def s19_QM : List Nat := [0x1,0x10,0x80,0x100,0x400,0x1000,0x4000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0xf0e4f0e4f0e4f0e4
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,5,6,7,12,13,14,15],[0,1,3,4,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x8,0x10,0x100,0x200,0x400,0x800]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0xa660a660a660a66
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (0xcccccccccccccccc,4,[0,2,3],true) := mkSlice (w := 2) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,5,6,9,11],[0,3,4,7,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x4,0x20,0x40,0x200,0x800]
def s21_QM : List Nat := [0x1,0x8,0x10,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,4,1,7,8,9,6,3,5]]
def s21_d_2 : List (List Nat) := [[w43,w44,w18]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x2]) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w45,w4,w5,w27],[w44,w25,w4,w5],[w43,w44,w4,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 3 [0x422]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 3 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w25,w4,w6,w5,w27],[w43,w4,w6,w5,w27],[w44,w4,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (decHints s21_P 20 [0x5721127690353041,0x71e26]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 19 [0x11e08584031e01e1,0x32e0161e]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 0xbefebefebefebefe
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def s22_QM : List Nat := [0x1,0x100,0x4000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 7 13 3 8 78536544841 549755813887 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x7e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x16fe16fe16fe16fe
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(2,[(0,0,2)]),(3,[(0,0,2)]),(0,[(1,0,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(0,[(1,1,2)]),(1,[(0,1,2)]),(2,[(0,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,9,10,12],[0,8,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x1000]
def s23_QM : List Nat := [0x1,0x100,0x800,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,0,2,3,13,15,14,4,7,10,19,16,17,20,18,5],[8,11,6,9,12,21,22,23,24,25]]
def s23_d_2 : List (List Nat) := [[w46,w3,w10],[w1,w47,w10],[w1,w3,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 3 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w1,w3,w10,w27],[w6,w46,w5,w3],[w6,w1,w5,w47],[w4,w46,w5,w10],[w4,w1,w5,w48],[w4,w6,w5,w49],[w4,w6,w47,w10],[w4,w6,w3,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 3) (nx := s23_x_2) (decHints s23_P 12 [0x565464562400]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 8 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w6,w1,w5,w3,w27],[w4,w1,w5,w10,w27],[w4,w6,w5,w32,w27],[w33,w4,w6,w5,w27],[w4,w6,w46,w1,w5],[w4,w6,w46,w5],[w4,w6,w3,w10,w27],[w35,w4,w6,w5,w27],[w4,w6,w5,w47,w3],[w4,w6,w5,w47],[w28,w4,w6,w5,w27],[w4,w6,w5,w48,w10],[w4,w6,w5,w48]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 38 [0x3b1b0b0034560024,0xa22344b0b7b614b1,0x1b16b5ba8b515b2b,0x6b2b9b]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w4,w6,w1,w5,w27],[w4,w6,w5,w3,w27],[w4,w6,w5,w10,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (decHints s23_P 81 [0x2263273340e230e2,0x711713b71b00b507,0x2520a830e030e034,0x81181bb8ab80302b,0xe020e0cb3530a26,0x91191eb9db902092]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 3 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 3) (nx := s23_x_5) (decHints s23_P 16 [0x102501e103602342,0x5e]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 0x6eee6eee6eee6eee
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s24_QM : List Nat := [0x1,0x10,0x100,0x1000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xae0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0xe400e400e400e400
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[10,13,14,15],[0,1,2,3,4,5,6,7,8,9,11,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x400,0x2000,0x4000,0x8000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 4095 4 12 4096 68736258049 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 0x2fe02fe02fe02fe
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200]
def s26_QM : List Nat := [0x1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0x2eee2eee2eee2eee
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def s27_QM : List Nat := [0x1,0x10,0x100,0x1000,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0x0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0x2aee2aee2aee2aee
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x800,0x2000]
def s28_QM : List Nat := [0x1,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 0xaee0aee0aee0aee
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x800]
def s29_QM : List Nat := [0x1,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x1400140014001400
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[10,12],[0,1,2,3,4,5,6,7,8,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x400,0x1000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16383 2 14 16384 16385 268435455 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0xae0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 0xa6eea6eea6eea6ee
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],true) := mkSlice (w := 2) s31_B s12_B s12_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,13,15],[0,4,8,11,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x2000,0x8000]
def s31_QM : List Nat := [0x1,0x10,0x100,0x800,0x1000,0x4000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,2]]
def s31_d_5 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 14 [0x20121e11e01e11e2,0x7e0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 0x26ee26ee26ee26ee
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s32_B s7_B s7_L (by decide +kernel)
def s32_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,5,6,7,9,10,13],[0,4,8,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x2000]
def s32_QM : List Nat := [0x1,0x10,0x100,0x800,0x1000,0x4000,0x8000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x5e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x6ee06ee06ee06ee
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s33_B s8_B s8_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400]
def s33_QM : List Nat := [0x1,0x10,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0xd800d800d800d800
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[11,12,14,15],[0,1,2,3,4,5,6,7,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x800,0x1000,0x4000,0x8000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x2000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 0xda00da00da00da00
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s35_B s10_B s10_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[9,11,12,14,15],[0,1,2,3,4,5,6,7,8,10,13])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x200,0x800,0x1000,0x4000,0x8000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x2000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x7e0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0xca00ca00ca00ca00
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[9,11,14,15],[0,1,2,3,4,5,6,7,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x200,0x800,0x4000,0x8000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x2000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 4095 4 12 4096 68736258049 281474976710655 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w4,w6,w5,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 0x2ee16be02ee16be
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xffff0000ffff,7,[0,1,2,3],false) := mkSlice (w := 0) s37_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,7,[0,1,2,4],false) := mkSlice (w := 8) s37_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true) := mkSlice (w := 4) s37_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s37_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s37_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s37_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (0xff000000ff00,5,[0,1,2],false) := mkSlice (w := 8) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s37_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s37_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SliceProp true s37_R s37_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s37_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SliceProp true s37_R s37_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SliceProp true s37_R s37_T (0x5050505050505050,4,[1,3,4],true) := mkSlice (w := 4) s37_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_15 : SliceProp true s37_R s37_T (0xf000f000f000f0,4,[0,1,4],true) := mkSlice (w := 4) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_16 : SliceProp true s37_R s37_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_17 : SliceProp true s37_R s37_T (0x333300003333,4,[0,2,3],false) := mkSlice (w := 0) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_18 : SliceProp true s37_R s37_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_19 : SliceProp true s37_R s37_T (0xf0f00000f0f0,3,[0,1,3],true) := mkSlice (w := 4) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_20 : SliceProp true s37_R s37_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_21 : SliceProp true s37_R s37_T (0x4444444444444444,3,[2,3,4],true) := mkSlice (w := 2) s37_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_22 : SliceProp true s37_R s37_T (0xcccc0000cccc,3,[0,2,3],true) := mkSlice (w := 2) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(0xffff0000ffff,7,[0,1,2,3],false),(0xff00ff00ff00ff00,7,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],true),(0x5555555555555555,6,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff000000ff00,5,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x3300330033003300,4,[0,2,4],false),(0x5500550055005500,4,[1,2,4],false),(0xff000000ff,4,[0,1,2],false),(0xf0f00000f0f,4,[0,1,3],false),(0x5050505050505050,4,[1,3,4],true),(0xf000f000f000f0,4,[0,1,4],true),(0x55005500550055,4,[1,2,4],false),(0x333300003333,4,[0,2,3],false),(0xf000f000f000f00,4,[0,1,4],false),(0xf0f00000f0f0,3,[0,1,3],true),(0xf0f00000f0f0000,3,[0,1,3],false),(0x4444444444444444,3,[2,3,4],true),(0xcccc0000cccc,3,[0,2,3],true)]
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(0,[(1,0,1)]),(3,[(2,0,3)]),(14,[(0,0,1)]),(7,[(0,0,1),(1,0,1)]),(10,[(1,0,2)]),(14,[(0,1,2)]),(0,[(1,0,1),(2,0,3)]),(1,[(1,0,3),(1,0,1)]),(1,[(1,0,1)]),(3,[(0,0,3)]),(15,[(1,0,2)]),(0,[(1,0,2)]),(1,[(1,0,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,4,5,7,9,10,12,17,18,19,21,22,23,25],[0,6,8,11,13,14,15,16,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x80,0x200,0x400,0x1000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def s37_QM : List Nat := [0x1,0x40,0x100,0x800,0x2000,0x4000,0x8000,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 36 36 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[3,2,5,13,9,14,17,16,6,0,7,8,10,11,4,1],[12,21,20,28,40,36,37,38,39,41,23,42,43,15,27,25],[33,22,44,46,47,48,49,30,45,50,51,52,26,24,29,19],[18,32,34,31,35]]
def s37_d_4 : List (List Nat) := [[w50,w46,w1,w5,w51],[w50,w1,w52,w5,w27],[w53,w50,w1,w5,w27],[w50,w1,w5,w54,w51],[w55,w1,w5,w54,w51],[w56,w55,w1,w5,w51],[w6,w1,w52,w5,w54],[w53,w6,w1,w5,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 6 [0x8b8b551d4c]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 8 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w50,w1,w5,w27,w51],[w55,w1,w5,w27,w51],[w6,w57,w1,w5,w27,w51],[w6,w46,w1,w5,w51],[w6,w1,w52,w5,w27,w51],[w53,w6,w1,w5,w27,w51],[w6,w1,w5,w54,w51],[w4,w6,w57,w46,w5,w58],[w6,w9,w5,w27,w51],[w59,w4,w6,w27,w51],[w4,w50,w6,w52,w5,w27],[w53,w4,w50,w6,w5,w27],[w4,w50,w6,w5,w54,w51],[w55,w4,w6,w5,w54,w51],[w56,w55,w4,w6,w5,w51],[w4,w6,w52,w5,w54],[w53,w4,w6,w5,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 8) (nx := s37_x_4) (decHints s37_P 136 [0xcab6b67760e562d6,0x67755003cdbcbbb3,0x2b7550eb9b60e6b6,0xd72b2b6bab4c6b0e,0x66b0c3bb66b5b5b3,0x2b2b1c3cb572b64d,0xcaa3c79bdb778b8b,0x90e35000b2b2b1c0,0xbb37b7b33667b7b9,0x7b8bdb2ba5cb36b5,0xaa8b0ceba2b9ba2b,0x48b47b8baa447b8b,0xb8b8b7b8b1c5c47b,0x8b7b7]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 17 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w6,w1,w5,w27,w51],[w4,w6,w57,w1,w5,w27,w58],[w4,w6,w46,w1,w5,w58],[w4,w6,w46,w5,w58],[w4,w16,w6,w5,w27,w51],[w20,w4,w6,w5,w27,w51],[w4,w50,w6,w5,w27,w51],[w4,w6,w5,w27,w51,w60],[w61,w4,w6,w5,w27,w51],[w55,w4,w6,w5,w27,w51],[w4,w6,w52,w5,w27,w51],[w53,w4,w6,w5,w27,w51],[w4,w6,w5,w54,w51],[w4,w6,w9,w5,w27,w58],[w4,w62,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 17) (nx := s37_x_5) (decHints s37_P 453 [0x72b2b776b1e560e0,0xb55cbbb6b66bab67,0x6b9fb7cc2b2bdb76,0x75eb59b52b2b7966,0x10b20cbcc2b72b0c,0xb1b0e0b2b5d1c80b,0xb4c1e0b0e7db6c70,0xb5b0b2c0b1c4b0b1,0xe3b1b0b0b1b0b6c0,0x2b75b2b2c2b2c2b1,0xb1b0b1b1e3b5b5b,0x1e5b5e3b0b1b0b1b,0x350e35630307c350,0xe357b4435baa5b3,0xaa5b335303507b7b,0x352e3556b7b4435b,0x6d906096907b7b35,0xc360e563441e6ab6,0x8c64466b65baa5bd,0x6646466b6b3cac9c,0x745b44544346b0e4,0x5464fbfb0e4a4a4a,0xe64475b40ea4434,0x69006b0e47b460e4,0x65baa5b355344099,0x640e66b6bbb6b6b6,0x1e35909059becbc4,0x5baa5b447b8c366b,0x7b7bfc7b5c344353,0xea4434646b47d54,0xc3543535eb4475b4,0xb440d45c43445349,0x2b72b72b772b0c72,0x775b7b8b8b7b2ea7,0x7b5b775bbc44ac5b,0x881e20ea7b0d44fc,0x820101337c351b1b,0x493b4b4b3b811822,0x11035880b0b8894,0x94493b4b4b3b2112,0x88]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 15 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w4,w6,w1,w5,w27,w58],[w2,w4,w6,w5,w27,w58],[w0,w4,w6,w5,w27,w58],[w4,w6,w5,w27,w51],[w4,w16,w6,w5,w27,w58],[w20,w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 15) (nx := s37_x_6) (decHints s37_P 306 [0xe0abfb8e020023e0,0xb20b720b5250b24,0xb1510b8bb0b20b27,0xd1b4b0bdb3bcb780,0xcfb0b963b0b4b4b8,0xfb5651b1b790bfb6,0x10e21e0201b71b75,0x3b24b24b23b28212,0x2ee020e090e26292,0x561e1b1e21b5e252,0xe858280e11e1b56,0x3b84b84b83b81012,0x2e1011e090e83898,0x32c2b2b2c82e17e0,0xb002b32b35e1811e,0xaa7eb559b0e98e0a,0x58c5aa7dc7c1c0c7,0xbc2029da7aac759c,0x9b331e1b1e13e202,0xb24b23b2121e10e3,0x23e190e232923b24,0xe8ec8081e1b5e16e,0x4b84b83b8121e100,0xb0b290e838983b8,0xeb332c1b1b582e12,0xb20b20b22e1210e3,0x1b31b3185e10b20]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7 := toC16 s37_d_7
theorem s37_n_7 : 6 = s37_d_7.length := rfl
def s37_d_8 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := levelStep_fast (nl := 6) (nx := s37_x_7) (decHints s37_P 27 [0x91e4bcb110bb0ab0,0x1e4beb119b0e9db9,0x5e91e4b1e9]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 9 := lowSearch s37_B s37_l_8 (by decide +kernel)

def s38_T : Nat := 0x16befefe16befefe
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,19,27),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s38_B s13_B s13_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,23,25,26,28],[0,8,16,22,24,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x4000000,0x10000000]
def s38_QM : List Nat := [0x1,0x100,0x10000,0x400000,0x1000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1afe0]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 0x2eefefe02eefefe
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s39_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s39_B s28_B s28_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,8,16,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def s39_QM : List Nat := [0x1,0x100,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 3 3 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[2,0,1]]
def s39_d_5 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 5 [0x1120e0]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T : Nat := 0xeebefefeeebefefe
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s40_B s31_B s31_L (by decide +kernel)
def s40_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,23,25,26,27,29,30,31],[0,8,16,22,24,28])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s40_QM : List Nat := [0x1,0x100,0x10000,0x400000,0x1000000,0x10000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 26 6 64 (ofL [18300341342965825,18300341342965825,1090785345]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_6 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x24fe0]) s40_cfg (LevelN_nil true s40_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 7 := lowSearch s40_B s40_l_6 (by decide +kernel)

def s41_T : Nat := 0x216fefe0216fefe
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s41_B s16_B s16_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,20,25],[0,8,16,19,21,22,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x2000000]
def s41_QM : List Nat := [0x1,0x100,0x10000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_7 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x1afe0]) s41_cfg (LevelN_nil true s41_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 8 := lowSearch s41_B s41_l_7 (by decide +kernel)

def s42_T : Nat := 0x2e6eeeee2e6eeeee
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,22,30),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s42_B s17_B s17_L (by decide +kernel)
def s42_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,25,26,27,29],[0,4,8,12,16,20,23,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x20000000]
def s42_QM : List Nat := [0x1,0x10,0x100,0x1000,0x10000,0x100000,0x800000,0x1000000,0x10000000,0x40000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_5 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0xee0]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T : Nat := 0xf1e40000f1e40000
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,17,21),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s43_B s18_B s18_L (by decide +kernel)
def s43_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[18,21,22,23,24,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,25,26,27])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x40000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s43_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x2000000,0x4000000,0x8000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_6 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [0x22fe0]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 7 := lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T : Nat := 0x2a6eeeee2a6eeeee
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,18,26),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s44_B s19_B s19_L (by decide +kernel)
def s44_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,25,27,29],[0,4,8,12,16,20,23,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x2000000,0x8000000,0x20000000]
def s44_QM : List Nat := [0x1,0x10,0x100,0x1000,0x10000,0x100000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_5 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0xbe0]) s44_cfg (LevelN_nil true s44_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 6 := lowSearch s44_B s44_l_5 (by decide +kernel)

def s45_T : Nat := 0xf0e40000f0e40000
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,17,21),(3,18,26),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s45_B s20_B s20_L (by decide +kernel)
def s45_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[18,21,22,23,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,24,25,26,27])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x40000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x40000000,0x80000000]
def s45_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_4 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 1 [0x0]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 5 := lowSearch s45_B s45_l_4 (by decide +kernel)

def s46_T : Nat := 0xa66eeee0a66eeee
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,25,29),(3,18,26),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s46_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s46_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s46_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (0xcccccccccccccccc,5,[0,2,3,4],true) := mkSlice (w := 2) s46_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s46_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s46_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (0xf0f00000f0f00000,4,[0,1,3],false) := mkSlice (w := 20) s46_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_7 : SliceProp true s46_R s46_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],true) := mkSlice (w := 2) s46_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_8 : SliceProp true s46_R s46_T (0xcccc0000cccc0000,4,[0,2,3],true) := mkSlice (w := 18) s46_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_9 : SliceProp true s46_R s46_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s46_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_10 : SliceProp true s46_R s46_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s46_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_11 : SliceProp true s46_R s46_T (0xaaaa0000aaaa0000,3,[1,2,3],true) := mkSlice (w := 17) s46_B s11_B s11_L (by decide +kernel)
def s46_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],true),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xf0f00000f0f00000,4,[0,1,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],true),(0xcccc0000cccc0000,4,[0,2,3],true),(0xf000f000f000f,4,[0,1,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],true)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_11
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(2,0,3)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,21,22,25,27],[0,4,8,12,16,19,20,23,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x200000,0x400000,0x2000000,0x8000000]
def s46_QM : List Nat := [0x1,0x10,0x100,0x1000,0x10000,0x80000,0x100000,0x800000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 13 13 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[4,2,1,0,6,3,5,9,7,8,10,13,11,14,15,16],[17,18,19,12,20,21]]
def s46_d_4 : List (List Nat) := [[w63,w4,w6,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 0 []) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 1 = s46_d_4.length := rfl
def s46_d_5 : List (List Nat) := [[w18,w12,w4,w6,w27,w58],[w64,w12,w4,w6,w27,w58],[w44,w2,w4,w5,w27,w58],[w64,w2,w4,w6,w27,w58],[w4,w65,w6,w5,w27,w58],[w4,w6,w5,w27,w66],[w4,w67,w6,w5,w27,w58],[w68,w4,w6,w5,w27,w58],[w69,w4,w6,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 1) (nx := s46_x_4) (decHints s46_P 26 [0x1b0e00e610b87706,0x447744220e12700e]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_x_5 := toC16 s46_d_5
theorem s46_n_5 : 9 = s46_d_5.length := rfl
def s46_d_6 : List (List Nat) := [[w12,w4,w6,w5,w27,w58],[w2,w4,w6,w5,w27,w58],[w18,w4,w6,w27,w58],[w4,w6,w5,w27,w30,w58],[w43,w4,w6,w5,w27,w58],[w44,w4,w6,w5,w27,w58],[w64,w4,w6,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 9) (nx := s46_x_5) (decHints s46_P 218 [0x9339700721125655,0x550e982b80b860e5,0x3670062260e16256,0x4b8593b5660e5693,0xb42e176e10e20e98,0x8a8764646a676860,0x5055b060e00e67e4,0x700a71012120200,0xb55070033036b1b0,0x8b330e02200e1027,0x6007a70e070600a7,0x552200e102509b0,0x891e5007a83b5933,0x1e1ab2e109980080,0x74b882b42e10e2,0x40403e480071e47]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_x_6 := toC16 s46_d_6
theorem s46_n_6 : 7 = s46_d_6.length := rfl
def s46_d_7 : List (List Nat) := [[w4,w6,w5,w27,w58]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 7) (nx := s46_x_6) (decHints s46_P 27 [0xb4b723b1e22b550b,0x1e356b571e21e375,0x9e37b2e2]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 8 := lowSearch s46_B s46_l_7 (by decide +kernel)

def stop_T : Nat := 0x2ee16befefefefe
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,35,43),(4,36,52),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffff0000ffff,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x5555555555555555,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],true) := mkSlice (w := 4) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xff000000ff00,7,[0,1,2,5],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xff00ff0000000000,7,[0,1,2,4],false) := mkSlice (w := 40) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xffff00000000,7,[0,1,2,3],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,6,[0,1,3,4],true) := mkSlice (w := 36) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x5555555500000000,6,[1,2,3,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x55005500550055,6,[1,2,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xcccccccccccccccc,5,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x3333333300000000,5,[0,2,3,4],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf000f000f000f00,5,[0,1,4,5],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0x3300330033003300,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,4,5],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xf0f00000f0f,5,[0,1,3,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x333300003333,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x5050505050505050,5,[1,3,4,5],true) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xff00ff00000000,5,[0,1,2,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf000f000f000f0,5,[0,1,4,5],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xff000000ff,5,[0,1,2,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xff0000000000,5,[0,1,2],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x3333000033330000,4,[0,2,3,5],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x5555000055550000,4,[1,2,3,5],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xf0f00000f0f0,4,[0,1,3,5],true) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],true) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xcccc0000cccc,4,[0,2,3,5],true) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,2,3],false) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],true) := mkSlice (w := 2) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xff000000ff000000,4,[0,1,2,5],false) := mkSlice (w := 24) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x550000005500,4,[1,2,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xff00000000,4,[0,1,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xf0f00000000,4,[0,1,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x5050505000000000,4,[1,3,4],true) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xf000f000000000,4,[0,1,4],true) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x55005500000000,4,[1,2,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x333300000000,4,[0,2,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xf000f0000000000,4,[0,1,4],false) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x3300330000000000,4,[0,2,4],false) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x5500000055,4,[1,2,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x5500550000000000,4,[1,2,4],false) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xf0000000f00,4,[0,1,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0x50005000500050,4,[1,4,5],true) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0x330000003300,4,[0,2,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3,4],true) := mkSlice (w := 34) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0x3030303000000000,3,[0,3,4],true) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (0xcccc00000000,3,[0,2,3],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (0xf0f000000000,3,[0,1,3],true) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff00000000,9,[0,1,2,3,4],false),(0xffff0000ffff,8,[0,1,2,3,5],false),(0xff00ff00ff00ff00,8,[0,1,2,4,5],false),(0x5555555555555555,8,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],true),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xff000000ff00,7,[0,1,2,5],false),(0xff00ff0000000000,7,[0,1,2,4],false),(0xffff00000000,7,[0,1,2,3],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xf0f0f0f000000000,6,[0,1,3,4],true),(0x5555555500000000,6,[1,2,3,4],false),(0x55005500550055,6,[1,2,4,5],false),(0xcccccccccccccccc,5,[0,2,3,4,5],true),(0x3333333300000000,5,[0,2,3,4],false),(0xf000f000f000f00,5,[0,1,4,5],false),(0x3300330033003300,5,[0,2,4,5],false),(0x5500550055005500,5,[1,2,4,5],false),(0xf0f00000f0f,5,[0,1,3,5],false),(0x333300003333,5,[0,2,3,5],false),(0x5050505050505050,5,[1,3,4,5],true),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xff00ff00000000,5,[0,1,2,4],false),(0xf000f000f000f0,5,[0,1,4,5],true),(0xff000000ff,5,[0,1,2,5],false),(0xff0000000000,5,[0,1,2],false),(0x3333000033330000,4,[0,2,3,5],false),(0x5555000055550000,4,[1,2,3,5],false),(0xf0f00000f0f0,4,[0,1,3,5],true),(0x3030303030303030,4,[0,3,4,5],true),(0xcccccccc00000000,4,[0,2,3,4],true),(0xcccc0000cccc,4,[0,2,3,5],true),(0xffff000000000000,4,[0,1,2,3],false),(0x4444444444444444,4,[2,3,4,5],true),(0xff000000ff000000,4,[0,1,2,5],false),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0x550000005500,4,[1,2,5],false),(0xff00000000,4,[0,1,2],false),(0xf0f00000000,4,[0,1,3],false),(0x5050505000000000,4,[1,3,4],true),(0xf000f000000000,4,[0,1,4],true),(0x55005500000000,4,[1,2,4],false),(0x333300000000,4,[0,2,3],false),(0xf000f0000000000,4,[0,1,4],false),(0x3300330000000000,4,[0,2,4],false),(0x5500000055,4,[1,2,5],false),(0x5500550000000000,4,[1,2,4],false),(0xf0000000f00,4,[0,1,5],false),(0x50005000500050,4,[1,4,5],true),(0x330000003300,4,[0,2,5],false),(0x4444444400000000,3,[2,3,4],true),(0x3030303000000000,3,[0,3,4],true),(0xcccc00000000,3,[0,2,3],true),(0xf0f000000000,3,[0,1,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(6,[(1,0,1),(1,1,2)]),(3,[(0,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1),(1,0,4)]),(6,[(1,0,1)]),(1,[(1,0,1),(0,5,4)]),(0,[(1,0,1),(1,0,4),(2,2,4)]),(8,[(1,0,1),(0,0,3)]),(7,[(1,0,1),(1,1,2),(1,0,3)]),(1,[(1,1,2)]),(1,[(1,1,2),(0,5,4)]),(41,[(3,1,2)]),(7,[(2,1,2),(1,0,1),(1,0,3)]),(3,[(2,0,2),(0,0,1)]),(3,[(3,2,3),(0,0,1)]),(3,[(2,0,3)]),(38,[(0,0,2)]),(13,[(2,0,3)]),(38,[(0,1,2)]),(47,[(0,1,2)]),(3,[(3,0,1)]),(2,[(1,0,1),(1,5,2),(1,0,3)]),(3,[(3,2,3),(3,0,1)]),(41,[(2,0,1)]),(47,[(0,0,2)]),(6,[(3,1,3),(1,0,1)]),(41,[(0,0,1)]),(8,[(1,0,1),(2,0,3)]),(8,[(0,0,1),(1,0,1),(2,0,3)]),(7,[(1,0,1),(1,0,3)]),(8,[(1,0,1)]),(41,[(0,1,2)]),(46,[(1,0,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,1,2),(2,5,3)]),(2,[(1,1,2),(0,5,4)]),(51,[(0,0,2)]),(4,[(1,1,3)]),(2,[(1,0,1),(1,5,2)]),(2,[(1,0,1),(2,5,2)]),(0,[(1,0,1),(0,5,3)]),(7,[(1,0,1)]),(3,[(2,0,2)]),(3,[(1,0,3)]),(3,[(1,0,3),(0,5,4)]),(37,[(0,2,3)]),(3,[(2,1,3)]),(3,[(2,1,3),(3,5,0)]),(0,[(3,0,1)]),(2,[(1,0,2),(2,5,1)]),(2,[(1,0,2)]),(1,[(1,0,2)]),(0,[(1,0,2),(1,1,4)]),(3,[(2,0,3),(3,5,1)]),(0,[(3,0,2)]),(1,[(1,1,2),(0,5,4),(2,0,3)]),(6,[(1,1,2)]),(3,[(3,0,1),(2,1,3)]),(3,[(1,0,3),(0,5,1)]),(0,[(1,0,4),(2,5,1)]),(8,[(1,0,2)]),(8,[(0,0,3)]),(0,[(0,1,2),(1,5,0),(1,0,4)]),(0,[(1,0,4),(0,1,2)]),(7,[(1,1,2),(1,0,3)]),(0,[(1,0,4),(3,1,2)]),(40,[(0,0,2)]),(7,[(3,1,2),(1,0,3)]),(0,[(1,0,4)]),(42,[(1,0,2)]),(7,[(1,0,3)]),(3,[(3,2,3)]),(0,[(0,1,2),(1,5,0)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(1,1,2),(2,5,0)]),(0,[(3,1,2),(1,5,0)]),(0,[(0,2,3),(1,5,1)]),(0,[(2,2,4),(1,5,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,39,41,42,44,49,50,51,53,54,55,57],[0,8,16,24,32,38,40,43,45,46,47,48,52,56,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000]
def stop_QM : List Nat := [0x1,0x100,0x10000,0x1000000,0x100000000,0x4000000000,0x10000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 136 136 1048575 44 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[9,22,21,20,10,4,28,11,15,14,38,3,6,12,1,33],[5,41,16,17,32,8,50,34,18,2,35,25,43,37,40,0],[23,29,13,44,52,47,27,36,30,31,19,26,7,60,49,57],[24,58,51,87,76,86,97,42,67,65,71,48,54,39,85,59],[103,117,136,146,100,72,53,142,88,137,89,64,138,139,140,141],[79,45,144,145,153,131,82,152,46,143,148,149,151,155,56,66],[150,154,157,161,167,187,193,198,98,105,111,125,156,159,162,165],[175,183,184,185,192,202,113,90,122,129,133,130,147,160,163,166],[168,169,170,171,172,80,180,186,189,194,196,199,200,201,205,206],[208,209,211,226,240,254,272,55,110,109,116,61,158,173,174,176],[177,178,181,191,195,197,203,204,207,210,214,215,218,219,220,245],[248,249,260,261,269,290,104,119,108,94,120,127,123,164,179,182],[63,190,212,213,217,221,229,243,247,250,266,270,274,306,308,371],[118,135,74,188,216,222,223,225,228,233,235,237,241,242,244,246],[255,262,92,265,268,271,273,280,291,292,304,305,115,312,313,327],[362,370,128,134,68,77,78,102,62,231,232,234,236,238,239,251],[252,253,259,263,91,264,267,275,277,279,281]]
def stop_d_4 : List (List Nat) := [[w59,w1,w70,w27,w51],[w53,w1,w71,w51,w72],[w53,w1,w10,w73,w72],[w1,w5,w70,w73,w51],[w74,w1,w70,w27,w51],[w75,w1,w5,w70,w51],[w76,w1,w5,w27,w77],[w33,w6,w5,w78,w51],[w79,w6,w1,w5,w77],[w80,w81,w1,w5,w54],[w79,w6,w9,w5,w82]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0x8daa]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 11 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w56,w1,w5,w70,w58,w51],[w83,w46,w1,w5,w51,w72],[w84,w6,w85,w5,w51,w72],[w59,w1,w10,w27,w51,w72],[w50,w1,w5,w70,w27,w51],[w1,w5,w86,w27,w51,w72],[w61,w1,w5,w70,w27,w51],[w56,w6,w1,w5,w70,w51],[w6,w1,w5,w87,w51,w72],[w88,w57,w1,w27,w51,w72],[w56,w57,w1,w10,w51,w72],[w1,w5,w71,w51,w72],[w1,w5,w10,w73,w51,w72],[w53,w84,w1,w10,w51,w72],[w84,w1,w5,w70,w51],[w74,w1,w10,w27,w51,w72],[w53,w89,w1,w10,w27,w72],[w89,w1,w5,w70,w27,w51],[w90,w1,w10,w27,w51,w72],[w56,w1,w5,w70,w51],[w75,w1,w5,w10,w51,w72],[w1,w5,w87,w51,w72],[w19,w1,w5,w73,w51,w72],[w19,w75,w1,w5,w51,w72],[w76,w91,w1,w5,w27,w51],[w53,w76,w1,w5,w27,w72],[w92,w1,w5,w27,w51,w72],[w50,w1,w5,w93,w27,w51],[w94,w1,w5,w27,w51,w72],[w50,w1,w5,w27,w77,w72],[w50,w1,w95,w5,w27,w72],[w96,w1,w97,w5,w27,w51],[w81,w57,w1,w5,w27,w82],[w6,w98,w1,w5,w27,w82],[w6,w5,w32,w73,w51,w72],[w6,w89,w5,w93,w27,w51],[w56,w6,w1,w5,w93,w51],[w6,w1,w5,w99,w51,w72],[w84,w33,w6,w100,w51,w72],[w101,w33,w6,w5,w51,w72],[w33,w6,w5,w73,w51,w72],[w6,w1,w5,w102,w51,w72],[w103,w6,w1,w5,w51,w72],[w81,w46,w1,w97,w5,w51],[w81,w46,w1,w5,w82],[w104,w46,w1,w5,w51,w72],[w6,w105,w1,w5,w51,w72],[w6,w46,w90,w5,w51,w72],[w6,w46,w1,w97,w5,w82],[w106,w46,w1,w5,w51,w72],[w107,w106,w46,w1,w5,w72],[w53,w6,w1,w5,w73,w72],[w6,w1,w5,w108,w51,w72],[w84,w6,w1,w5,w51,w109],[w110,w6,w1,w5,w51,w72],[w1,w5,w111,w27,w51],[w81,w1,w52,w5,w54,w72],[w112,w1,w52,w5,w54,w72],[w113,w6,w1,w5,w54,w72],[w114,w6,w1,w52,w5,w72],[w79,w6,w1,w52,w5,w72],[w106,w1,w52,w5,w27,w72],[w6,w115,w90,w5,w51,w72],[w6,w1,w5,w54,w77,w72],[w53,w112,w1,w5,w54,w72],[w53,w114,w6,w1,w5,w72],[w53,w79,w6,w1,w5,w72],[w53,w6,w1,w5,w116,w72],[w81,w1,w97,w5,w54,w51],[w81,w1,w5,w54,w82],[w112,w91,w1,w5,w54,w51],[w6,w91,w1,w5,w54,w82],[w6,w1,w97,w5,w54,w82],[w79,w6,w1,w5,w82],[w80,w6,w1,w5,w54,w72],[w6,w1,w95,w5,w54,w72],[w79,w6,w9,w5,w51,w72],[w6,w9,w5,w54,w82,w72],[w79,w4,w16,w6,w5,w82],[w59,w4,w6,w70,w27,w51]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 11) (nx := stop_x_4) (decHints stop_P 140 [0x1f196270f170faac,0xfbb994b4b6fcbb0,0xaa11f1e9caabb9ce,0x9c4bbba11fe0f21f,0xfaac9c9c21f01f9c,0x1f01fbb31f1bb31,0xddddbbbbdd01f41f,0x9bb9bbfcfc41fafc,0xb21acc0faca1e01f,0x4be1f1b6b16bc0f6,0xacaca0f1c00f0e1c,0x7db1f450df7dbb9c,0xf1e9c1e4babb11f,0x71fbb71f68d6b0ea,0xf1c1c6a0fbb8dbb,0xd0f600f1c81fa0fd,0xd8daa1cd0f1c1c8d,0xfa0e80f81f8daa8,0x7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w6,w5,w87,w117,w51,w72],[w4,w6,w118,w5,w54,w82],[w79,w20,w4,w6,w5,w82],[w76,w4,w6,w5,w27,w77],[w113,w4,w6,w5,w27,w119],[w6,w120,w52,w5,w54,w72],[w79,w4,w6,w5,w77],[w80,w4,w81,w6,w5,w54]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 11) (nx := stop_x_4) (decHints stop_P 9 [0x8d8d71fccccc0f3d,0x81f18f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 88 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w2,w1,w5,w70,w27,w58],[w121,w1,w10,w27,w51,w72],[w1,w5,w70,w27,w58,w51],[w84,w33,w6,w5,w58,w51,w72],[w121,w6,w46,w1,w5,w51,w72],[w6,w1,w122,w5,w27,w51,w72],[w6,w1,w5,w27,w51,w123],[w6,w124,w1,w5,w27,w51,w72],[w125,w1,w5,w27,w51,w72],[w83,w1,w5,w27,w51,w72],[w6,w126,w5,w27,w51,w72],[w6,w85,w1,w5,w27,w51,w72],[w16,w1,w10,w27,w51,w72],[w16,w6,w46,w1,w5,w51,w72],[w50,w1,w5,w10,w27,w51,w72],[w61,w1,w5,w10,w27,w51,w72],[w6,w1,w5,w127,w27,w72],[w128,w6,w1,w5,w27,w72],[w6,w1,w5,w70,w27,w51],[w56,w6,w1,w5,w10,w51,w72],[w57,w1,w10,w27,w51,w72],[w84,w1,w5,w10,w51,w72],[w89,w1,w5,w10,w27,w51,w72],[w53,w1,w10,w27,w51,w72],[w1,w5,w127,w27,w72],[w1,w5,w70,w27,w51],[w56,w1,w5,w10,w51,w72],[w84,w19,w1,w5,w51,w72],[w19,w89,w1,w5,w27,w51,w72],[w56,w19,w1,w5,w51,w72],[w20,w50,w1,w5,w27,w51,w72],[w20,w6,w1,w5,w54,w51,w72],[w56,w20,w6,w1,w5,w51,w72],[w6,w1,w129,w27,w51,w72],[w59,w6,w1,w5,w27,w51,w72],[w59,w6,w1,w27,w51,w72],[w1,w129,w27,w51,w72],[w76,w1,w5,w27,w51,w72],[w50,w57,w1,w5,w27,w51,w72],[w50,w1,w5,w32,w27,w51,w72],[w33,w50,w1,w5,w27,w51,w72],[w130,w50,w1,w5,w27,w51,w72],[w50,w91,w1,w5,w27,w51,w72],[w131,w50,w1,w5,w27,w51,w72],[w53,w50,w1,w5,w27,w72],[w50,w1,w97,w5,w27,w51,w72],[w132,w50,w1,w5,w27,w51,w72],[w107,w50,w1,w5,w27,w72],[w6,w1,w133,w5,w27,w51,w72],[w61,w55,w1,w5,w27,w72],[w61,w6,w46,w1,w5,w51,w72],[w61,w6,w1,w52,w5,w27,w72],[w96,w1,w5,w27,w51,w72],[w55,w57,w1,w5,w27,w51,w72],[w33,w55,w1,w5,w27,w51,w72],[w55,w1,w97,w5,w27,w51,w72],[w132,w55,w1,w5,w27,w51,w72],[w107,w55,w1,w5,w27,w72],[w81,w57,w1,w5,w27,w51,w72],[w112,w57,w1,w5,w27,w51,w72],[w6,w98,w1,w5,w27,w51,w72],[w134,w6,w1,w5,w27,w51,w72],[w6,w57,w46,w1,w5,w51,w72],[w84,w6,w57,w1,w5,w51,w72],[w6,w57,w1,w5,w54,w51,w72],[w56,w6,w57,w1,w5,w51,w72],[w6,w57,w1,w5,w135,w51,w72],[w136,w6,w57,w1,w5,w51,w72],[w6,w57,w1,w5,w27,w82,w72],[w107,w6,w57,w1,w5,w27,w72],[w84,w6,w5,w32,w51,w72],[w6,w89,w5,w32,w27,w51,w72],[w6,w1,w5,w93,w27,w51],[w56,w6,w1,w5,w32,w51,w72],[w84,w33,w6,w1,w5,w51,w72],[w84,w33,w6,w5,w51,w72],[w33,w6,w89,w5,w27,w51,w72],[w56,w33,w6,w1,w5,w51,w72],[w130,w6,w1,w5,w54,w51,w72],[w56,w130,w6,w1,w5,w51,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 861 [0xe9b887b4b9b7b87b,0x20e4b6b611224b61,0xb60e6b661e1a60e1,0x6b4b6b6b1e17b4e4,0x4bbbbb4b6b6b4b6b,0x4be0f4b1b1170fbb,0x64b6c634b24b0d4b,0xe606f61e4b2e64b6,0x699210b0b160e9c1,0xc260e9c6621e4b2e,0xde0f8c2629922126,0xdc4b66c660e8c667,0xb260e9c663b63b0e,0xb6b226121211f4b0,0xb60e6b663e1334b4,0x1f6aaac21f14bbbb,0xac6bb32f41f228c3,0x4ba4ba4ba3e1c0fa,0xa610e4b6b4b6b4ba,0x61e16b4e6a6b6b0e,0x6b3e16b6b0e4b64b,0x1f4bbb4bbb4b6b4b,0xbdc42f0e4bc0f4b3,0xa6671ffce1fbb1e6,0xb26181f1100fe1f6,0xfbb3e1334b4b6b6,0x4b32f0e4bbb1e6b8,0xb4b9c9cf1f32f14f,0xbb9c02fbb4bbb994,0xb4b52f9c0e4baa4b,0x2fbb0ba12f19c9c4,0xf291faacc1f4b333,0x2fbb6b611661662,0xb6bb1e1a60e16c1f,0xba4ba1e160e6b66b,0x6b4b6b4baa4baca4,0xba6b8ea6e1a1e14b,0xb4b6b4b6b1e11ea6,0xb91f4b52fbb4bbbb,0xebb9e6b9e14bc0f4,0xb32fbb13f32f22f2,0xfbbbb72fbb32fbbb,0xf1e699bb80f01f32,0x1fbbabbaabbbb01,0xb9901f01fbbbb22f,0xb9bf7d16f7d7d0eb,0xbfbbaa4b4b540dfb,0x7d67d27dbbaa20e9,0x640df6dd7d6bb23f,0x4b41f6dddd0e6bb6,0x2a2121212bb6bb61,0x22aac6b26b26262a,0xf21f216aa6b663e1,0x3aac8c262a2a2221,0xeaaca1e16aa8c663,0x6aa00fe11e6b2262,0x6c6b6a63ea6b0ea6,0xac22a8c4ba99118c,0xc8c0ea82fa8c24fa,0xaac33f11218c3eaa,0xa28f1a2128c34f62,0xfaac24f6b6c21ac,0x6a0e66baca940dfa,0x6a660e166c643f0e,0x79f126baacaac82f,0x61a61279fb40df6a,0xb6b66c6a0e644f0e,0x21a8caac8c6a0e66,0x4b64b8c0e24b260e,0xa7d4b0d92daa8c4b,0x62699117c7c4bac3,0x669c92f6aaac4b0e,0xb620b4b0e6aa6aac,0x661179fb40df92f4,0xa6aa67c7ca0e69c2,0x6b54f127caacaac6,0x96b7c264f6b20b7c,0x9bb69bb4bbb94bbb,0x6b7c6b6b7ca680f6,0x7c64f54f6b6b7c6b,0xbf4babfbb4b6b67c,0x4b9c4b4b9c9c74fa,0x4b1b1b4bbb9c4bbb,0xb0dabf9c9c4b4b1b,0x4b6b1e1ab84f63b1,0xdc84f0e4b34f4bbb,0x6ffcabf94fbb1e6b,0xb9bb00f94f6abbf2,0xf53f36f0ebb994b4,0xaa4b4b9951f51f46,0xf53f3221e51f4b4b,0xc66f956fbbbb9653,0xbbf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w81,w46,w1,w5,w51,w72],[w112,w46,w1,w5,w51,w72],[w137,w6,w1,w5,w51,w72],[w53,w6,w46,w1,w5,w51,w72],[w6,w46,w1,w97,w5,w51,w72],[w6,w46,w1,w5,w82,w72],[w107,w6,w46,w1,w5,w51,w72],[w107,w6,w46,w1,w5,w72],[w6,w1,w5,w73,w51,w72],[w84,w6,w1,w5,w51,w138,w72],[w53,w84,w6,w1,w5,w51,w72],[w74,w6,w1,w5,w27,w51,w72],[w53,w6,w89,w1,w5,w27,w72],[w1,w5,w139,w27,w51,w72],[w140,w1,w5,w27,w51,w72],[w81,w1,w52,w5,w27,w51,w72],[w112,w1,w52,w5,w27,w51,w72],[w141,w6,w1,w5,w27,w51,w72],[w113,w6,w1,w5,w27,w51,w72],[w6,w1,w52,w5,w54,w72],[w107,w6,w1,w52,w5,w27,w72],[w142,w1,w5,w27,w51,w72],[w143,w1,w5,w27,w51,w72],[w6,w144,w1,w5,w27,w51,w72],[w6,w144,w5,w27,w51,w72],[w6,w1,w5,w27,w51,w109],[w145,w1,w5,w27,w51,w72],[w104,w1,w5,w27,w51,w72],[w6,w90,w1,w5,w27,w51,w72],[w6,w90,w5,w27,w51,w72],[w6,w1,w5,w27,w51,w77,w72],[w53,w112,w1,w5,w27,w51,w72],[w53,w6,w1,w5,w54,w72],[w53,w6,w1,w5,w135,w51,w72],[w53,w136,w6,w1,w5,w51,w72],[w53,w6,w1,w5,w27,w82,w72],[w6,w146,w1,w5,w27,w51,w72],[w81,w1,w5,w54,w51,w72],[w112,w6,w1,w5,w54,w51,w72],[w112,w1,w5,w54,w51,w72],[w114,w6,w1,w5,w51,w72],[w6,w91,w1,w5,w54,w51,w72],[w131,w6,w1,w5,w54,w51,w72],[w6,w1,w97,w5,w54,w51,w72],[w79,w6,w1,w5,w51,w72],[w6,w1,w5,w54,w82,w72],[w107,w6,w1,w5,w54,w72],[w6,w75,w1,w5,w51,w72],[w88,w4,w57,w1,w27,w58,w72],[w4,w1,w5,w71,w58,w72],[w84,w4,w1,w5,w70,w58],[w4,w1,w5,w147,w27,w58,w72],[w19,w4,w1,w5,w27,w58,w123],[w148,w121,w4,w6,w46,w5,w72],[w149,w6,w57,w1,w5,w135,w58],[w4,w6,w46,w5,w58,w150,w72],[w151,w4,w6,w46,w5,w58,w72],[w4,w6,w98,w46,w5,w58,w72],[w134,w4,w6,w46,w5,w58,w72],[w134,w4,w6,w91,w5,w27,w58],[w152,w4,w6,w57,w27,w58,w72],[w152,w4,w6,w27,w58,w72],[w137,w4,w6,w57,w5,w58,w72],[w4,w6,w57,w46,w5,w153,w72],[w154,w4,w6,w57,w46,w5,w72],[w4,w6,w57,w91,w5,w27,w153],[w4,w6,w57,w155,w5,w58,w72],[w6,w57,w1,w5,w27,w156,w72],[w4,w6,w5,w157,w58,w72],[w158,w84,w4,w6,w5,w72],[w84,w4,w6,w5,w93,w58],[w33,w4,w6,w5,w27,w58,w123],[w4,w81,w46,w1,w97,w5,w58],[w137,w4,w6,w91,w5,w58],[w4,w6,w46,w122,w5,w58,w72],[w4,w6,w46,w5,w58,w123],[w159,w121,w4,w6,w46,w5,w72],[w4,w6,w46,w91,w97,w5,w58],[w4,w6,w46,w91,w5,w153],[w4,w6,w160,w46,w5,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 789 [0x4b4baabbbb1c1c99,0x38f1c1c7d1c00f1c,0xe91c1cb4f1ca4f1c,0x4b1c1c4ba4b4bbb1,0xc4b4b1c1c150df1c,0xbbbb1e9aa1cfc1e1,0xc9c0d20f1c1cacac,0x3f4b948f76f4b0e1,0xbbb1f4bacbbacbb6,0xf9c0ea1c73fbb38f,0xa1c1cb4f1c9caab1,0xc1c73f1c9c1c1c1e,0x4b9350df83f4b1ca,0xf350df1cacac20f,0xf1c350dfc4f9cac2,0xb1f9c2e1cac20f20,0xffcfc1c1c00f0e1c,0x8f58fa7d1ea16ff1,0x1ba1b91b946f74f5,0xfafcfca2fa1b7d1b,0xb7dbb89ffc58fa58,0xfc68f00fd4f4b3d4,0xaa02fa2f7d4b7d4b,0xf63dc4b12f9fc221,0x30e4b0b0baacbbc1,0xb94b994b662134b3,0xb4b86f9c4b14b114,0x29921a29caaacaa4,0x6aa8c6633aac8c21,0xca0f93f7ca0fa29c,0x7c4b2a0b2b2fa4b8,0x3faabbbb2eae4f3a,0x4fafca6696fab2f9,0x9cac3ca6ff4f0eae,0xb6b2629922112126,0xb0b60e6b66117db,0xb664b4b64b269911,0xb3dbbfc910b260e6,0x3b3b3dbb331320b0,0xbb663e160e3c6633,0x661166d4fbb6b0e6,0x62699210b0b60e6b,0xc260e9c0e61e4b0e,0xd76f8c2629922126,0xc962f0b260e8c667,0xf8c0e20b0b7d63ff,0xb60e8c663b3b7dc2,0xcfc905f364b243f6,0xa1c00f8c4b4b8c67,0xc605f6bb6a2e615f,0xbb15f6a0e6bbbb66,0x8c9c8c9ca3fbb25f,0xfc1cbb3cac6b900f,0xcaa6bb6f8c9c8c9c,0xb666b61ca8c9c8c9,0xc0e6996bb1c620bb,0x1c1cc6f693f7d1c1,0x990e635f1c61c1c6,0xfd0f1c66aa99bbbb,0xc00f1c15fb2f1c45,0x99d0f7dafc1e91e1,0xabbbbd0f7daabbbb,0xf96d0fd0f25f96fa,0x8d9d0f1cd6f7d945,0xc1c55fbb6ac6fbb6,0xb1e9a1cfc1c1c7d1,0xf4f0dbc1c1caabbb,0x8daa1ca65f1caa3f,0xfa1c635f1c61ea8d,0x1c55fe6fa1cd6fd0,0xc1e665f1c1eafcaa,0xd6c6a61c675f6bcb,0x1c1cd0f1c1c6a668,0xfaa23f13f0efc2d,0x30f30f99fcfc30f3,0x8db8b81f30f30faa,0xb9b4b4b14f4b0efb,0x8bb3e9b4b4b99889,0xb9b9bfbfb8fb9b9b,0x669b9b4b4b52f4bf,0xb9b7b7c888cd50df,0x1e9b1189b4c999b2,0x27cfc9b7b7c9b9b9,0x9bfb4b3e9b4bfb4b,0x9b9bbb89b9bcc89b,0xc9b9b8bd9b9b4bfb,0xfbb1f9b1c1c5b5b1,0xc85d9b881e9b884b,0x4b0e9bb1f9b0e4b1,0x8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w4,w83,w46,w1,w5,w58,w72],[w4,w6,w46,w85,w5,w58,w72],[w6,w46,w1,w5,w156,w72],[w84,w4,w6,w5,w58,w123],[w161,w4,w6,w5,w27,w58,w123],[w4,w6,w5,w162,w58,w123],[w163,w4,w6,w5,w58,w123],[w84,w4,w6,w85,w5,w58,w72],[w148,w0,w4,w6,w70,w27,w58],[w148,w4,w6,w5,w70,w27,w51],[w164,w6,w10,w27,w51,w72],[w56,w4,w6,w5,w70,w58,w51],[w20,w164,w6,w27,w51,w72],[w121,w20,w4,w6,w54,w72],[w165,w6,w5,w27,w51,w72],[w4,w6,w5,w111,w27,w58],[w20,w6,w9,w27,w51,w72],[w6,w9,w10,w27,w51,w72],[w6,w166,w9,w5,w27,w51,w72],[w6,w9,w5,w54,w51,w72],[w56,w6,w9,w5,w51,w72],[w167,w4,w6,w27,w51,w72],[w168,w4,w6,w5,w54,w51,w72],[w79,w4,w16,w6,w5,w51,w72],[w4,w16,w6,w5,w54,w82,w72],[w59,w4,w6,w10,w27,w51,w72],[w4,w50,w6,w5,w70,w27,w51],[w4,w6,w5,w86,w27,w51,w72],[w61,w4,w6,w5,w70,w27,w51],[w56,w4,w6,w5,w70,w51],[w4,w6,w5,w87,w51,w72],[w20,w169,w6,w27,w51,w72],[w56,w169,w6,w5,w51,w72],[w20,w4,w6,w27,w51,w109],[w53,w20,w4,w6,w54,w72],[w4,w6,w118,w5,w54,w51,w72],[w79,w20,w4,w6,w5,w51,w72],[w20,w4,w6,w5,w54,w82,w72],[w107,w59,w4,w6,w27,w72],[w53,w76,w4,w6,w5,w27,w72],[w170,w4,w6,w5,w27,w72],[w4,w50,w6,w122,w5,w27,w72],[w4,w50,w6,w5,w27,w123],[w4,w50,w6,w5,w27,w77,w72],[w4,w50,w6,w95,w5,w27,w72],[w132,w4,w6,w5,w27,w51,w123],[w4,w6,w5,w135,w51,w123],[w136,w4,w6,w5,w51,w123],[w4,w6,w5,w27,w82,w123],[w161,w4,w6,w5,w27,w51,w123],[w4,w6,w5,w162,w51,w123],[w163,w4,w6,w5,w51,w123],[w4,w6,w52,w5,w27,w119,w72],[w61,w113,w4,w6,w5,w27,w72],[w4,w6,w5,w111,w27,w51],[w6,w120,w52,w5,w27,w51,w72],[w4,w81,w6,w52,w5,w54,w72],[w112,w4,w6,w52,w5,w54,w72],[w113,w4,w6,w5,w54,w72],[w79,w4,w6,w52,w5,w72],[w4,w106,w6,w52,w5,w27,w72],[w4,w6,w5,w54,w77,w72],[w53,w112,w4,w6,w5,w54,w72],[w53,w79,w4,w6,w5,w72],[w53,w4,w6,w5,w116,w72],[w6,w120,w5,w54,w51,w72],[w4,w81,w6,w97,w5,w54,w51],[w4,w81,w6,w5,w54,w82],[w4,w6,w97,w5,w54,w82],[w79,w4,w6,w5,w82],[w80,w4,w6,w5,w54,w72],[w4,w6,w95,w5,w54,w72],[w4,w6,w9,w5,w27,w58,w171],[w172,w167,w4,w6,w27,w58,w72],[w148,w4,w164,w6,w10,w27,w72],[w148,w20,w4,w164,w6,w27,w72],[w4,w173,w6,w122,w5,w27,w72],[w4,w173,w6,w5,w27,w123],[w4,w6,w115,w90,w5,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 88) (nx := stop_x_5) (decHints stop_P 675 [0xc4bab1f1e4b1ce0f,0xd0d1c1caa4ba4b1,0xbcc81c1c4b4b1c4b,0xb88d50df84bfb9b9,0xf9b9b9c9b9ccb9b9,0xcb9bcc0e9bcc9bcb,0x34b814b11f1e9b9c,0x6b661e1a60e16b63,0x313070df70f0c60e,0xe6bb1b1b60e3c0e6,0x6ccd0e0ccd60c0c0,0xbfb860e9c660b0b6,0x6231e9b884bfb5cf,0x2622fb332160e3c6,0x93b360e6b663e1fb,0x63d62c1b1b662c69,0xf3d63d688f78fbb,0xf1b3d61b662c699d,0x8f60e6b6633226d0,0xff6fbc6a88ff6f97,0x142f3c07f6aaac21,0x11b96241f07f131f,0xddddc0fbb970df4b,0xdf2ebb22fe1f0ebb,0xb72f71fbbdddd070,0xb9bb3d3dbb99f1eb,0xb60e6b66211edd9b,0xd0e61b1b99dd7d6b,0xe6b0e6116116ddd,0x2c18f6bb0e6bb1e6,0x7f18f98f18fbb0e6,0x6a617f2c2c98fbc1,0xac82f27fa3c66a0e,0xb3a8c0e2fb68c1e2,0xe6fb6606f60ef,0x43f39c9c6fb9c0e6,0x9c0fb6b44f327f6b,0x3ccb8c8ccbcb8c9c,0xcb993ecb1b1b1ecb,0x9c0ecb8ccb8c9c9c,0xabab668ccb4bcb9c,0xcbcb0e9c002ecb2c,0xbcc0ecbcbfcb9c9c,0xb9ccb0e9ccbcc2ec,0xbfb37facac37f0ec,0xfb4b4b0efb4b86f4,0x329ca0fa0f1e9cfb,0xa0f93faa8fa0fa8f,0xc2cbcbc00bcbcb2f,0xbc8da2c2c0eae4f2,0xcbaa0dbcaf4faabc,0x5f9c6ba6f3c8dacb,0x18f8d8dcb8dcb8d0,0xcbcc0ecb2ccb2c66,0x8d15f00a9fcbcc0e,0xecbacbbbcbcc0ecb,0xbbba3fcb0ecca9f1,0xcbcccbacbacb18fb,0xcbcccc3d8dab6fcb,0xf1b1b7d1c68d99cb,0xf661c61c1c61c6a8,0x1c0e61ca0f8dbbc6,0x6cc2c6bcbc6635f6,0x1cb9fa0f6cb68d00,0x62c1c2c1c1c55fbc,0xb00ccccbcbc2c8d6,0xfccacc0ebc1ccbc,0x20fcc20fcc20fcc2,0xb5ea65f0eacbbcbc,0xa17f8d8df6fbcbcc,0xcbacbacbcbaacbcb,0x6f00cbcbcccb2c0e,0x2ccbb9f2c8da2cae,0x8dbcbc8d75f1ecba,0xccccca2cbcbc002c,0x6600dc303c60e8d2,0x2f9c9c4b6c668c6c,0xebc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 239 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w1,w5,w10,w27,w58,w72],[w2,w6,w57,w1,w5,w27,w58,w72],[w2,w6,w46,w1,w5,w58,w72],[w1,w5,w10,w27,w58,w51,w72],[w19,w1,w5,w27,w58,w51,w72],[w6,w1,w5,w27,w51,w174,w72],[w148,w6,w1,w5,w27,w51,w72],[w6,w57,w1,w5,w27,w58,w51,w72],[w33,w6,w1,w5,w27,w58,w51,w72],[w6,w46,w1,w5,w58,w51,w72],[w6,w1,w5,w27,w51,w60,w72],[w159,w6,w1,w5,w27,w51,w72],[w6,w1,w5,w27,w51,w175,w72],[w121,w6,w1,w5,w27,w51,w72],[w6,w1,w5,w54,w58,w51,w72],[w16,w6,w1,w5,w27,w51,w72],[w6,w1,w5,w10,w27,w51,w72],[w1,w5,w10,w27,w51,w72],[w19,w6,w1,w5,w27,w51,w72],[w19,w1,w5,w27,w51,w72],[w20,w6,w1,w5,w27,w51,w72],[w50,w6,w1,w5,w27,w51,w72],[w50,w1,w5,w27,w51,w72],[w61,w6,w1,w5,w27,w51,w72],[w55,w6,w1,w5,w27,w51,w72],[w55,w1,w5,w27,w51,w72],[w6,w57,w1,w5,w27,w51,w72],[w6,w1,w5,w32,w27,w51,w72],[w33,w6,w1,w5,w27,w51,w72],[w130,w6,w1,w5,w27,w51,w72],[w6,w46,w1,w5,w51,w72],[w84,w6,w1,w5,w51,w72],[w6,w89,w1,w5,w27,w51,w72],[w6,w1,w52,w5,w27,w51,w72],[w6,w1,w5,w27,w51,w138,w72],[w53,w6,w1,w5,w27,w51,w72],[w176,w6,w1,w5,w27,w51,w72],[w6,w1,w5,w54,w51,w72],[w56,w6,w1,w5,w51,w72],[w4,w16,w1,w10,w27,w58,w72],[w4,w16,w6,w46,w1,w5,w58,w72],[w4,w16,w6,w46,w5,w58,w72],[w28,w6,w1,w5,w27,w58,w72],[w4,w6,w57,w10,w27,w58,w72],[w177,w4,w6,w1,w5,w27,w72],[w4,w6,w1,w5,w70,w27,w58],[w4,w57,w1,w10,w27,w58,w72],[w84,w4,w1,w5,w10,w58,w72],[w121,w4,w1,w10,w27,w58,w72],[w4,w1,w5,w70,w27,w58],[w84,w19,w4,w1,w5,w58,w72],[w19,w4,w1,w5,w27,w58,w60,w72],[w159,w19,w4,w1,w5,w27,w58,w72],[w62,w6,w1,w5,w27,w58,w72],[w20,w4,w6,w46,w5,w58,w72],[w4,w6,w46,w5,w58,w174,w72],[w148,w4,w6,w46,w5,w58,w72],[w148,w121,w4,w6,w1,w5,w27,w72],[w149,w6,w57,w1,w5,w27,w58,w72],[w4,w81,w57,w1,w5,w27,w58,w72],[w112,w4,w57,w1,w5,w27,w58,w72],[w4,w6,w1,w5,w27,w58,w150,w72],[w151,w4,w6,w1,w5,w27,w58,w72],[w4,w6,w98,w1,w5,w27,w58,w72],[w134,w4,w6,w1,w5,w27,w58,w72],[w4,w6,w57,w32,w27,w58,w72],[w4,w6,w57,w46,w1,w5,w58,w72],[w4,w6,w57,w46,w5,w58,w72],[w84,w4,w6,w57,w1,w5,w58,w72],[w4,w6,w57,w91,w5,w27,w58,w72],[w131,w4,w6,w57,w5,w27,w58,w72],[w4,w6,w57,w1,w5,w135,w58,w72],[w136,w4,w6,w57,w1,w5,w58,w72],[w4,w6,w57,w1,w5,w27,w153,w72],[w154,w4,w6,w57,w1,w5,w27,w72],[w84,w4,w6,w5,w32,w58,w72],[w158,w4,w6,w1,w5,w27,w72],[w4,w6,w1,w5,w93,w27,w58],[w4,w6,w1,w5,w27,w58,w178,w72],[w33,w130,w4,w6,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 239) (nx := stop_x_6) (decHints stop_P 2771 [0xb0b887b44280e484,0x989987b7b2244880,0xb71e7b8870f7b0e8,0x9bdbdb4b5b1e9840,0xe9b9898dbdb81e9,0xe12244e4b0b0b14b,0x9199116b611e0f62,0xb1111f6b0e1aa2e1,0x6b6b32fbb4bbbbb4,0x24d20e6b4b6b4b11,0x627dbb6b262e2991,0x6b66266221124426,0x4b6c266b6262126b,0x40e4b0e264244b22,0xb20b63b0b3b43b3b,0xcfc9fc96626123b3,0x68c420b60b40b8c8,0xb212a4b0e267c7c2,0x7c20b260b9fcfc94,0x2624b224b6c24b7c,0xb60e8c663b3b0e4b,0x1620b23326624b20,0xbb4b1e9dcdc21f12,0x4b10f4bdbadb1e4b,0xb0d4b10f9a2e94b9,0xddb0d0d4b0d0d0e4,0x1c4b994b31fbb4b0,0x64b6c610fac10f4b,0x61e4b6a0e62624b6,0x96616141f3b1e26d,0x229c9c2d6fc9fc96,0x7c7c67cc0f9c669c,0xc94b1160e20b0b26,0xb7c7c60b260b9fcf,0xe4b0e64b664b6c64,0x663e160e10f66260,0xb2dbb6b6621266ac,0x216334b113e1f3b3,0x10b6b6bfc9fc9662,0x66217c7c6b66b60b,0x80f4b6681f26671f,0x10b9fcfc92214f66,0xf1611dbf7c7c60b6,0xfdbf66262ac661e0,0x1e63b23b3b6d2d31,0x996bb996dbf2ddbf,0xba661ba7d958f6e6,0xaa66a1b61b1ba1b1,0xa6a6a9958f962e96,0x9fcfc94b21121226,0xf12128c7c7c26262,0xd02f8c262bb0e2f1,0x1f121160e8c66337,0x4bbb4bbb14b0e12f,0x6b4b6b4b12f4b52f,0xed0e4b0b10b14b4b,0xfc1fc99116b61223,0x1191f611c1fa192d,0xfbb17c7c17c62f6b,0x10b2e113f11e6b22,0xb72fbb4bbbbb10b1,0xb4b6b4b12f4b16f4,0x3e16b1123f8e14b6,0xb4e124fa1191e199,0x6b33f2ebb2e182f6,0xfcfc9124d4d0e29e,0x22126b7c7c262629,0xb26262bb2bb21211,0xe6b66327dbb6b26,0x129121920e14d116,0xbb1e16b12112a121,0xe6b22628fbb34f1e,0xb43fbb66bbbb9e11,0xb10b0e16b66b65e6,0xa664b9fcfc9220b4,0xbb1212119c7c7c4b,0x6332e4b9c4b44f4b,0x21e9c54f92f9c9c6,0x4f2264f122fdfd0e,0xc7c2629fcfc984f7,0x2a244f252f2a28c7,0xaac8c28c2a62262a,0xfdaa6aa8c0e6a1e2,0xa2a92aa1294f1aa2,0xf36f26fa2aa2aa69,0x262eaaca56f46f53,0x663ea38f8c8c66f2,0xaa48f8c8c76fab4f,0x63f6a63eaac0ea66,0xc2973f2123ba2a22,0xc7c7c262992fc2df,0xf60e2ac2212f6c28,0xa2f1e27dc4f8c283,0x260b0b1e60e8c0e6,0x229fcfc96114b3b2,0x4b64b64b667c7c4b,0x683f626a624b64b6,0xaac6622a61e4b64b,0x164b0b64b60b4b6a,0xbaa6964b694b614b,0x8f4bd4f89f64b6a4,0x66aa4baa4baca4b6,0x2ea4b9c4b9c4b83f,0x6aa93f9c9c86fa66,0x2b2f6a63eaac0ea6,0x14b110b1120b4d0b,0xd4f36fbbbb4b113f,0xcfc94b4b1196fe4f,0xa6f7c7cf4fa26a9f,0x5f3305fc2f4b114b,0x35fc6fb6fa3f25f1,0xb53f4bbb9d14b1e1,0xe4b14b0e14b4b6b4,0x14b6bdcd6f45fbb0,0x192dfc1fc99116b1,0x55f6b1291f6116da,0xe6b65fbb17c7c17c,0x14d120b0b10b1211,0x7c7c1a2619fcfc91,0x8f46fbbbb4b3e16b,0x6fbbbb14b116b6b6,0xb6b6bdc78f75fbbe,0x94d4b2e11e6b88fb,0xa662994bfc2dfc4b,0xf4bbb1e19c7c7c4b,0x4b14b14b4b9c4b56,0x9c07ff6f9c9c334b,0x4b0ebb4b02f6e91e,0xf9cac4bc4f4bacac,0x92d9998f4b1c4b99,0xb4bc2f17f2e92d6e,0xd4bc4f4bacac4bb,0xc27fbbac4b1c4b9c,0xca8facbb1c1c37fa,0x92d4bfcb9fa9f1c1,0xca2dfc2dfc2dfc3e,0xfc00f2dfc0e0dfaf,0x72f4b7d0e930f00f,0xa4b7d4baa4b34f7d,0xf30f4b00f4b30f7d,0xa4b75fe6f45f4b05,0xf4b9c1b4b7d4b1b,0xf30fa85fc9fa4b0,0xfa00f30fa30f00f0,0xaa0ba0b2aa230f30,0xdaa4b4b0ea28f16f,0x99a3e0df11a22ada,0xd7c7ca2292dfcafc,0xbac0dac378fd6f3a,0xb226d64b0d1b1ba1,0xad9faadababad3b3,0xb8fa4b211adaaaca,0x2f2ea114b6e0dfa2,0xc2e9f4bafbfebfaa,0xfcfc9663a2f33aaa,0xa16610cf7c7ca119,0x3e11cfaaacaaf9fa,0xf16210af1266ac66,0x13cf36c9fbb6b62c,0x661e161334b2195f,0x66b6b2d1fc9fc919,0xc7c17c1af6b166b1,0x62c8f2662af66217,0x9a647f3af6680f4b,0xc7c611996fc2dfc6,0xac66123f16114af7,0x5f27fd8f0e6b4f66,0xf6bb61163633d9f8,0x2164cfe8f67f6657,0x115cf24b120e14b1,0x16b7c7c1a19fcfc9,0xe13aaac6b6b1ea1e,0xbb60e96baa6baa60,0xe6a63e992fbb6bb,0x5f5afa5f61c6cf6a,0x1df1e9f6fbbbb1,0x1c101df1ba661ba9,0x66f9fa1e9201df1c,0xd99bb1c1c7cfa57f,0xaf6a687fa77f2e92,0x2dfc2d6fc2d7dfc6,0xdfc2dfc8cf2dfc2d,0xffc00f2dfc0e92,0x3f633f22f60e930f,0xf30f6a0e6a654f4,0x8f65f25f30f30f60,0xf30f1ba661ba07f8,0xf30fa66a30f00f00,0xf6a630fa30f00f00,0xb22f1f21880e4130,0xe8777b44284847b7,0x1e7b4e87b838b8b0,0xdb9bb98b8bbbb02f,0x5bdb0c5bdbdbbbbb,0xdb5ddb0ddb7ddb88,0xb0ecd0c8db0c8cd,0x60e14c0b550b0b18,0x89b8bb10e819b91f,0x4181e9b19b885858,0x838b80e757531184,0xb5c3e85c7738785c,0x804b891f16115c38,0x9b1820e819b9bdc0,0xc8855389b8bb10e8,0xb2b9b89cfcc880c0,0x7b70f818819b9b82,0x881162f4b19b0e18,0x8bb8bb89b89b8181,0x2b2b9b855184b84b,0xc87af61f880c0c88,0x10e81411e9b84b8d,0x8acf819b0e113f4b,0xb8b0e8779b9b4b4b,0xe8bb1e9b4e89b838,0xb8db9b9b8af832f0,0x4b72f4bfb8989fbf,0x989888b8b89b9b4b,0xb4b4b8db89b4b889,0xb9b88f8f9b0e89b9,0x26b6b11224b4b119,0xb776b0e1e0f60e12,0x6bbb4b3e14b6b1e4,0x6b8e170f116b4b6b,0xb8182e182f11f4e1,0x8f8fbb8bbbb89b89,0xb9b6b6b9e184b84b,0xb6b6b9b6b4b9b6b6,0xbbbdb994bbbbb4b9,0x8540dfdb99d1f0ed,0x4f7dbbdbdbd1fdb8,0xd8b8bd1fd1fbbbb3,0x27d26bcf1ed1f7d7,0xb17d6427b9afdbbb,0x9b660b74c0b70b80,0x78788ec8ec10e8ec,0xfb91e9bec9b89b88,0xb8db85b80c5b8898,0xfbfb0c9b85d80d84,0xb4b0c9b0c0c0e84b,0xfb9890dfb9b9b0c9,0xb0d0d5b85b1e80d8,0x9b9b0d8db0c887d9,0x5bdbdb9db4b985d8,0x884bdb0cdb5bdb0d,0x88db0dac4bdb5ddb,0xf0d97f0d20f1e0d,0x5c1b97f4b088a282,0x9f9b2b9b7b0b35f,0x17c7b9b2b147ce4f,0x38baaf4b682b96f,0xb5f4b6dc40b3b503,0xf79b2b9b40bf4f8b,0xa6f17c4c57c48bba,0x15cccf8b19f79b9b,0x1df89b88189b0e18,0xe9b3e89b9bdcf841,0xb9888b0c8bb9c2f1,0xdb9bb9db1ebbdb9b,0xbdbbb5b8bbbb89bb,0xbaf0db5faaf0d885,0x611df0ebb19f5d5d,0xb8db905fbbcafecf,0xc54c7c79b7b7c88b,0xb2bfcf8bbb71ccf7,0x7c09fa3f87b7cbb8,0xb61fbb8b9b2b9b7b,0xb9b7b7cb6fa11df8,0x9b7b7cb11df8b9b2,0x5cfcf61fecf39b2b,0xaf39b2b9b7b7c35f,0x1df8f50dfbb861fc,0x45f4bfb8fb9b9bc1,0x8bb89b889b9b4b4b,0x1df4b881b1b89b9b,0xd81de11df9b81bd1,0x91f16119b9b81d1,0xb1810e819b9bdc08,0x8855189b8bb10e89,0x9b8d11dfcc880c0c,0x1810e819b9b82b2b,0x9b10e81155f4b19b,0x882b2b9b85518bb8,0xdc8e11dfbb880c0c,0xcc0c84161e9b84b8,0xb1dcf813b00dc0dc,0x1e9b111e8189]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w84,w33,w4,w6,w1,w5,w58,w72],[w84,w33,w4,w6,w5,w58,w72],[w33,w4,w6,w5,w27,w58,w60,w72],[w159,w33,w4,w6,w5,w27,w58,w72],[w130,w4,w6,w46,w5,w58,w72],[w149,w6,w46,w1,w5,w58,w72],[w4,w81,w46,w1,w5,w58,w72],[w112,w4,w46,w1,w5,w58,w72],[w137,w4,w6,w1,w5,w58,w72],[w4,w6,w46,w5,w58,w60,w72],[w159,w4,w6,w46,w5,w58,w72],[w4,w6,w46,w91,w5,w58,w72],[w131,w4,w6,w46,w5,w58,w72],[w121,w4,w6,w46,w1,w5,w58,w72],[w4,w6,w46,w1,w97,w5,w58,w72],[w4,w6,w46,w1,w5,w153,w72],[w154,w4,w6,w46,w1,w5,w72],[w121,w4,w6,w46,w5,w58,w72],[w4,w6,w1,w122,w5,w27,w58,w72],[w4,w6,w1,w5,w27,w58,w123],[w4,w6,w5,w27,w58,w123],[w159,w121,w4,w6,w1,w5,w27,w72],[w4,w6,w124,w1,w5,w27,w58,w72],[w121,w4,w125,w1,w5,w27,w58,w72],[w4,w125,w1,w5,w27,w58,w72],[w121,w4,w83,w1,w5,w27,w58,w72],[w4,w83,w1,w5,w27,w58,w72],[w4,w6,w126,w5,w27,w58,w72],[w4,w6,w85,w1,w5,w27,w58,w72],[w4,w6,w85,w5,w27,w58,w72],[w179,w2,w4,w6,w5,w27,w72],[w177,w2,w4,w6,w5,w27,w72],[w2,w4,w6,w5,w70,w27,w58],[w121,w2,w4,w10,w27,w58,w72],[w2,w4,w5,w70,w27,w58],[w180,w4,w6,w5,w27,w58,w72],[w2,w4,w125,w5,w27,w58,w72],[w20,w4,w181,w6,w27,w58,w72],[w182,w20,w4,w6,w27,w58,w72],[w4,w6,w183,w3,w27,w58,w72],[w4,w6,w5,w184,w27,w58,w72],[w4,w6,w185,w5,w27,w58,w72],[w186,w4,w6,w5,w27,w72],[w4,w6,w145,w5,w27,w58,w72],[w53,w4,w6,w10,w27,w58,w72],[w148,w0,w4,w6,w10,w27,w58,w72],[w0,w4,w6,w70,w27,w58],[w6,w9,w5,w27,w58,w51,w72],[w4,w16,w6,w5,w54,w58,w72],[w148,w4,w6,w5,w10,w27,w51,w72],[w121,w4,w6,w10,w27,w51,w72],[w4,w6,w5,w70,w27,w58,w51],[w169,w6,w5,w27,w58,w51,w72],[w20,w4,w6,w27,w51,w175,w72],[w121,w20,w4,w6,w27,w51,w72],[w20,w4,w6,w5,w54,w58,w72],[w187,w6,w5,w27,w51,w72],[w4,w6,w188,w5,w27,w51,w72],[w173,w6,w5,w27,w51,w72],[w4,w6,w183,w5,w27,w51,w72],[w148,w55,w4,w6,w5,w27,w72],[w148,w4,w6,w52,w5,w27,w72],[w59,w4,w6,w27,w58,w72],[w121,w4,w50,w6,w5,w27,w72],[w189,w6,w5,w27,w51,w72],[w4,w190,w6,w5,w27,w51,w72],[w191,w4,w6,w5,w27,w51,w72],[w164,w6,w5,w27,w51,w72],[w4,w6,w125,w5,w27,w51,w72],[w4,w83,w6,w5,w27,w51,w72],[w121,w4,w6,w5,w54,w72],[w4,w6,w5,w139,w27,w58,w72],[w16,w6,w9,w5,w27,w51,w72],[w6,w9,w5,w27,w51,w72],[w20,w4,w16,w6,w27,w51,w72],[w4,w16,w6,w10,w27,w51,w72],[w4,w16,w6,w5,w54,w51,w72],[w56,w4,w16,w6,w5,w51,w72],[w4,w50,w6,w5,w10,w27,w51,w72],[w61,w4,w6,w5,w10,w27,w51,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 239) (nx := stop_x_6) (decHints stop_P 2490 [0x9eb0e8e6f8b9db0c,0xf51f060df0ebb9eb,0x888b998b9dbdb951,0x1f1d1dbb1bcccc1b,0xf0ebb75f21f0ebb5,0x60df0c31e51f8851,0x4b53b0252bf11df0,0x8c11dfbb0e8fb820,0xfb9b85d80d84b8bb,0xb1c9bdb3e9bbb84b,0xf0e1c5d9b5d5ddbd,0x99b9bbb9b3e9bd10,0xb5d9bcd9b9b1e99b,0xc0edb9db99b9b5d9,0x999b9b1c1cbd10f1,0xe9bdbdb88bb0e9b,0x98890e9bbd5d5dcd,0xb8fb9b88bb99881e,0x81c9b9b4b4bbd4bf,0xe9b5d0e8cd89b9b,0x9b5d9b5debdb1c1c,0xbd10f99b99b2e95d,0xd9b9bbb9b999b0e9,0xd10f9b0d9b0c0cb,0x9b5d5d9b5dbd9b9b,0xb1b8a2e8fb4bfb0e,0xb9b84b0c88a7f9b9,0xb985d5d88daf9b89,0xdb4b5bdb99db9db4,0x10f884b0c0cb5f5b,0x4bac884bac4b5d5d,0x910f4beaf4b10fac,0x9db1c9b1c1cdb99b,0x5b9b5b88b1f9b9db,0x1c9b9beb9bdb5b9b,0x9b0d9b0c0cbdbd9b,0xd9b4b9bbd880d10f,0x81d1c0e8fb89b9bb,0xfb9b80d84b8bd80c,0x821df81e9bb1f84b,0xb4b31f921df88b5f,0xbd9bb1f8bdeaf0d1,0xbd9b0c8cd8bdbb1d,0xd4b1c9b1c0e9ba5d,0xf1e9b1c9b9b4b4bb,0xd9b9b1b9ba9b9bb1,0xb0d4b9b0d9bcd9bb,0xb9b5d5d9b5dbd9b9,0xfbd1c10f1c1c9b4,0x9b1c9b4b20f9b9b1,0x1f1e9b1c0e9b1c0e,0xd9b9b1b9b1c9b9bb,0x99b5d5d9b9bcd9bb,0xc0c5bdb88db9acac,0x5d5d20f0e0c0d5b0,0x97f0d4b0c0dac20f,0xf0d0e0c0d20f0e0c,0xf783b58784841f20,0x6fb860e86c038ba7,0x9af0e89b9b4b6c0f,0x11df82c89b0e8a4f,0x1dfcc88dafa4f88f,0x9b8008006f4b88b2,0xdf6c68861e9b89b8,0xa0f6ccc6c2c6c560,0x868c6c9b6c06f2e0,0x6861e006f0868686,0xb2c1e0a4fcccc2c8,0xdfa4f1e0c21df9b9,0xf0e21dfcc9b9bd21,0xaf4b0883b281e006,0x60043dbb51e1fcce,0x1f6fb8280b80b010,0xb00b0b09b9b4b67,0x800e87789b889948,0xb0160081e9b89b0,0xb7b2281f2b7f440b,0xf777b490e4846c47,0xfb863e7b00db821d,0x9b1e89b9bdc680f6,0xb8eb5b5b83b553b8,0x9b3b55853b85bebe,0x14f9bdc9b9b84c4c,0xf21df921df04b0b4,0xc5fdc66b7f40b40b,0xc5f4bdc0b00b0c5f,0xbebeb5b3b553bc5f,0xc5f4c4cdc3b553b5,0x626112060c5fdc0e,0xc2fb21550e2126b,0xfb2212122fb2b2b2,0x6261130606b6bfb2,0xc2fb2355322886b,0xfb2218182fb2b2b2,0x1550e7b886b6bfb2,0xc7bfb7bfb2b2b7b,0x170f817bdc7bfb7b,0x7bfb7b17b17b1e18,0x7bfb7bfb7bfb7bfb,0xb6212211441e6bfb,0x1211216b0e212126,0xb170f1626b6b620e,0xb7bfb7bfb7b17b17,0xfe1fb7bfb7bfb7bf,0xf8c9e6b5e17b7b04,0xb0b680b8cbbd1,0x5bebeb5b3b553b0b,0xdc4c4c63b55653b2,0x6288628c8cfb1e26,0x4260b0bfb2020277,0xec628c8cfb662994,0x3552b2b3fb441e57,0xb2b554477333e2b3,0x1e2b0c3633633552,0x555c5c3d5f770b0b,0xe5c005c7976c744,0x4bd5f70b70b5c38b,0xb053b53bb0fb0f,0xb5bebeb5becb0f0b,0xb0fec4c4c4b3b003,0xc063b83bb0f4bb0f,0xb3b553b860e0800d,0x3b55053b85bebeb5,0x10e0dc9b9b84c4c6,0x1311318816b02fe0,0x138686868681835e,0xcc9b9b6b6b131313,0x77003060b80b686b,0xbeb5b755785c0e08,0xc4c5c3b1e03b85be,0xe7174417038b5c84,0xc5c637730e15c730,0x8b5c8b8b0e138b15,0x10e5fafac63445c3,0x7e11e2bbe11e2b1e,0xb3c0c61ffb0c1e2b,0xc61f0c9e2bfbfaff,0x443221e320b0b3c0,0x43b3b43b3b3663b3,0x8b8b63663771e33b,0x63c6363133c3c8b6,0xb0c60c0c3d669bb9,0x5d61b001b5b0c0c5,0xdcd2e0c60e0ccd5d,0x1bac64b832214b6c,0xe21129f16ab0bf0a,0x311e0f616b651151,0xc1e1a60e16b6221e,0xf4b160e6b60c0c60,0x42fdc142fdc5e111,0x2e187b87bfb0bffb,0xebb2b6b2b4e6b515,0xf61f0c61f0cbb0c1,0x3b20b0b117af331d,0x23b53b3b53b3b211,0x6625521126b2443e,0x2126b6b60c0c60c2,0xe31633631366b626,0x73173c3c6621e310,0xdf33b33b33b1363c,0xc3531522e339f270,0x60c22330e60e3133,0xbb960e3c60c531df,0xc0c5b0c60c0c92c,0xcd5d5d2c1b001b5b,0xdf65e0c63d2c2c0c,0x22ccdcd1e0c2c531,0xb0e03b06e23b23b2,0xcccc2c1e23e09e23,0x3e08ccbcb2c1e0ac,0x21e08ccccbcb8c8c,0xb23b30330b1bf0b2,0x1e091b1b90e02323,0xb200e3c003cabab3,0x4b6c4b6c20b6c0b4,0x3b0e03b04b6c4b6c,0xb24b24b24b6c4b6c,0xc2c4b24b23e04b24,0xadcbcb2c1e0acccc,0x2dcccbcbadac3e0,0xbd5f0b4b4b1e0ad,0x2333b13b033d5f3,0xcabab31e091b1b90,0xd8000e3c003c3003,0x8003b3b9b08004b6,0x30300a9b9b28683,0x883a3b3b3c0a0030,0xe71e41e7a3c3c300,0x7b0e3a331e8b1e49,0xa9e7b1e8b9e41e,0x23b23b8c02002002,0xc220e52000e2a3b,0xb08e3133a8c228c2,0xcc60e313e33b0e03,0x1e33c6cb61e0ac6,0xcbcb3c3c3e01e33e,0xb95f310b1e03ccc,0xe3b330e032230b3,0xabab31e091b1b933,0xe3c0e00e31323c,0x3b3b3000b0e310b3,0x6abab31e091b1b93,0xdc600e3c00330316,0xc31136631df6c80f,0xc3b0e03b0dc6cdc6,0x9f3129f13dc6cdc6,0xf6cb61e0ac6cc63,0xc3e013133e013136,0xf060fcccbcb60fa,0xfb0b6671f6fb1e06,0x2330e03660b80f6,0x1b1b93b213bfb60e,0x9c00fbabab63e069,0xb20b47f2b7f0b00e,0xb0e032281f2b7f20,0x91b1b93b3b22123,0x20032238cabab21e,0x4e0bb0e00e8c008c,0xbb6cd5e00c000e1b,0xcbc6c1e1b1e0c66c,0x1e0c531df2e0ccdb,0xfb8cdae0ccdbcbc6,0x81e73fb20b80b7fb,0x73505085c883388b,0xb85bebeb8eb5b5b8,0x731df5c83b0803b3,0x35c38b5c84c4c84c,0xd33d32bf330b1312,0xe30e23c33c363633,0xb120b4d260e3c662,0x3d22bf31213bf130,0x1138c23c26262bb2,0x3ba31dfbb3d3dbb3,0x3c7f3c3cc7f3b336,0x1dfbb13131313131,0xc7fbbc31df3d66b3,0xf63c60ec7f3d3c3c,0x332bf3fb233b33c7,0xe3c663c33620e322,0x22f1f21223bf2160,0x6b226d31df10e233,0xb663e1fb2622fb33,0x969b31df6bb960e6,0x696cc92c1e63d0e6,0x2c6e31dfbcbc6600,0xff31dfbb63d62c66,0xd63d61b3d1b6041d,0xc31df6640df9d0f3,0x662c1e63d0e6969,0x2c6d0fbcbc6a660e,0x1df152f1ed6d0f66,0x1df0aaac6fb22c14,0xb3f341df224b8c24,0x41df0accac612fbb,0xcb4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w53,w4,w6,w10,w27,w51,w72],[w4,w6,w5,w127,w27,w72],[w128,w4,w6,w5,w27,w72],[w4,w6,w5,w70,w27,w51],[w56,w4,w6,w5,w10,w51,w72],[w169,w6,w5,w27,w51,w72],[w19,w20,w4,w6,w27,w51,w72],[w56,w19,w4,w6,w5,w51,w72],[w20,w4,w50,w6,w5,w27,w51,w72],[w20,w4,w6,w27,w51,w138,w72],[w53,w20,w4,w6,w27,w51,w72],[w20,w4,w6,w5,w54,w51,w72],[w56,w20,w4,w6,w5,w51,w72],[w4,w6,w129,w27,w51,w72],[w59,w4,w6,w5,w27,w51,w72],[w59,w4,w6,w27,w51,w72],[w76,w4,w6,w5,w27,w51,w72],[w4,w50,w6,w5,w27,w60,w72],[w53,w4,w50,w6,w5,w27,w72],[w4,w50,w6,w97,w5,w27,w51,w72],[w132,w4,w50,w6,w5,w27,w51,w72],[w107,w4,w50,w6,w5,w27,w72],[w4,w6,w122,w5,w27,w51,w72],[w132,w4,w6,w5,w27,w51,w60,w72],[w4,w6,w5,w135,w51,w60,w72],[w136,w4,w6,w5,w51,w60,w72],[w4,w6,w5,w27,w82,w60,w72],[w4,w6,w5,w27,w51,w123,w72],[w4,w6,w5,w27,w51,w123],[w4,w6,w133,w5,w27,w51,w72],[w4,w6,w5,w27,w51,w119,w72],[w61,w55,w4,w6,w5,w27,w72],[w61,w4,w6,w52,w5,w27,w72],[w61,w132,w4,w6,w5,w27,w51,w72],[w61,w4,w6,w5,w135,w51,w72],[w61,w136,w4,w6,w5,w51,w72],[w61,w4,w6,w5,w27,w82,w72],[w4,w192,w6,w5,w27,w51,w72],[w4,w6,w5,w139,w27,w51,w72],[w140,w4,w6,w5,w27,w51,w72],[w4,w81,w6,w52,w5,w27,w51,w72],[w112,w4,w6,w52,w5,w27,w51,w72],[w113,w4,w6,w5,w27,w51,w72],[w4,w6,w52,w5,w54,w72],[w107,w4,w6,w52,w5,w27,w72],[w4,w142,w6,w5,w27,w51,w72],[w143,w4,w6,w5,w27,w51,w72],[w4,w6,w5,w27,w51,w109],[w4,w6,w145,w5,w27,w51,w72],[w4,w104,w6,w5,w27,w51,w72],[w4,w6,w5,w27,w51,w77,w72],[w53,w112,w4,w6,w5,w27,w51,w72],[w53,w4,w6,w5,w54,w72],[w53,w4,w6,w5,w135,w51,w72],[w53,w136,w4,w6,w5,w51,w72],[w53,w4,w6,w5,w27,w82,w72],[w4,w6,w193,w5,w27,w51,w72],[w4,w194,w6,w5,w27,w51,w72],[w4,w81,w6,w5,w54,w51,w72],[w112,w4,w6,w5,w54,w51,w72],[w4,w6,w97,w5,w54,w51,w72],[w79,w4,w6,w5,w51,w72],[w4,w6,w5,w54,w82,w72],[w107,w4,w6,w5,w54,w72],[w195,w4,w6,w5,w27,w72],[w196,w4,w6,w5,w70,w27],[w20,w4,w6,w9,w27,w58,w72],[w4,w6,w9,w10,w27,w58,w72],[w4,w6,w9,w5,w27,w58,w197,w72],[w198,w4,w6,w9,w5,w27,w58,w72],[w4,w199,w6,w5,w27,w58,w72],[w167,w4,w6,w27,w58,w72],[w148,w28,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w48,w58,w174,w72],[w4,w6,w5,w70,w27,w58,w174],[w148,w121,w4,w6,w10,w27,w72],[w148,w4,w6,w5,w48,w58,w72],[w148,w4,w6,w5,w70,w27,w58],[w4,w164,w6,w10,w27,w58,w72],[w4,w200,w6,w5,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 239) (nx := stop_x_6) (decHints stop_P 2981 [0x6b61166162229f16,0x16b0e61e31123f61,0x6b66bb6bb1e1a60e,0xb9e124fc1f0e160e,0xbafbafba9e13b113,0xa1e1fb6bfb6bfbaf,0x1ea6ba6b8ea6e1,0xfe191f116b01fe01,0xe1fb6cb6fb6fb601,0xe16bcccbcb6b6b5,0xe142f02fe182f62f,0xbbbfbbbfb6bfb6b1,0x1fb441dffb241dff,0xb541df2ebb9e6b9e,0x3f1bbb1bbb1bb3fb,0xddddbbbb641dfbbb,0x9bb91ebb33f22fbb,0xdd0e2c62c63d3dbb,0xbb0aabbbbdd1e6dd,0xbbbc541dfddbba00,0xb10b12ddddbbbcbc,0x21e13b2213b6e120,0x262bb2bb24bf1211,0xbb9e16b6b26b6b26,0x65e6b841dfbb66bb,0xf12d31dffb26b66b,0x30e216b22633224b,0xb61b7d1b60e6b663,0x6841dfbb69dd7d6b,0xcbc66006bb0e6996,0x1e63d6643f6bbddb,0xfb341df6dddd62c,0x612c661163144f13,0x336b6b1166222e31,0xa3311941df6b166b,0x320e339f270df0e3,0x330e60e3133c310e,0xe3c66a41df63d66,0xcc966bb2c92cbb96,0xfbcbc2c2c002c9cc,0xc3d2cbbbb92fb41d,0x2c62c2cbb2c62c62,0xbb2c3dbb2ca41df6,0x3d1b2cd41dfc41df,0xdf3d2c3d2c3d2c1b,0x66bb2c92cbbf9c70,0x70dfbcbc2c2c002c,0x2c3d2cbbfbbf54fc,0xfc70df2c662c62c6,0x194f64f1122cc70d,0x212121e10e26e121,0xfe16b26b26262a2a,0xa63ea6b0ea66aa00,0x93303100b3a0b6b6,0xcabab32c00391b1b,0x141df1e3aa3a74f3,0xc33c32c363a3a332,0x3a3a32caa3c2c2c3,0x2c363a3a323141df,0xea2aa84fa23c33c3,0x26262a2a21ea0e31,0xeaac0ea66aa8c23c,0xbabab0be41df6a63,0x1b1b931130abab00,0xa22aabab8cabfba9,0xfa22a8c22aa26f8c,0x8c3eaac8c0eaf41d,0x20e01e2fb226d2fb,0x22fb8c2051df00e,0xdf8c0a8c0e0151df,0xe0a00660a0e0251,0x6b4f6a36363351df,0xf41df6a660e16006,0x26b376f7cabaac66,0xfb40df0aab79f313,0x48f7caba0213c279,0x451df00660a03c1,0xb7c67cab6ab7ca0e,0x6b6b66006663f6aa,0x6abcbc6e41df2c66,0xb1bf41fa8c8cabab,0xfb30331bf30b1bf0,0x1b90e0151df3fb32,0x1e03cabab31e091b,0xbc1c8c3c00100e3c,0xccb8cac9cab551df,0xa0ecb8caccb8ccb8,0xecbcbf6bcbcb3ccb,0xccbccbbc9bc9cb90,0xbabcbab651df4ecb,0xc1bcb1bcb1b0ecba,0xacbaa9ccbcc1ccbc,0xcb3ccba0ecba8ccb,0xbab751df3ecb6bcb,0xb0a2cba9ccbababc,0x2c6b003c660a22ac,0xbbc0bc001c0a0ecb,0xab851dfcb1e00ec,0xcb0b08c9c9c0abab,0xab08c9c6ccb6c20b,0x1313fb6cb6fbabcb,0xcb900551dfcbcb2c,0xfcba4f1bcb1b91b9,0x51dfcbcccbcb651d,0xfcb0e0ab0abcbab7,0xf6cc0ffb64e0851d,0x2c6c560df6c6560d,0x6c006f0a0f6ccc6c,0x6fb6fb6fb69c6ccb,0xb6cb61e0251df0fb,0xb2c1e0a4fcccc2cf,0xdfa4f3e0951dfcbc,0xf0b51dfcccbcba51,0xf0bd5f73f1e0851d,0x33213033d5f30bd5,0xbab31e091b1b9002,0xc00e3c003c3003ca,0x940df0bcb0b028c8,0xab2ab28c0940dfcb,0xcb2c13130c51df22,0xb1bcb1b91b9cb900,0xcb00ab0abcbabcbc,0xe0204b0051df64e0,0xfb6fb6fb001e28c0,0x2c0a0a0a8c2283f2,0xa2fc51df0aca1e01,0xdf2c00fbfb2ca22a,0x3c1ad103c0aacd51,0xbacbadaccba01cbc,0xcb0ebccb93ccb6bc,0xe8ccbabab0ecb99,0xaccb8ccbcbaccbcb,0xb0ecbcc0ecbcbfcb,0xb1b1bcbcb1ccccb1,0xb3ccb6bcbacb2dac,0xccbcc0ecbabab0ec,0xecbacba0ecbaa8,0xcbc003c06b0a0ada,0xb0ab0e0cb01ca00b,0x6fbcbacb22a8ccba,0xa0b002ecb2ccb2c6,0xe36630b30bd7f3,0xb3600391b1b93320,0xa3c0e6366363caba,0xb0efb4bb8f4bfb6a,0xaafbafb3e320bfb0,0xfb662010fb9cfbfb,0x11fb91b1bfb1b99,0xbabe51df9cfb10fb,0xb9caaacaafbababf,0x210330b0b226da20,0xabab2100291b1b90,0x2a1e3226e0df2a8c,0x51df6aa8c668c262,0xf29c0a329c3ebf1f,0xb8c3a0f061dfaba0,0x161df8cfbfbfa03f,0xb02fbfb20babab0b,0x3cab1a91b1b90aba,0xa330ea0cf331abab,0x61dfaa33a3cd51df,0xaf9faa3c2ea3caa2,0xea2c1b2ca1ba2c0e,0xbb2c2caa2c6ea2c0,0x8d8d061df1ea2cbb,0xb2c1ba2c0e0161df,0x2c261dfa2caa2ca1,0xeabb2cbb2caa2caa,0xc0461df0a0361df2,0x7ca1cfa0aca1e012,0x2c69c62caab7cab,0x3cabab2cabcbc2c0,0x30b20b95f210ba3c,0x211230e00e20af21,0xabab21e091b1b932,0xe6b0e0100221126b,0x3000b33610b0b100,0xabfb1e091b1b9311,0xe01100e12cf616ab,0x108e11af1100e6b1,0xbb6cc6941df6e10,0x1e0101e16b6cb61e,0xcccbcb6b6b3e01e1,0x662af6fb1e06b06b,0x360b60b80f6fb0b,0x93213fb60e06330e,0xfbabab63e0691b1b,0x47f2b7f0b00e9c00,0x322c8f2b7f20b20b,0x91b1b9a3221230e0,0x32238cabab21e0,0x36b4af00e8c008c2,0xc6b6bcb6b0bcb0b0,0x66fb2cb20351df3,0xe70df33ab3ab33c,0x1b91b9cb900561df,0xb0abcbabcbcb1bcb,0x60ffb08c4e0cb00a,0xf6bd8fa01cbc8cfb,0xbb00a3e0bb00661d,0x6c57fbb6561df2e0,0xccc6c2c6cbb6c6bb,0x6bbbb6bb6ccb6ca6,0x6cb6a6cc6a41df2c,0xcb2cacccc2c661df,0x1dfcccbcbbbabbcb,0xccb9ccb60f6bcb76,0xb99cb0ebccb9acb8,0x3c6b67fcbabab0ec,0xecbac3c6b6bcbcb,0xcbbbcbaccb3ccb3c,0x1ccccb1b0ecbcccb,0xcb60facb1b1bcbcb,0xbab0ecbacb8ccb9c,0xfcbcccbcbcccccba,0xbcbaae8fcbcc861d,0xfa00ecba0ecba3c6,0xbcbc00a08c09c060,0xab0ab0e0cb01ca00,0x63c6bacb33a4cfcb,0xecbbbcbacb2c111e,0xb0e120b10b14b001,0xb1b93003fb2c1e14,0x1fbabab6b3002c91,0xd210b2caa6b2c2c6,0x1b930034e20b20b6,0x216babab2600391b,0xf61c96aa6b661162,0x666cf61c6969961d,0x696cc92c6bb61ebc,0xf6bcbc668d1c6600,0x1cbcbc1c5bf6061d,0xc1c966b61df1c61c,0xc92cbbbb2cbcbc91,0xfa5f1c66a00a9ccc,0xc68d8dbcbc1c1c5a,0xbc661df161dfbc6b,0xc91c91c7cf1e1cbc,0xb2c68d6bcbc2c1c2,0xccc9bcbc1c5bf2cb,0x2c2c002c0a2c2c9c,0xbcbc2cbcbc0e2c1c,0xdf1c2c1c1cbb1c1c,0xc20fcc1e92c2cc61,0xbc20fcc20fcc20fc,0xe91bcc1ccbbc1bbc,0x31df1e9bc6e977f2,0xacbcbac41dfbbbbf,0xcb361dfa1cbcbc1c,0x1cbcbc1ca761dfcb,0xbabcbcd61df1cacb,0xabcbc6ea87faa1cc,0xbcabca1bbcbc1bcb,0xd41df8d8d041dfaa,0xcb61df1cacbcb2ea,0xdfcbcb3ea1c1cbcb,0xcbcbcc61df1cae61,0xc1bbcbc1bcbaa1c1,0x61df1caabcabcaab,0xf61df6e0bc2e0d,0x61c6c6af1c6a00bc,0xbcbccc6c2c6c1c6c,0xc62c68d61cbcbc6c,0xcccc2c1cbcbc6a6c,0xbcbc1ca1cbcbc2ca,0x10e3dc2101e11ccc,0xdc6b6cdc6cdc6c32,0xe13120e126bdc6c,0xb24b24b232136e13,0x6b6b131313134b24,0xbdc142f16b6b3c3c,0xdc6b6bdc1e14bdc4,0x6fe1bbdcbbdc6b6b,0xb8c4b8c4b3c4b6b0,0xe45540e73e6b5e14,0xb7b332bf3fb8b8b1,0x112e4143e7b33557,0x57b7b223bf218b8b,0x2117b43448b74451,0x62e7b112db17b7b2,0x7b071df8bbb3b033,0xb8b7744003063b43,0x740b0b47b7b31e08,0x3b5bebeb5b70b0b,0x47b4c4c7b3b3b30e,0x51171dfec100e7b4,0x2b3223db8b8bdb1e,0xf23db8b8bdb1e41e,0xdb9e41e2b232d31d,0xb30b309e2b8bdb8b,0xb9890d1efb803b14,0xb5858b1e80d80d8f,0xb0d8db9b0d0d5b85,0x14b1efb882b2b9b9,0xb5855c1e8dc8fb88,0x7b8c880c2b82b2e9,0xf4b20c22e324b558,0xb3324b8c60e2666b,0x4b98c8c1eec4b224,0xd5b8b558bdbdb9db,0xb4b2b2bdb885b8b0,0xbdb0d0dacacecdb4,0xd20f0dec0d0d88d,0x550e7b17b4b7b20f,0x7b4b7b4b2b2b7b5c,0xbffafec7b4b880c,0xfb0fececdc887b4b,0x29f62e177b0f4bd1,0xc6b155122446b0e1,0xc3e16b6b6bfdc77d,0xe01006bdc6b6bbbd,0xb553b3b883b6b112,0x50503b15bebeb5b3,0xdcdc4c4c6c3b3b15,0x6bdc00dc1001dc00,0xdc0dc6b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w177,w4,w200,w6,w5,w27,w72],[w4,w200,w6,w5,w27,w72],[w177,w4,w6,w125,w5,w27,w72],[w20,w4,w169,w6,w27,w58,w72],[w20,w167,w4,w6,w27,w58,w72],[w4,w201,w6,w5,w27,w58,w72],[w148,w121,w20,w4,w6,w27,w72],[w20,w4,w164,w6,w27,w58,w72],[w4,w173,w6,w5,w27,w174,w72],[w4,w6,w5,w202,w27,w58,w72],[w4,w173,w6,w5,w27,w60,w72],[w121,w4,w173,w6,w5,w27,w72],[w4,w6,w5,w203,w27,w58,w72],[w148,w4,w164,w6,w5,w27,w72],[w148,w4,w6,w125,w5,w27,w72],[w4,w6,w144,w5,w27,w58,w72],[w4,w204,w6,w5,w27,w58,w72],[w165,w4,w6,w5,w27,w58,w72],[w205,w4,w6,w5,w27,w58,w72],[w121,w4,w6,w90,w5,w27,w58,w72],[w4,w6,w90,w5,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 239) (nx := stop_x_6) (decHints stop_P 672 [0x1010dc0dc01012e0,0xb100dc0dc0dc0dc0,0xc6cdc0c355338826,0xe06b6bdc2b2b6c0,0x1e1dc6cdc6c6bee1,0x6cdc6b6cdc6cdc6c,0xb4bbb4bbb1e16bdc,0xdc3e6b5e14b6b4b6,0x688168dc08081e0,0xb68680c855386830,0xe51ec1ec9b9b82b2,0x2b224bf21dbdb441,0x7ec7553e2b22442b,0x2b737378b78b7551,0x2b2b331e5fbec2b7,0xb8b7788001e2b3fb,0x70b880b5c5c31e08,0x3b5bebeb5b70b0b,0x35c4c4c5c3b3b30e,0x24bed3255038b5c0,0x349f3b3b4b20c233,0xe710e73c3c233c1e,0x5c5c3339f3270df1,0x8b49f35c5c355144,0x20044005c38b5c8b,0x3b3b200e3b7b7b20,0x1e700e7b02047b7b,0x85725c5c31bf8b8b,0xebeb5b0b00b02385,0x5c4c4c5c3b003b5b,0x6c200e2005c38b5c,0xf04b4b6c3b00e29c,0xdf9c09c9c0e0471d,0xb0e016c006c00571,0xad6c2200ad020e04,0x4bad6c0c0c553b3b,0xd5f1e7ecec2dad4b,0x70b00b054545c5c3,0x3b003b5bebeb5b5c,0xc5c38b5c5c4c4c5c,0xac0e01030e011006,0xb8860f6c330060f0,0xf49f6bf60f6c3b3,0x89b03808004b60f6,0x63b3b82828300682,0x31dbdb331e49b9b8,0x40b50b57b7b3395f,0xeb5b5bbb75574413,0x7b3b003b5bebebdb,0x11e81e7b337b4c4c,0xbeb5b45540b550b3,0x64c4cfb3b003b5be,0x880b000b633c3c33,0x3b5bebeb5b70b0b7,0x89b4c4c83b3b8008,0xb6c6c6631df66c6c,0xb000b886c0e9b889,0x3b65bebeb5b75570,0x688fb4c4c63b0060,0xdcdc60e9cfb0e6fb,0xe403b1b0c6dc080b,0x47f2b7fdbdbdcdc1,0xb0e40b00b07b7b22,0xeb5b5b671df75577,0x7b3b003b5bebebdb,0x2e7b4c4c]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 261 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w2,w6,w1,w5,w27,w58,w72],[w6,w1,w5,w27,w58,w51,w72],[w6,w1,w5,w27,w51,w72],[w4,w16,w6,w1,w5,w27,w58,w72],[w4,w6,w1,w5,w10,w27,w58,w72],[w4,w1,w5,w10,w27,w58,w72],[w19,w4,w6,w1,w5,w27,w58,w72],[w19,w4,w1,w5,w27,w58,w72],[w20,w4,w6,w1,w5,w27,w58,w72],[w4,w6,w1,w5,w27,w58,w174,w72],[w148,w4,w6,w1,w5,w27,w58,w72],[w4,w6,w57,w1,w5,w27,w58,w72],[w4,w6,w57,w5,w27,w58,w72],[w4,w6,w1,w5,w32,w27,w58,w72],[w33,w4,w6,w1,w5,w27,w58,w72],[w130,w4,w6,w1,w5,w27,w58,w72],[w130,w4,w6,w5,w27,w58,w72],[w4,w6,w46,w1,w5,w58,w72],[w4,w6,w46,w5,w58,w72],[w84,w4,w6,w1,w5,w58,w72],[w4,w6,w1,w5,w27,w58,w60,w72],[w4,w6,w5,w27,w58,w60,w72],[w159,w4,w6,w1,w5,w27,w58,w72],[w159,w4,w6,w5,w27,w58,w72],[w4,w6,w1,w5,w27,w58,w175,w72],[w121,w4,w6,w1,w5,w27,w58,w72],[w206,w4,w6,w5,w27,w58,w72],[w2,w4,w6,w5,w207,w27,w58,w72],[w2,w4,w208,w6,w5,w27,w58,w72],[w4,w208,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w209,w72],[w61,w4,w6,w5,w27,w58,w72],[w2,w4,w6,w5,w10,w27,w58,w72],[w2,w4,w5,w10,w27,w58,w72],[w19,w2,w4,w5,w27,w58,w72],[w20,w2,w4,w6,w5,w27,w58,w72],[w2,w4,w6,w5,w27,w58,w175,w72],[w121,w2,w4,w6,w5,w27,w58,w72],[w20,w4,w6,w3,w27,w58,w72],[w4,w210,w6,w5,w27,w58,w72],[w35,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w3,w27,w58,w174,w72],[w148,w4,w6,w5,w3,w27,w58,w72],[w182,w4,w6,w5,w27,w58,w72],[w4,w6,w211,w5,w27,w58,w72],[w23,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w212,w72],[w53,w4,w6,w5,w27,w58,w72],[w0,w4,w6,w10,w27,w58,w72],[w20,w0,w4,w6,w27,w58,w72],[w0,w4,w6,w5,w27,w58,w174,w72],[w148,w0,w4,w6,w5,w27,w58,w72],[w4,w6,w213,w5,w27,w58,w72],[w214,w4,w6,w5,w27,w58,w72],[w215,w4,w6,w5,w27,w58,w72],[w216,w4,w16,w6,w5,w27,w58,w72],[w20,w216,w4,w6,w5,w27,w58,w72],[w4,w16,w6,w5,w27,w58,w51,w72],[w4,w6,w5,w10,w27,w58,w51,w72],[w19,w4,w6,w5,w27,w58,w51,w72],[w20,w4,w6,w5,w27,w58,w51,w72],[w4,w6,w5,w27,w51,w174,w72],[w148,w4,w6,w5,w27,w51,w72],[w4,w50,w6,w5,w27,w58,w72],[w55,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w51,w175,w72],[w121,w4,w6,w5,w27,w51,w72],[w4,w6,w52,w5,w27,w58,w72],[w4,w6,w5,w54,w58,w51,w72],[w4,w6,w5,w54,w58,w72],[w4,w16,w6,w5,w27,w51,w72],[w4,w6,w5,w10,w27,w51,w72],[w19,w4,w6,w5,w27,w51,w72],[w20,w4,w6,w5,w27,w51,w72],[w4,w50,w6,w5,w27,w51,w72],[w4,w6,w5,w27,w51,w60,w72],[w61,w4,w6,w5,w27,w51,w72],[w55,w4,w6,w5,w27,w51,w72],[w4,w6,w52,w5,w27,w51,w72],[w4,w6,w5,w27,w51,w138,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 261) (nx := stop_x_7) (decHints stop_P 6564 [0xb7b5e427e44c3e0b,0xb6e495e470f440e0,0xbdb811f98ec8e0f7,0xdb987c7c7b82829d,0xb97b7c7c7b1e29db,0xc1e7b7c7c7b9db9d,0x1f4b20e0b7b7b7c7,0xd29924b994b31f22,0x6a426d2c0f241f26,0xf4b7c7c40f2a642,0xb81f94b71f4be1f4,0xf680f63b6d292da4,0x3b3b6da3b3b6d214,0x94b7c7c10f3b2426,0xd202f6f1f66d29aa,0x940f7c7c40fa66a6,0xa9652f96d2992d69,0xb40fa7c7c40f92d,0xfa40f61e7c6d20e,0x12f0e0b40f67c7c4,0x913f22f62f91fc1f,0x80f16f72f992d2d9,0xc40f40f82f24f23f,0xf34f33f40f40f7c7,0x92f2d2d44f943f28,0x3b6d23f80f3b54f9,0x92d2d940f7c7c40f,0xc40f94f84f74f64f,0xf2d92d26f940f7c7,0xc1e40f7c7c40f936,0x40b4d0b40f40f7c7,0x7b2212f24d0e410e,0x494db4841141447b,0x53f14147b47c4242,0xb46f75577b4db0e4,0x23db8b8bdb8b56fd,0x18412e7b2b2b7b32,0xb80b80b114470f4,0x9b0e1c1f4b166f81,0x8bb0e811453f1488,0x889b89b84b84b8bb,0x580b80b7558538f7,0x880c0c87780b50b5,0xb2b9b84b838c3f8b,0xb8899819b4b14482,0x8b4f4b886d2892dd,0x9b87c7c87c76f9b8,0xb8810b4e170f111e,0x16b6e191f21f6e10,0x80b10b878118748f,0x863fbb8bbbb780b8,0x6b89b86b9b84b84b,0x8993e16b1173f8e1,0x3f6b118118119811,0x6b4bbbbb4b181188,0x9b6b4b6b6b9b9b6b,0xd0e40b410b6b6b9b,0xc4242494db4844d4,0x262f212e41447b47,0xdb4141144147b7b2,0x5577b47b42424db4,0xbdb8bdb8b0cdbbb7,0x42e7b2b2b7b3223d,0x940e14d110b1410b,0xb47b1424249db4db,0x121dbdb2e10e46b7,0xb7b0e121122f31f1,0xdbbbbb70e1716b17,0xb289fa2f2bbc4fdb,0xdbdb16b6b7b7b6b6,0xbbdb217b7b121121,0xb26bdb7b7b6b6bdb,0x4ffb80b6b6b7b7b6,0x50b0b71880b0b88d,0x8db9440b0b578758,0x8419b7c7c8284b89,0x4b4b13f4b0efb0e4,0x89b8bb1484889b9b,0x8868f0c875585778,0x2b2b9b84b8388b8b,0xb0e48423e9b4b4b8,0x20b80b80b2241f2f,0x84248220e89b9b28,0x86f0d88e7f83820e,0x803b3b881b1b81b,0xb00b0083b3b0b3b0,0x8828abab9b3b3b80,0x29b2449b9bdb9892,0xb0e44b0b0b487c7c,0x4db44b414a4b0e40,0xe46c447b47c4849,0xb6c47b7b22c0f2fd,0xcec37b420e4db444,0xb1bdb1b93fdb4b3e,0x7b3b3b80e083bdb1,0xd11e7bb2f27babab,0xf4d40b4d0be0f14,0xf0e4d33fe1f0e4de,0x110b1140b4d0b4e4,0x4f96fbbbb8148f18,0xa6f29dbdb988511f,0x1815f7c7c05f2c2f,0xbb6fbba3f778125f,0x32c2c3bb8b8bc6f8,0x55fd6f45f5c5c35f,0x70b74d14d1e6f65f,0x8b0e74d77470b74d,0x75c15c10e34d331e,0xf770b77570b70b75,0x1e5c1e31e8b2e738,0xb75b7eb7eb75b1e7,0x4c74c0e73b707073,0x1e8b5c2e8b9e75c7,0x66f81810e815c2e3,0x810e89b0e134f4b1,0x5825f1889b8bb9d8,0x5fbb880c0c870e85,0x182b2b9b84b8dc87,0x2892ddb8899819b8,0x88f9b8878f4b886d,0x410b1e9b87c7c87c,0x4d140b0b10b1410b,0x121f6f29dbdb9887,0xe1ec1ec0e16b7c7c,0x18116b0e128f71f0,0x855816b6bbbbb80e,0xb99fbb0c0cbb07f1,0xdc27f17fdc0c98fb,0xd4ffb82e6b2b2b6b,0x82ddb894d8588188,0x19b7c7c8284b8998,0xb4b43f4bfb8fb0e8,0x889b8bb10e89b9b4,0x8837fbb807f18877,0x85c89b84b8388b8b,0x5b1e71779d773e9b,0x75b5b77eb7ebeb77,0xc74c0e73b707073b,0x1e8b1e7fb8815c74,0x3e75c15c10e39d33,0x85c85c838388b88b,0x31e8b5c2e8b5cae7,0x11f3e911f3e95c2e,0xe9bd6e944f81f4e9,0x84b84b80ebb846f6,0xeb2d99bd89b8bd9b,0xbb0c8b6fa3fbdae9,0x4bc9f80d4b37f80c,0xd9b5d8bd9b0d885f,0xbbd4bb8fbb4bbd85,0x10f9b9bbd4bbb9b9,0x1e5bbe91e5b1e9bd,0xf86f0d68f0c0c56f,0xae5bbd5d5dbd0d93,0xd5dcd0ce9f0c0dbd,0xbd20f5d5dbd0d0c5,0x5b3e92d8db9dbfc9,0xb4bdbadb2ddb2ddb,0xb99d2fd1fdb9b2dd,0xdf9360df92edb99d,0x992f2d360dfa9360,0xf99bd2f92d4b2d,0x4fdb63f8db0e9d2f,0xdb8d2fdb8db8db8c,0x99f75f88bc6fd2f8,0xd4b2d81b4b8b898f,0x1d9b1d8d2f9b1b82,0xbd2f4b2d2d4bd2f8,0xf9b9b2d4bd2f9b9,0xf6fb820e86cd2f1,0x2f0e89b9b2824b68,0x17f82c89ba2e8aca,0x2882dcc88c9fac88,0x89b89b3b0e80086d,0x2d8db989891880cf,0x9f9b89b9b84b9b9b,0xf6c288287c7c87cf,0x2e0a6ccc6c2c6c90,0x2829c6c9b6c0206d,0x2820a2e06d082828,0x5072e0accccc2c8,0x5b2e0ad9b9b2c50e,0xceb0eb05b0eb05b0,0x6d1e02dcc9b9bada,0xc4c004c01cfad3e0,0x40b4424b0b0b6004,0x4b11c2f3b2240b0b,0xb7c7c10f889dbdb9,0x614f6fd0e26c26c4,0x9f4b6c6c10f10f4b,0x4b2c4b10f884bac8,0x4b4b85fac4b4b27f,0xf6d2800824b2dcc,0xf10f0af4b4bcb4b1,0xe06d03b010f4b10,0xe03b00b00b03b03b,0xeb0eb05b0705050,0x4b2ad04c04c3e05b,0xccc6c2c6cfd6c26c,0x2fd6ccb6c6d2e0a6,0x6d2e04b24b24b24b,0xd0accccc2c4b24b2,0xc1e0adcbcb2c1e06,0xe06d02dcccbcbada,0xb11f1f610e21211,0xacac4b3e16b110b1,0xcbb75576b6b8484,0x3b0c1b1b2d1b0c,0x338551558332cf3b,0xb90e21216babab6b,0xc0e6b16d6b6bdb9d,0xf40b50f50f0b17c7,0xf02af41af895f83c,0xafdc080c8f8dc0c2,0xad119dbdb92247f3,0x650f0e2121ad7c7c,0xf14b11adad6d602f,0xadb2f6dacac4b173,0x1be9f0cb8f7557ad,0xf03b3b6d0c1b1b2d,0x12adababad3b000a,0x44ad6d2dadbbbb21,0x4eb4eb45b472e44d,0xc0e43b404043b45b,0xe8b1e71e47b44c44,0x70e41e7b0e34d331,0x149e7b1e8b9e7de4,0x4db4db47141553e4,0xb1141447b42b4242,0x140b0e4142110b10,0x2447b4db440b40b1,0x211e29dbdb97b7b2,0xb42e7b7c7c7b24af,0xdb48b1e412e4514f,0xbec0b7b47b43424,0x10b2fbfbec4144fb,0x9dbdb9440b0b4414,0x1e4147b7c7c7b1e2,0xd70b73e7b227b4db,0x79d7741fb4770b79,0x7b10e39d331e8b0e,0xb74575770b45c7b,0xb7eb7eb75b70e40b,0x4c0e73b707073b75,0xb4774477445c74c7,0xe77b47b434348b48,0xb7b5c2e8b5c5e733,0x245c37b7b338b8b7,0xdb6c2c6c90f6c41e,0x3b0e03b022e0adb,0xdb424248c7b7b6c2,0xb03b00b2e040db4,0xcdbdb2c7b47b43b0,0xb7b2c50e05072e0a,0xb05b0eb05b2e08c7,0x1e08cdb7b7b8c8ce,0x6d1e04c04c022e02,0x5b0705050e0400,0x3e05b5b00eb0ebeb,0xcec6c3e47b04c04c,0x41e7b22e01edb2c6,0xe0201edb2e42e05e,0x7b03e7b1e01e7b1,0x9d14755452e4841e,0x7b42b43424db48b4,0x10b10b114170f414,0x24db4db41413e421,0x7b7b22447b47b424,0xd8f211e291edb991,0xb7c7c7b7c57f7b12,0x71441744170f12e7,0xb42424db4db419d1,0xb110b4e16b7b47b6,0xb1120e121dbdb110,0xe121dbdb10e417b7,0x91e17b7b6b1267f0,0xb1121e12911dbdb9,0xbbdb20e17b7be8f6,0xb26bdb7b7b6b6bdb,0xb0b0e46b6b7b7b6,0x1440b2e40b0e40b4,0x74e41447b6e492e4,0x21221edb1e17bae4,0xe7b1e21edb1e7b0e,0xec0b1419e7b1edb1,0x29dbdb9441410bfb,0x52e4847b7c7c7b1e,0xb43424db48b47554,0x42fbfbec41447b42,0x23e7b227b4db0e41,0x1b1b23720e527221,0x545524343b003b0c,0x121226babab23325,0x4ac0e211210b10b2,0x9db90e21226b2242,0x7c7c6b62126b6bdb,0xb4420204cf260401,0x4225cf2640b650f0,0x7c7c6219dbdb9224,0x27720e527226d28c,0xb00203b3b20c1b1b,0x122621228cabab23,0x2128c0e2ac0e267f,0x17ec0b7628c8c60e,0x8b78b9756cf1e50b,0x12b2b72b2b737379,0x30c8b8b1575ec1fb,0xe5453e2b9d319d9d,0xb3ecfb30c8b8b0c1,0x1e52b55a5f5e51e2,0xd40b49e2b8b0c8b3,0xb1e50e44d1e40b44,0xe51e2b0e24d221ed,0xb45b45450b50b0b4,0xb404043b45b4eb4e,0x44e52b44c44c0e43,0xb89e2b1edb9e5ae,0xb50b3e50b1789dec,0xb0ceb8ebec5b8550,0xe2b3bec080ec3b85,0x89d812b2b4c2b4c0,0x9d10c1bb11e59dec,0xc3e53e2b9d4b19d,0xe51e2b8ec8ec8ec8,0xb0ca60df0c1e52b6,0x90f0e36c36c9e2b4,0x90f90f0b90f0b90f,0xec3ec8484fbfbe5f,0xf5757acac6c6c0e3,0x3b0d1b1b0de7fe5,0xe7f50522e7f3b0,0x8b9e7fababe5f525,0xd7fecece5fe5f8b9,0xd0be5f2b2be5fe5f,0x7ec0e5ec7330becf,0xec55055ec0ec05af,0xfec98b8b9001dfec,0x6c36cb0f2b2bece7,0xcecb0fb0ffdfd0e3,0xc6c3ecec3ec4ec4e,0x1b0decb0f0eecac6,0xb00ec03b3bec0d1b,0x1eb0fecababb0f3,0xdf0e03b0e050f03b,0xb50b53b540e0101,0x55b0eb0eb05b03b5,0xf12b04c04c0e00e,0xf2e00c1cc11e5615,0xcc0ca5f2e51e2b50,0xe51e2b1e0d7f00c6,0xe02b03e2b1e00c0b,0x10b8580b0e181811,0x30e1318b8b171175,0x88b8bb77182e72e1,0x76b85c86b9b84b83,0xbeb85b10b751580b,0x11083b3b135b8eb8,0x14c86b13b8201df0,0xb737378b78b7184c,0x6b6b8b3d8b311716,0x3c35c6b36b8b5c8b,0xb1e40b454540b46b,0x45b40b0b44545440,0x404043b45b4eb4eb,0x1447b44c44c0e43b,0x3db8b8bdb71170e4,0xae474e41e7b23212,0x77b737378b78b77b,0xe19e7b8bdb8bdb7b,0x32e018b8b173371,0x31371e1503b0503b,0x2e042e0ac8b8b637,0x708b78b73c5c5c63,0x373b00b03b00b2e0,0xeb05b0eb05b2e037,0x31e03c8b5c8b3c3c,0x50f1e04c04c032e0,0x5b070040e07cf0e0,0x5b5b00eb0ebeb00,0x6150f15c04c04c3e,0xc15c132e01e8b1e7,0x301e8b0e777f775,0x2e72e01e71e5c1e,0x301e8b5c8b1e08b,0x515417714770e51e,0xb7377f71378b78b7,0x550b53e12b2b72b2,0xb130e1318b8b150b,0xb30c8b8b0c5751e2,0xae599553e2b387ff,0xb8b0c8b32e56af2b,0x7470b70b0b0e79e2,0xe792e70e50b2e70b,0x33e742e7470e55c6,0x31e8bfb1fb15c5e7,0xe8b5c2b2b10e39d3,0x2e8b5c2b2b5c1e31,0x2b2b338b8b2b2b5c,0x1b0e34884e7f35c3,0x37373b003b0d1b,0xc333cabab3223007,0xfb90f0b2c0b32c36,0xc35757ac1e32c0e3,0xc32c33c3c8b98b93,0x134b0702c2b2b3c2,0x330b2cfd0b773030,0xc98b8b97730e52c7,0x4b4ec33c2b2b2c32,0x3b3b30d1b1b0e343,0xc333cabab33b0030,0xc0e32c3387f32c36,0xb4e92c30e3c0e3a,0x1e5b1e9eb90b9eb9,0xe5b8db8db0e5b7e9,0x7fc8db8db8db8db3,0xbeb5b0b5b785fc58,0xfc083bfc0b5beb5,0x84cfc4c800ffc3b8,0xdcd0ca0c0d1e5bfc,0x5da0dfc6e5b0c5d5,0x4eb4eb40b400fa5d,0x5b745450e40e5b0b,0xb40b5beb5beb5b0b,0x4c44c0e43b404043,0x1e5b1e90e49447b4,0x5e43e5b1e47e95b9,0xb6e5b1e7b1e21e5b,0x70b7eb7eb70b74e7,0x5b0b1e5b40e70c74,0x7073b70b5beb5beb,0x95c74c74c0e73b70,0x77e91e5b0e79771e,0xe5b1e5c1e31e5b1e,0xb5c2e38b6e5b5e73,0x5bfc8bfc5b45b8b8,0x574dbdb0e48b5b8b,0x2b2b0c30c638b175,0xb0e8b18b0bbb0bcd,0xbeb5b8b8bdb8b3db,0xd1d8b1b8b3d1b5be,0xdcd8b0c0e8bdbcd1,0x78b7fcfc8b5b5b7c,0x8b0b8bbb0b5b5b8b,0xd1b5bebeb5b8b8b1,0xb8bcd1d1d8b1b8b3,0xc2c38b1755748848,0xb18b0ccd2b2b0c30,0xc8bdb8b8b3dbb0e8,0xbcdcd8b0c0c8b8b0,0x32230b30b8cf34d0,0xb391b1b93323e313,0x343b3b30030033b3,0xcabab3a630040034,0x71e324243221e323,0xc8bacf60c3663575,0x6363133c3c8b68b0,0x1e121f4b162b2b3c,0x233ed3113110b10b,0x84fb8affbed0e323,0x1f8f62e1226b6b84,0x99116b577f675157,0x13b3b191b1b11b,0x1505aa13b3b1001,0xbab1abbcf6b15150,0xc8b0cbb0c1ebb1a,0x6b116b6bc3fb3f8b,0x29af120b6b2b2b2e,0x291b1b912330b0b2,0x53b3b20020023b3b,0xabab2a6250500252,0x3232130e231f216b,0x26b224241e23220e,0xc60c26625757211,0x2126b6bdb68b0c8b,0xb39d0b62b2b6b626,0x3b3b391b1b933130,0x37373b3b3003003,0xb3cabab3a2c30070,0xb3324e310e39d4b4,0x3397f0e3848432cf,0x33c357375657309f,0xc8baaf2c0c32c2c,0x32c3133c3c8b2c8b,0x41ffb22c2b2b3c2c,0xb2c6c90f6c290f6c,0xb1e00b00e3b1e1,0xb2fb21eabb5f090f,0xab0e3b3e0401e1bf,0x12e0baf2e01e1b1e,0xe1babae1b01b1eab,0xb0e00b0e00b00b01,0x1e019ffd000b0bea,0xf0e010e00e3b0b0b,0xb0b4e00b05e1bcc,0xc2fd6cc0ffd25eab,0xb0e3b1e1b2c6cfd6,0xe01e1b2c28af21ea,0x1e1b1eab0411df3,0xe1b01b1eab1e0dcf,0xb40b43eab1e1bab2,0xe4a443b440b43b43,0x20a021edbaececa2,0x454551e40e01e7b2,0xeb4eb45b4611df74,0x40b00b0b403b45b4,0xe47b44c44c0e43b4,0x221edb3e40e0406,0xbdb00db1e7b2ecf0,0x83b60b87b07b05e7,0x765856780e00b23b,0x3b85b6eb8eb65b8,0xc6a83ba20b00b0ba,0xfba28a82f5f64c84,0xa20a02afbafbafba,0x282828282a9b9bfb,0xa828280411df0e0a,0xf5f9b9bf5f20021e,0xa2aa9b9baca2002,0x1130e1f1f11f5f02,0xb1e00b00e3b1e1b3,0x30e131eabcaf0100,0x2e0fcf2e01e1b97f,0x701e1b1eaba11df,0xe1b01b1eab0e3b3e,0xe00b00b01e1baba,0xf000b0beab0e00b,0xdf0e00b1e0b11df5,0xb0e3bd11df0e0c11,0xb0b51e0500b05e1,0x650f102f50f15eab,0x1eab0e3b1e1b3113,0xf01e1b09f31f8f13,0xe01e1b1eab1e0ec,0xdf01b1b1eab05005,0xeab1e1bab3e1be11,0xb70b73b70b7a1a13,0x30a031e8b0e7a773,0x7f11df7475c15c13,0x3dcf00331e8b3e74,0xeb7eb75b70e01e5c,0x70b00b0b703b75b7,0xe75c74c74c0e73b7,0xb008b8b3e70e0702,0x5c030331e8b5c0e8,0xe1b05e1b4e952f99,0xe1b1e92c6bb61e94,0x6a2e0a01b1b01b00,0xb00e1b1e959fbcbc,0xc2c0c2e0a01b1b01,0xe1b01b00e1bbbbcb,0x1b01b1b59f2e9eb2,0x5d0e0a000e1b00e,0xe1b91b1b1e5b5e90,0x5baaf0c0cacf1e90,0x59f5d5d59f1e1b1e,0xd1be11df1e1b1e5b,0x1b59f8e5b0c5d5dc,0x21df4d4d0b359f2e,0x4d30b4d0b1121df0,0xd1311324d112f4d2,0x1126b13c10e3bb13,0xd1b31b3d939da7f3,0x3cf7f3a60306a393,0x21daf1f7f3cab3ab,0x26262bb23d2a7f31,0x313131313138c23c,0xb521df3d66eafbb1,0x60ef7f3d3c3cf7fb,0x191fc1f0e1f7f63c,0xe1ed5e10b0e10b8e,0xbbfbbb19d3e1daf2,0xfb721dffb621dffb,0xf8e16bfb6bfb6b6b,0x1b1993e16b11821d,0x921dfa11911b1b11,0xf6b1e1a21df01101,0xb11abab11ab1b21d,0x10b29e6bc21df2eb,0x20b0b0e12d21df0e,0x911b21b1920e14d1,0xab2ab112a1020112,0x121122f62f1126b1,0x21df1e121e10e26e,0xb6b26262bb2bb21e,0xb66bbbb9e16b6b26,0x6b66b65e6bf21dfb,0xe10b19d39dfb0b3,0xd1b31b3d934da7f3,0xd3f3a2c0302ca393,0xffb1d3f3cab3ab3c,0x19d319d13fb9d113,0xf36b13c10e3bb13d,0xdfbbb1e21df0e1a7,0xfb9cfb2cfbfaffb3,0x9f30bf131313fb3c,0xdfbbd3f131d3f312,0x3fbb39f3d2c2c331,0x3c2c0ed3f3d3c3cd,0xba3ba3ba0b2d3f2c,0x16f72faa23b20ba0,0x20e01ea0e26ea2aa,0x1dfaa12531df10ea,0xa1b21ba92731df63,0x2bfaab2abaa2aa69,0xf0a2a2faf2621df2,0x3ea8c28c2a60e03b,0xc8cb31dfaa31df00,0xaac0ea00aac31df8,0x80ffb6d31df0a03e,0xc2c6c90f6c690f6c,0xf090f006d0a6ccc6,0xfb6fb69c6ccb6cb5,0x60a3e03bf0fb6fb6,0x2e0accccc2cfb6cb,0xfcbcb2c12e0e31df,0xe01b09094e0f31d,0xcbcb041dfac1b01b,0x241df1e0141dfcc,0xab0441df341df3e,0xa0019ffd1e0abab0,0xb1e0541df0e010e0,0xab3e099001b01b1,0x6c23ffd2641df0ab,0xccc6c2c6cfd6c2fd,0xdf2fd6ccb6c020a6,0xf2e0ac2cc22c2721,0xccccc2c8c2cb204b,0xcbcb2c1e0841df0a,0xba41dfac3e0941df,0xc41df0b41dfcccbc,0xafb3b60b0bafb1e0,0xb16afb0e00b63b3b,0xfb1b69fbd41df61f,0xbfbab6afbaa6961b,0xb82f24fafb6f5f6a,0xafbafbafbafba6af,0xb6fb6fb6afbafb1e,0xfb604bf0e0a6fb6f,0x9c9cf5fa002eafb6,0x3eaac0ea00aaf5f,0xb3aa164fa1f5f0a,0x1a31a133b30b13ba,0x1dfaa3a1a10e3a1a,0xea3113a3f41dfae4,0x3c051dfa841df003,0x31ba930e0151df3c,0xaab3abaa30e19a1b,0x110e0101313251df,0xea00351df0ea1313,0x11451df0a03eaac1,0x1caf0100108e174f,0xdf2e0ac6cc60bf6e,0xb6cb6651df2e0551,0xe01e1013e0101e16,0xb1b01b0e01b09094,0x6b1e06bcccbcb6b6,0xb00ab0751df6b3e0,0xaba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w53,w4,w6,w5,w27,w51,w72],[w176,w4,w6,w5,w27,w51,w72],[w4,w6,w5,w54,w51,w72],[w56,w4,w6,w5,w51,w72],[w196,w4,w16,w6,w5,w27,w72],[w196,w4,w6,w5,w10,w27,w72],[w19,w196,w4,w6,w5,w27,w72],[w20,w196,w4,w6,w5,w27,w72],[w4,w16,w6,w9,w5,w27,w58,w72],[w4,w6,w9,w5,w27,w58,w72],[w20,w4,w16,w6,w27,w58,w72],[w4,w6,w5,w27,w58,w217,w72],[w218,w4,w6,w5,w27,w58,w72],[w4,w16,w6,w10,w27,w58,w72],[w28,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w10,w27,w58,w174,w72],[w148,w4,w6,w5,w10,w27,w58,w72],[w121,w4,w6,w10,w27,w58,w72],[w4,w6,w5,w48,w58,w72],[w177,w4,w6,w5,w27,w58,w72],[w177,w4,w6,w5,w27,w72],[w4,w6,w5,w70,w27,w58],[w4,w169,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w219,w72],[w19,w20,w4,w6,w27,w58,w72],[w20,w4,w62,w6,w5,w27,w58,w72],[w4,w62,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w220,w72],[w221,w4,w6,w5,w27,w58,w72],[w20,w4,w222,w6,w5,w27,w58,w72],[w20,w223,w4,w6,w5,w27,w58,w72],[w20,w4,w6,w5,w27,w58,w174,w72],[w148,w20,w4,w6,w5,w27,w58,w72],[w20,w4,w6,w27,w58,w175,w72],[w121,w20,w4,w6,w27,w58,w72],[w224,w4,w6,w5,w27,w58,w72],[w4,w225,w6,w5,w27,w58,w72],[w187,w4,w6,w5,w27,w58,w72],[w148,w4,w6,w5,w27,w174,w72],[w4,w6,w188,w5,w27,w58,w72],[w148,w4,w173,w6,w5,w27,w58,w72],[w4,w173,w6,w5,w27,w58,w72],[w148,w4,w6,w5,w226,w27,w58,w72],[w148,w4,w6,w183,w5,w27,w58,w72],[w4,w6,w183,w5,w27,w58,w72],[w148,w121,w4,w6,w5,w27,w72],[w4,w6,w5,w227,w27,w58,w72],[w228,w4,w6,w5,w27,w58,w72],[w4,w6,w229,w5,w27,w58,w72],[w4,w230,w6,w5,w27,w58,w72],[w189,w4,w6,w5,w27,w58,w72],[w4,w190,w6,w5,w27,w58,w72],[w191,w4,w6,w5,w27,w58,w72],[w121,w4,w164,w6,w5,w27,w58,w72],[w4,w164,w6,w5,w27,w58,w72],[w121,w4,w6,w125,w5,w27,w58,w72],[w4,w6,w125,w5,w27,w58,w72],[w121,w4,w83,w6,w5,w27,w58,w72],[w4,w83,w6,w5,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 261) (nx := stop_x_7) (decHints stop_P 4472 [0x1df0e0b11df50f00,0x1e0a00951df0e085,0xab3e099001b01b1b,0x84f50f1a51df0ab0,0x30a1cc13113650f1,0x31821df136b1cb10,0xa31df0ac6cc629f,0x1313b51df6cb61e,0x51df0bb01313012e,0xccbcbd51dfac2e0c,0x11e0f51df0e51dfc,0xdf0e10b13b13b10b,0x910e0161df0e1061,0xab0e1a11911b11b1,0x1ace194f116b1ab1,0x3e11e6ba002ea5e,0x6b0ea00aa1e1010e,0x6e926f996b0a03ea,0xdfbbbbeaf1e92e1b,0xc261dfa00a1e9331,0x51dfa1e9361df1c1,0x1c461dfac51df003,0x561df2e90e1bbb1c,0x1b761df0a0661dfa,0x6f7bf908f2e1b9be,0x7bf97bf97bf7bf93,0x521df00f9bc90e1b,0xa39ff21dfc21df,0xfa00a08fbcbc08fa,0xbc008fa08fbcbc08,0x3b0e33b34d3308f0,0xb34d30b33c01fe3,0xc13d13d11e31e233,0xb31b391e32333c13,0x233c3ab3ab0e3931,0xed13e3c5e35e22e3,0x13b3ed3313323231,0x861df1ed13b3113b,0x6b3c33c6b33d33d3,0x10b1130e13120e12,0x22e3223237e10b0e,0x26b4b24b6b24b24b,0x991e1316b313130e,0xf6b11911b1b111b1,0xb11abab11ab1961d,0xe23b36b6b3c3c6b6,0xe30b0e2120b23b31,0xe2921b21b2921220,0x23231226b2ab2ab0,0x1226b232232322e3,0x2322335e131130e2,0x6b131313136b6e23,0x2e33b36b6b3c3c6b,0x1330b0e39d30b33b,0xb0e3931b31b391e3,0x1fe39d333c3ab3a,0xd10e39d33214b23c,0x2322e33c13c13d13,0x3c6e34b24b24b24b,0xd8b8b774e410e44e,0x1447b7b33021df34,0x48b48b45bf740b14,0x47445457b47b4343,0x2b7b1e31e8b75574,0x772e414d442e7b2b,0x4d4d3bb1e8b17711,0xd14d34d1121df8cf,0xb4d54e3f6b7b7b4,0x7141b61df140b154,0x7b43424db48b45bf,0xbbb770b10b1777b4,0x3b35bbbeb8beb8b5,0xf3b30d61df0c61df,0xe3f4c7b4c7be3fe3,0x7b737378b78b7e3f,0xbe3f61f8b3d8b317,0x7b7be3f3e3f8b7b7,0xe54c0e51e7e3f3c,0x31e8b4e45bf449e7,0x57b2b2b7b0e3a7f3,0x8b9e47b5e433e40e,0x2b1e7b2b2b7b7b1e,0x6c733742247b7b2b,0xe00b032e03d8b8b,0x42343c7b7b6c300b,0xb052e040db48b437,0x78b77b47b43b0503,0x3b0e03b072e0708b,0xeb05b08b2e0377b7,0x8b7b7b3c3ceb05b0,0x4c04c032e031e03c,0xb0e0e61df00b0e0,0xeb0eb05b0700400,0x1e47b04c04c3e05b,0x41e7b32e01e8b1e7,0xe71e01e71e41e07e,0x441e07b03e7b1e01,0xe50e453f2e4b61df,0x32daf23db8b8bdb1,0x4f61df541e51e2b2,0x48b445452b5e423e,0xbdb00fe52b2e435e,0x10b10e59e2b8bdb8,0xb10b2e50b50b170e,0x3b3b115b1eb1eb15,0xe2b3b1a21df01101,0x66f112b2b4c2b4c0,0x1e51e2b7e13e50e1,0xffb480df0cbbfb0c,0x52b6e53e2bfb071d,0x289e2bbb0cbb0c1e,0x8822fbfb886cfbfb,0xe84ed3421e84342,0x9b58575287224482,0xb1b81b171df0d89b,0x3b83b00803b3b881,0x9b83b3b50075053b,0x8b8828abab8ab6bf,0x482b2b29b2449b9b,0x4334755452e4144b,0x44b7b42b484db48b,0x71df6cec6c87fec,0x31e4db3430e428af,0xb7b49f2ec22447b4,0x1bdb1b471dfdbec7,0x3b00ec03b3b2db1b,0xbab7bab571df7bec,0x7f7671dfdc72e7ba,0xb78b752542764717,0xb22b2b72b2b70e58,0xb8b11e567f2173f4,0x1e2bed31f8f630c8,0xf22ed30c8b8b2575,0xe53b3b5e53e2b349,0xb0c0c8b0c33e53b1,0x1e5b92e53e99e2b8,0xd1e5b1e51e2b3e9,0x1e2b0d471df171df,0xf00b04e2b6e5b9e5,0xed03b00b0e0771d,0x5b03b2e53b53b0e,0x4c0e00e55b0eb0eb,0xc11e5214b22b04c0,0x51e2bed2e0100c1c,0xed2e0ed00c24b21e,0xbed2e00c0de51e2b,0xdf0e02b0e02b03e2,0x1a21df0971df871,0x9cf01e5ed0a71df,0xb4f12b2b02b2b00c,0xe2b0c1bb11e5d8f1,0x2b0c9cf9cf0c1e51,0x83f76f13e2b5e51e,0xe2b6af2e5e8f57f1,0xb21dfbcf10c1bb11,0x1e2b1e5961df42f1,0x6bf42f0c7af7af0c,0xc9e2b9e542f571df,0x11440e542f0c7af0,0x120c1dbdb113e544,0xe2b1211d21df9af1,0xe50b5440b10b1443,0xb1ebdbebdb5b10b2,0xc0e2b3b201013b25,0x71df2e52b2b4c2b4,0x2b2b42424db4db4b,0xbdb0cdb29e52b2b4,0xcdbdb11e542249e2,0xb200b0e00b022e00,0x40db4db422e51e2,0xb42b43b0e03b042e,0x203e53b0e53b8e52,0x2beb05b0eb05b2e0,0x4c02b2e02b00e53e,0x61dfc71df55004c0,0x23e542e5b71df55f,0x8b70e517ec72b5e5,0x1e42b72b737378b7,0x2e21df23db8b8bdb,0xbdb8bdb9e41e2b23,0x1170b1713e79e2b8,0x75c737378b78b0e7,0xc3fb0e7ec788775c,0x4470e5ec745545c5,0x75c2b2b5c1e31e8b,0x5c38b5c5c7737ec7,0x77ec9d1d4ffb10e7,0x9d9d3bb8b8b17711,0x1f3f6b15c9d19d31,0xb1770bec5ec510b,0xb8beb8b5bfb470b1,0xb30fb0ec3b35bece,0xec4c5c4c5cf3ffb3,0xfb8b8bec71e17f3f,0xb7fb5c5cec3ecfb3,0xf171f3f737378b78,0xbf3f61f8b3d8b3f3,0xc35cf3f3f3f8b5c8,0x6c733726c4b2f3f3,0xe00b032e03d8b8b,0x73373c5c5c6c300b,0x503b032e04b8b8b2,0xb78b74b25c2503b0,0x73b0e03b072e0708,0xb05b0eb05b2e0373,0x1e03c8b5c8b3c3ce,0xb0e04c04c032e03,0xed000b0e0d71df0,0xe05b0eb0eb05b070,0x1e728825c04c04c3,0xb1e71e5c32e01e8b,0xe782821e03088b88,0x8b5c8b1e01e71e01,0x48b98bec91e0301e,0x8eb5b5b80e48bc3f,0xd7b1b8b21b5bebeb,0xb0c4bb41bb47b1d1,0x847550e42bb8b0c8,0xe48b47b42b43424,0x73e7b8b28b8b448b,0xb5ebeb7ebeb55b5b,0xeb85b448898fb955,0xd81b84b1b5b5b80e,0x58788db8db89b1d1,0x2b8db8db8447780e,0x44bfb8b0cdb8db2b,0xc8b8b0c8b4848b48,0x86c8fb89b9b8b0c0,0xe083b0d1b1b8448,0x75053b3b73b3b8,0xb3fb9babab83b3b5,0xe8434348428823f,0x8829b35857578733,0x2b2b29b3449b9b8b,0x5452e4144b4ed348,0x7b42b484db48b475,0x1b1bdb0e436c3ec3,0xb7b3b00803b3b8db,0x2e43432c3ec7baba,0x37373e7be71df2e3,0xb3733b78b78b70e5,0x1214b22b72b75353,0xe50e397f330c8b8b,0x1e30c8b8b21e2b32,0x58b38b31e2b1e545,0x2b53e2b5753e2b1e,0x73b7473b73b771e5,0xe742e741e7f71df7,0x70e51e75c2e70e51,0xb4b21e73b2e73b2e,0x5c0e309f331e8b24,0x1df1e31e8b5c2b2b,0x5c4e8b5c2b2b23e7,0xc32b2b338b8b2b2b,0x57eb40b0e7970b75,0xbeb5beb3e5beb457,0xe73b707073b75b5,0x797749945c74c74c,0xb7447447e91e5b0e,0xe5b7b47b434341e5,0x38b6e5b5c5e73773,0xb7970b75c37b7b3,0x77e91e5b1e71e977,0xbeb3e5b57eb7eb75,0xb707073b75b5beb5,0xdb775c74c74c0e73,0xb5edb5b8b1e5b0e7,0xc2e38b6e5b5e73e5,0xb23b23b20b20e05,0xb2eb25b272525272,0x2020e03b3b225b2e,0x3e28c24c24c0e23b,0xa6ca6c90f6c90f6c,0xc6c2200b5f090f02,0xaac3e2007e28c6c8,0xc20021e8c2002aca,0x8c020228ca8ca8c8,0xe00e3b0e0081df00,0x43eab4c0e3b1e1b1,0xe01e1b2c6cec6c1e,0xe3b1e1b1e41eab22,0xab1e0201e1b1eab0,0x3eab1e1bab2e1b1e,0x70b7181df70b71e2,0x5c330baf031e8b3e,0x72773b7573b7571e,0x1e23200331e8b0e,0xb75b7eb7eb75b70e,0x74c74c0e73b71e03,0xb008b2e71e02e75c,0x5c030331e8b5c8b8,0x4b0400b6c06c3e0,0x81df00db0db04b,0xb7b21e044007b07b,0xbdb36cec33b443b7,0xb3b3b21e03bdb1b1,0xe7b0204007babab7,0xfd6c446c4b441e00,0xfd02adbdb6cfd6c,0x7b7bfd6c6d20019f,0x40b6c0b4b3b4adfd,0x6c74b56c54b76c3b,0xb25b4bebdbebdb5b,0xb3b6d20e0281df03,0xd4b4c7b4c7bad6c3,0xf04db4db44b44b4a,0xac7b47b46d20081d,0x381df006d2acdbdb,0x1fdb002ad7b7bad2,0xb06d22ddb7b7badd,0x551e040104b0ad07,0x2b0e0db0db07303,0x202c6cec6c2cec7b,0x20e040043b43b44,0xb2db1b1bdb7b7b1e,0x7babab7b3b1e03b3,0xe0530404b04b001e,0x7b0e0db08b1e030,0x43b303ec36cec37b,0xb1bdb0e04000e43b,0xb7b3b1e03b3b3db1,0xb402e7b1e037baba,0xb7481df70b744b4,0xf031e8b0e75af1e7,0x3b45c7b7b5c330cc,0x8b4744744573b457,0xe07b47b430048b4,0x3b75b7eb7eb75b7,0x5c74c74c0e73b71e,0xb008b5c3e71e02e7,0x338b8b7b7b5c8b8,0xf1e050550e05c07b,0x50e00e3b0e0381d,0x1df003eab3e1b005,0xe3b1e0681df3e058,0x26cb2f23eab1e1b0,0xc31eab1e1b36cec3,0xb1e1be71df3249fe,0xbab1b1eab1e1b1ea,0x90b9970e973e91e1,0x8777e91e5b990b0e,0xb5b5bc3f5e5b77db,0x8bfdb8b3fdbb3f8d,0xbeb758eb78bf8db8,0x5c75c737371e5b5d,0xbc3f5beb5b555b5b,0xb3b804b083b355be,0xb8bf84c5c4c88bf9,0x20f35cb3f3c3f6e5,0xe5b0b0e4940b48bf,0x5b55beb45454eb40,0x4043b455beb5beb,0x447b44c44c0e43b4,0x47e91e5b79970e49,0xb7b5e42443e5b72e,0xe5b7b77b737371e5,0x90b0e90b2e94e7b6,0x1e2b3e91e5b92e59,0xe2b8db8db3e5b6e5,0xb0e5b55eb5eb0e51,0xb083b8b5b5beb5be,0xb4c2b4c0e2b3b808,0xb44e2b6e5b9e52b2,0x1e5b1e53e40b4940,0x5eb5eb3e51e2b3e9,0x45b5beb5beb0e5b5,0xc44c0e43b404043b,0xe55e43e5b3e52b44,0x13430e54e2b6e5bb,0xb53b53b50b540e3,0x3b335b3eb3eb35b3,0x4c0e2b3b3030e03b,0xe13e51e12b2b4c2b,0x1e2b3300caf01031,0x2b30030caa0c32e5,0x2b05e2b3003be51e,0x40b4781df40b42b0,0x30fcf031edb1e53e,0x53b53b3b4e51e2b3,0xb45b4eb4eb45b454,0x44c44c0e43b41e03,0xe52e41e03e45e52b,0xb02b05e2bdb00dbb,0x50b338881df30b82,0x8eb35b8553b53b3e,0x2b3b31e03b85b3eb,0x28822b2b4c2b4c0e,0xa11df030c13d11e5,0x382823e51e2b330,0x2b30039e51e2b81e,0xb1013e02b02b05e,0x8b08b070dc0dc0,0xc31e077005c05c01,0xb3b553b26cdc25c5,0x3b30e503b8b1b1b8,0xe037dc5cabab5c3b,0xf11e038b5c08b070,0xb8b177117750f150,0x300b11df050f03a8,0xc60f6b15c50f150f,0xdc981df6cc8fdc46,0xb6c3b70b10b13b74,0x3b35bdceb8beb8b5,0xf6c3b3b50f350510,0x760fdc4c5c4c5c60,0xbacf71df71671df1,0x581df00d7f3ac8b8,0xb78b760f5c5c60f3,0xbb317171301078,0x8b5c8b60f61f8bbb,0xdc060f030d7f360f,0x8b07042023e0dc0,0xc163cf5c05c0e08b,0x1e030e767003061d,0xb3b3b70e563b5c5c,0x55053b3b38b1b1b8,0x8b07005cabab5c3b,0xcf2895f82038b5c0,0x81df60b8c8f80b65,0xb3f8b8bfb7dcdc7a,0xc5cfbed30c11df03,0x8b827728770e09c5,0xf280681df0e0ed38,0x752583b769f82869,0x35b8eb8beb85b63b,0xb855a71df0503bed,0x69f84c5c4c869f63,0x5c75c730078b78b7,0xb5c8b69f61f8b003,0xdc069f030ed3b3f8,0x71e020e0ed20dc0,0xdf25c07b0e08b08b,0x23b003021af21b81,0x8b1b1b8b3b3b70e5,0xabab23b55053b3b3,0x5c21e030e7275c,0xf40b4038b5c08b07,0xe42af1e40b4c81d,0x3db8b8bdb7dcdc7,0x40e01e7b230d11df,0x5b43b3b44545443b,0x50503b45b4eb4eb4,0xe47b44c44c0e43b4,0x8b77b3e41e02e474,0xdb7b77b730078b7,0x7b07b05e7b8b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 139 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w4,w6,w1,w5,w27,w58,w72],[w2,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w3,w27,w58,w72],[w0,w4,w6,w5,w27,w58,w72],[w216,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w51,w72],[w4,w6,w5,w27,w51,w72],[w196,w4,w6,w5,w27,w72],[w4,w16,w6,w5,w27,w58,w72],[w4,w6,w5,w10,w27,w58,w72],[w19,w4,w6,w5,w27,w58,w72],[w20,w4,w6,w5,w27,w58,w72],[w4,w222,w6,w5,w27,w58,w72],[w223,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w174,w72],[w148,w4,w6,w5,w27,w58,w72],[w4,w6,w231,w5,w27,w58,w72],[w64,w4,w6,w5,w27,w58,w72],[w4,w6,w5,w27,w58,w175,w72],[w121,w4,w6,w5,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 139) (nx := stop_x_8) (decHints stop_P 1582 [0xb70f0b0b70f3e0b,0xbf0f6e0b11fe0f8e,0xfc0f41f31f21f0e0,0xf6d992d2d9971fe1,0xc7cf0ff0f6d80f81,0x2ff1f14ff0ff0f7,0xb91f9c1f12f552f5,0xbeb22f2deb2d62f5,0x6f72f13f3b6d5b9e,0x7cf0ff0f3b6d23f1,0xd2d9f0ff0f4c7c4c,0xcf0f6d82f24f6d92,0xf0f96d92d9f0f7c7,0x7cf0f6df0f2d7c7c,0x1e0b70f0bf0fad7c,0x43f28f54534f33f4,0x3b45b9eb4ebdb5b4,0xce2f43b292f444f2,0xf0e0be2f7b4c44c7,0x464f54f403fe0b70,0x424994db9484f74f,0xdb9e2f7b47ce2f42,0x7ce2f226f94f29db,0xce2f9db9db9e2f7c,0x7c7ce2f2e2fdb7c7,0xb50b0b57e0be2f8c,0x553f536f2e52bce0,0xb60dfb60df946f2e,0xe2bd7f66f56fd7f9,0xb2e52b6e5950e0b1,0xf0e53b0e5eb5eb55,0x554c54c52b53b538,0x9e2bb60df9b60df9,0x1f7b4f133f70b50b,0xeb8b5b70e0b76f1c,0x3f748f33b75b9eb7,0x14c74c2bf2f73b36,0x3f57ee0b54e0bf2f,0xc4f398b8b983f757,0x97f2f2b2bf2f3a2f,0xf575f2f757579575,0x2b2bf2f98b98b9f2,0xf3c2b2bf2f3f2f8b,0xe5b89f0e5b0eebf2,0x8f5b55b50e5bd4f0,0xb1b5b3b5beb0beb6,0xb4c5b4c0e5b3b0e5,0xb2eeb0beb5e0b1d5,0xeeb93f0c0c86f7e0,0xe1b1eeb1e1d1e1b1,0xb1eeb5b2eeb1e1d1,0x8e0be0f0b0b1d2e1,0x2f1e0b4e3b0b1e3b,0x3b1e1bf4f96fe4fb,0xfa3b3bc2f3ba6f0e,0xab15fa92f072f005,0xf3b25f0e3b1e1b1e,0x63f050b6fa3b3ba3,0x1b3b1b0e3b1eab5a,0x1b35fc6f5b1b3b3b,0x1beb1beb1b5b1beb,0xe3b0b3b3b1e1bab,0x4cab4c1eab0e3bab,0xb8e0b11f0b0babab,0x55fd6f45f1e0b0e3,0xf75fe6f91b1b965f,0x903fabab03f88f78,0x8f99f07ff6f91b1b,0xb17f903fabab03f9,0xbab1b03f927f1b91,0x3f03fabab0e03f1,0xde0babee3b0b3b3b,0x1e1bb9fa9fa8f37f,0xab1b1eab1e1b1eab,0xdc9f0e0df0b41e1b,0x5744d21f433f40b4,0xfb2f386f8b8b4d75,0x4f2b2b4d37f34d45,0x8b5b4a1f85f70e50,0xdf33b45b8beb4eb,0xc2b04f43b3d9f43e,0xe5b8f504f7b4c44,0xb43424db48b485f7,0x5757575757577b42,0xb2b04f61f8b3d8b3,0x3c2b2b04f304f8b2,0x4f54f141f31f104f,0x50b0e50b573f2e56,0xfe4f10c1bb16e0df,0xb8f51e2ba8fed1d6,0xcc3fc3f0c5a1f3e5,0x53e2bedfbfebfed0,0xcf5b3e52b55e9f8e,0xb3b1e5ebeb55eb50,0xb553b51cff9f1e53,0xc554c4c554c50af2,0x50b59e2bed0cc3f0,0x3e504f550b0e52cf,0x53cf53b55b5eb5eb,0x42b54c54c0e53b0e,0xb11e574f41e1fc0f,0x9f2155f96f20cdbd,0x4db4595f2e51e2ba,0x2b2b42b2b42424db,0xb79e2bdb0cdb29e5,0x50b9dc1f72af1af0,0xeb8b5b704f85f70e,0xf7c8f33b75b8beb7,0x4c74c2ba1f73b33a,0x784f9d71f9da1f5c,0xf8b8b9d83f7536f5,0xdb9f39d65ff4f393,0xf0e585f7a1f2b2b9,0x8f34af8b8b47f595,0x7a1f2b2ba1f357fd,0x1f75e8f767f57575,0x1f8b3d8b3a1f575a,0x1f3a1f8b2b2ba1f6,0x5b0b5ba1f3c2b2ba,0xe940e945b5b0b5b9,0x1b91b1b1eeb5beb2,0xb50e5b0eeb1e1d0e,0xb5beb5beb4cf5b55,0xc0e5b3b0e5b1b5b3,0x47f40c41d5b4c5b4,0xeb1e1d1e1b5b3eeb,0xeb1e1d1e1b1eeb5b,0x5b1d2e1b1eeb5b2e,0xb0eeb0b0e5b95b0b,0x5beb5cf5b55b50e5,0x3b0e5b1b5b3b5beb,0xe91d5b4c5b4c0e5b,0x1d0e1b91b1b1eeb7,0xb5beb4afdb0cdb1e,0xb1eeb1e1d1e1b2ee,0xeeb5b2eeb1e1d1e1,0xf290f81f21d2e1b1,0xb1e1bc4f90f56f90,0x2f00b20e3ba6f3b3,0xebf21eab6cf20b07,0xba5f1e3b1e1bd8f2,0x21e3b1e1b1eab2e3,0xb1eab523af0505af,0xb5b1beb1b5b1b1e3,0xf3b3b1e1bab1beb1,0x4cab4c1eab2e3ba5,0x1df001df0b0abab,0x9f00e3b0bfd92f01,0xb77f7cf505201dfd,0xb5b1beb1beb1b5b1,0x4cab4c0eab3ba5f3,0x66ffd4fd80f4abab,0xc2f3b3b1e1ba2ffd,0x57f4fbf41eab0e3b,0xb0e3ba5f0e3b1e1b,0x3b87f1e3b1e1b1ea,0x1e1bab1b1e3b1eab,0x95b0b5b1e9ab2e3b,0xeb9759575b5b0b5b,0xb1e1d0e1b91b1b1e,0x75b5b8cf5b6af0e5,0xd1e1b1eeb5beb755,0x5b3b5beb51eeb1e1,0x5b4c0e5b3b0e5b1b,0x1b51b53eeb1d5b4c,0xeeb5b2eeb51d51d5,0xb0e5950b51d2e1b1,0xeeb8af0e5acf0e50,0x53b0e51b53b5eb51,0x2e51e91d54c54c0e,0x1d0e1b91b1b1eeb9,0xe1d1e1b1eeb1e51e,0xb2eeb5e52eeb5eb1,0x124f11d2e1b1eeb5,0x5f3b3b1e1b1e594f,0x8f50b0e50b50e3b2,0xb1e1b67f2e51eabf,0xeab9af2e5bcf51e3,0x1e52e3b51e3b1e51,0xbeb0e5eb55b51e3b,0x2e3b53b3b1e1bab1,0xb0554c54c5ab5ab,0xb50f63f009f97f,0xbaf3af0b5faafd9f,0xbeb1b5b1b0e3b19f,0xeab3b53b5b1beb1,0x82f50fabab4cab4c,0x3b1e1b755726f50f,0xf571eab0e3ba3f3b,0xf1e3b1e1be8f75e9,0x3b51b51b1eab3b87,0xe3b5ab5ab0e3b50e,0xe3b1e1bab1b3b1b1,0xab2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w27,w58,w72]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 50 [0xb11f0be0f0b70f0b,0xf3b31febeb0b21f0,0x1e4ce1f3b0bc0f41,0xbf1f14f80f81f71f,0x3b12f52f3b02febe,0x3b91febebc1f1e4c,0xeb3b1e4c3b22f62f,0x9e4c3b1b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xfd11e94101010101
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.not, [6]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 38) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129507__k13

theorem PEqualNP.Outside.V_meta_129507__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18235612831598838017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18235612831598838017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129507__k13.upper, PEqualNP.Outside.V_meta_129507__k13.lower⟩
