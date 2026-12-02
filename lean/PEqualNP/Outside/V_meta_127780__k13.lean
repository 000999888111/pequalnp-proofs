import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127780__k13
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
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xffffff00ffffff00
def w6 : Nat := 0xaaaa0000aaaa
def w7 : Nat := 0xcc00cc00cc00cc00
def w8 : Nat := 0xcccccc00cccccc00
def w9 : Nat := 0xffffaaaaffffaaaa
def w10 : Nat := 0xcc00cc00cc00cc
def w11 : Nat := 0xff000000ff00
def w12 : Nat := 0x3030303030303030
def w13 : Nat := 0xf000f000f000f0
def w14 : Nat := 0x3333330033333300
def w15 : Nat := 0xff000000ff0000
def w16 : Nat := 0x30f030f030f030f0
def w17 : Nat := 0xf0f00000f0f00000
def w18 : Nat := 0x3333000033330000
def w19 : Nat := 0x303030f0303030f0
def w20 : Nat := 0xff33ff00ff33ff00
def w21 : Nat := 0xf0f00000f0f0
def w22 : Nat := 0xcccc0000cccc0000
def w23 : Nat := 0xffffcc00ffffcc00
def w24 : Nat := 0xa0a0a0a0a0a0a0a0
def w25 : Nat := 0xff00ffaaff00ffaa
def w26 : Nat := 0xfff0ff00fff0ff00
def w27 : Nat := 0xcccc0000cccc
def w28 : Nat := 0xf0f0f000f0f0f000
def w29 : Nat := 0x3300330033003300
def w30 : Nat := 0xff000000ff000000
def w31 : Nat := 0xffffccccffffcccc
def w32 : Nat := 0xf0f000f0f0f000f0
def w33 : Nat := 0xc0c0c0c0c0c0c0c0
def w34 : Nat := 0xffff0000ffff00
def w35 : Nat := 0xf0f05050f0f05050
def w36 : Nat := 0xffff00f0ffff00f0
def w37 : Nat := 0xffff00ccffff00cc
def w38 : Nat := 0xffccffccffccffcc
def w39 : Nat := 0xaa00aa00aa00aa
def w40 : Nat := 0x3030f0f03030f0f0
def w41 : Nat := 0xffa0ffa0ffa0ffa0
def w42 : Nat := 0xccc0cc00ccc0cc00
def w43 : Nat := 0xcfcf0000cfcf0000
def w44 : Nat := 0xffffa0a0ffffa0a0
def w45 : Nat := 0xcccc4444cccc4444
def w46 : Nat := 0xf000f000f000f000
def w47 : Nat := 0xfcf0fcf0fcf0fcf0
def w48 : Nat := 0xf0000000f0
def w49 : Nat := 0xa0aaaaa0a0aaaaa
def w50 : Nat := 0xf030f030f030f030
def w51 : Nat := 0xffffaa00ffffaa00
def w52 : Nat := 0xaa00aaaaaa00aaaa
def w53 : Nat := 0xcc00ff00cc00ff00
def w54 : Nat := 0xff005500ff005500
def w55 : Nat := 0xff330000ff330000
def w56 : Nat := 0xcfcfcf00cfcfcf00
def w57 : Nat := 0xaa00aa00aa00aa00
def w58 : Nat := 0xffaaffaaffaaffaa
def w59 : Nat := 0xaaaaaa00aaaaaa00
def w60 : Nat := 0xff00cc00ff00cc
def w61 : Nat := 0xff30ff30ff30ff30
def w62 : Nat := 0xffa00000ffa0
def w63 : Nat := 0xfc30fc30fc30fc30
def w64 : Nat := 0xaaaa0000aaaa0000
def w65 : Nat := 0xaa000000aa
def w66 : Nat := 0xf0f0c0c0f0f0c0c0
def w67 : Nat := 0xffff8888ffff8888
def w68 : Nat := 0x8888888888888888
def w69 : Nat := 0xcc000000cc
def w70 : Nat := 0xf00ff000f00ff00
def w71 : Nat := 0xffccff00ffccff00
def w72 : Nat := 0x2222aaaa2222aaaa
def w73 : Nat := 0x33ff000033ff0000
def w74 : Nat := 0xfcfcfcf0fcfcfcf0
def w75 : Nat := 0x3030b0b03030b0b0
def w76 : Nat := 0xff00a000ff00a0
def w77 : Nat := 0xcccc88aacccc88aa
def w78 : Nat := 0xfff0fff0fff0fff0
def w79 : Nat := 0xcc88cc88cc88cc88
def w80 : Nat := 0x2222222222222222
def w81 : Nat := 0xcccc00cccccc00cc
def w82 : Nat := 0xff00fff0ff00fff0
def w83 : Nat := 0xfffff000fffff000
def w84 : Nat := 0x8888aaaa8888aaaa
def w85 : Nat := 0xffffc0c0ffffc0c0
def w86 : Nat := 0xffaaff00ffaaff00
def w87 : Nat := 0xffff00aaffff00aa
def w88 : Nat := 0x3333ff003333ff00
def w89 : Nat := 0xc0c0c0f0c0c0c0f0
def w90 : Nat := 0xffffffa0ffffffa0
def w91 : Nat := 0xfcf0cc00fcf0cc00
def w92 : Nat := 0xff33cc00ff33cc00
def w93 : Nat := 0xffff30f0ffff30f0
def w94 : Nat := 0xcc00cc88cc00cc88
def w95 : Nat := 0x3333220033332200
def w96 : Nat := 0xf000f000f000f00
def w97 : Nat := 0xc0c0c0c0c0c0c0c
def w98 : Nat := 0xf0a0f0a0f0a0f0a
def w99 : Nat := 0xaaaaaa00aaaaaa
def w100 : Nat := 0xfafaaaaafafaaaaa
def w101 : Nat := 0xff0f0000ff0f0000
def w102 : Nat := 0xfff00000fff0000
def w103 : Nat := 0xff00cc00ff00cc00
def w104 : Nat := 0xfcfcf0f0fcfcf0f0
def w105 : Nat := 0xeeeeaaaaeeeeaaaa
def w106 : Nat := 0xc0f0c0f0c0f0c0f0
def w107 : Nat := 0x88aa88aa88aa88aa
def w108 : Nat := 0xcf00cf00cf00cf00
def w109 : Nat := 0x3f3f00003f3f0000
def w110 : Nat := 0xffc0ffc0ffc0ffc0
def w111 : Nat := 0xcc44cc44cc44cc44
def w112 : Nat := 0x50f050f050f050f0
def w113 : Nat := 0xff22ff22ff22ff22
def w114 : Nat := 0xd0d0d0d0d0d0d0d0
def w115 : Nat := 0x7070707070707070
def w116 : Nat := 0xff00aaaaff00aaaa
def w117 : Nat := 0xa0a0ffa0a0a0ffa0
def w118 : Nat := 0xf0fff000f0fff00
def w119 : Nat := 0x888888aa888888aa
def w120 : Nat := 0x5f5f5f005f5f5f00
def w121 : Nat := 0xccccaaaaccccaaaa
def w122 : Nat := 0x30f000f030f000f0
def w123 : Nat := 0xaa22aa00aa22aa00
def w124 : Nat := 0x3300bbaa3300bbaa
def w125 : Nat := 0xccaaee00ccaaee
def w126 : Nat := 0xfffff030fffff030
def w127 : Nat := 0xf0f0c000f0f0c000
def w128 : Nat := 0xff00c000ff00c0
def w129 : Nat := 0xcc88cc00cc88cc

def s0_T : Nat := 6655295901103053916
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 6365935209750747224
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8825501086245354106
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16493559407081481444
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 2013139751509433328
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],true),(2459565876494606882,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
  · exact s7_s_3
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,5,3,6,4]]
def s7_d_4 : List (List Nat) := [[w96,w4,w3,w1,w2],[w57,w3,w1,w2],[w4,w3,w46,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 4 [0xe00e2]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 10 [0x60054ae138e1]) s7_cfg (s7_l_4) s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 6799976246779207262
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8391460049216894068
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 15625477333024561368
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x1e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1971480819291396956
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(14757395258967641292,3,[0,2,3],true),(71777214294589695,3,[0,1,2],false),(18374966859414961920,3,[0,1,2],true),(361700864190383365,3,[1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
  · exact s12_s_4
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(0,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,6,8,9,11,12],[0,1,5,7,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4,5,7,10,9,8,6,12,15,16,18,19],[17,11,13,14,21,22,24,25,20,23]]
def s12_d_3 : List (List Nat) := [[0xf0c0f0c0f0c0f0c,w4,w7,w1],[0x5450545054505450,w3,w1,w2],[0x5454545454545454,w3,0xf4f4f4f4f4f4f4f4,w2],[0x5550555055505550,w3,0xf5f0f5f0f5f0f5f0,w2],[w4,w3,0xf5f4f5f4f5f4f5f4,w2],[w4,0xeeaaeeaaeeaaeeaa,w1,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 6 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w10,w96,w4,w3,w1],[w10,w4,0xeeeeeeeeeeeeeeee,w1,w2],[w97,w29,w4,w1,w2],[0xf0c0f0c0f0c0f0c,w4,w3,w1,w2],[w29,w4,w3,w1,w58],[0x4444444444444444,w4,w1,w2,w38],[0x5454545454545454,w3,w1,w2],[0x5500550055005500,w4,w3,w1,w38],[0x5544554455445544,w4,w3,w1,w2],[0x5550555055505550,w3,w1,w2],[w4,0xaaeeaaeeaaeeaaee,w3,w1,w2],[w4,0xbbaabbaabbaabbaa,w3,w1,w2],[w4,w7,w3,w1,w78],[w4,w7,w1,0xfcfcfcfcfcfcfcfc,w2],[w4,w7,w1,w38],[w4,w3,0xeeaaeeaaeeaaeeaa,w1,w2],[w4,w3,w1,0xf0fcf0fcf0fcf0fc,w2],[w4,w3,w1,0xf3f0f3f0f3f0f3f0,w2],[w4,w3,w1,w47,w2],[w4,w3,0xf4f4f4f4f4f4f4f4,w2],[w4,w3,0xf5f0f5f0f5f0f5f0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 6) (nx := s12_x_3) (decHints s12_P 24 [0x1122711090820625,0x9060a075]) s12_cfg (s12_l_3) s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 21 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w10,w4,w3,w1,w2],[w97,w4,w3,w1,w2],[w96,w4,w3,w1,w2],[w29,w4,w3,w1,w2],[0x4444444444444444,w4,w3,w1,w2],[0x5500550055005500,w4,w3,w1,w2],[w4,w7,w3,w1,w2],[w4,w3,0xeeeeeeeeeeeeeeee,w1,w2],[w4,w3,w1,0xfcfcfcfcfcfcfcfc,w2],[w4,w3,w1,w2,w58],[w4,w3,w1,w2,w38],[w4,w3,w1,w2,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 21) (nx := s12_x_4) (decHints s12_P 197 [0x2a11029b0e2021b0,0xe03442113e05441e,0x4421121e0620110,0xe1012b0e033531e,0x1130e161382201ab,0x2234421e0bb01e2,0xcb033211244273e,0xe20db0e030b0036e,0x334b3223b1102eb1,0xe0a11e00e20e035b,0x1e1016b17e014431,0x40e30e014432213b,0x1100b4715e014428,0x2291101e14b317b,0x30e0144245b8b47e,0xe]) s12_cfg (s12_l_4) s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 12 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 12) (nx := s12_x_5) (decHints s12_P 21 [0xa7b0708b2e0800b0,0x602b0951b6b0]) s12_cfg (s12_l_5) s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 1 = s12_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 4051049678932293688
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1e0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3761688987579986996
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3906369333256140342
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x2e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 1105650579408424792
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(1229782938247303441,3,[2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,6,8,9,10,11],[0,1,2,5,7,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,0,2,3]]
def s16_d_5 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 10 [0x5e01e31e21e09e1]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 14612714913291487946
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 899044793948703866
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (57421771435671756,3,[0,2],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(1085102592571150095,3,[0,1,3],false),(4919131752989213764,3,[2,3],false),(57421771435671756,3,[0,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
  · exact s18_s_3
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,10,11],[0,2,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,5,7,11,8,10,9,12,6,13]]
def s18_d_3 : List (List Nat) := [[w98,w79,w1,w2],[w79,w1,0xff88ff88ff88ff88,w58]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[0xfa00fa00fa00fa,w4,w3,w1,w2],[w98,w4,w3,w1,w2],[w98,w3,w1,w2,w58],[0x8c8c8c8c8c8c8c8c,w4,w1,w2],[w4,w79,w1,w2],[w4,0xccc0ccc0ccc0ccc0,w1,w2],[w4,0xccc0ccc0ccc0ccc0,w1,w2,w78],[w4,w3,w1,w2,0xff50ff50ff50ff50],[w79,w1,w2,w58],[w3,0xf0a0f0a0f0a0f0a0,w1,w2,w58]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 28 [0x1100120012334020,0x211420e05020e0]) s18_cfg (s18_l_3) s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 10 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w39,w3,w1,w2],[w13,w4,w3,w1,w2],[w97,w4,w3,w1,w2],[0x5050505050505050,w4,w3,w1,w2],[w4,w33,w3,w1,w2],[w4,w3,w1,0xfafafafafafafafa,w2],[w4,w3,w1,w2,w58],[w4,w3,w1,w2,w78],[w3,w1,w2,w58]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 10) (nx := s18_x_4) (decHints s18_P 116 [0xe033e01221ae07e1,0x1e13e0331e10333,0x116120e01e24e030,0x3006e1210e20270,0x6e11e22e11e0336e,0xe01e122122e12420,0x1152230e022823,0x1e034e0a90e02121,0x11b222b5e00b8e03,0xe]) s18_cfg (s18_l_4) s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 9 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 9) (nx := s18_x_5) (decHints s18_P 19 [0xb080410b9161a2e1,0x573e01]) s18_cfg (s18_l_5) s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 18197071959673076872
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,7,10,11,12,13,14,15],[0,1,2,4,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 274569631435290528
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (4919131752989213764,3,[3,4],false) := mkSlice (w := 2) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (6148820867675914240,3,[1,2,3],true) := mkSlice (w := 16) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (12297641735351828480,3,[1,2,3],true) := mkSlice (w := 17) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_16 : SliceProp true s20_R s20_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_17 : SliceProp true s20_R s20_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_18 : SliceProp true s20_R s20_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_19 : SliceProp true s20_R s20_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,7,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],true),(1229782938247303441,3,[2,3,4],false),(4919131752989213764,3,[3,4],false),(2459565876494606882,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(5787213827046133840,4,[1,3,4],false),(47851476196393130,4,[1,2,4],false),(6148820867675914240,3,[1,2,3],true),(187647121205930,3,[1,2,3],false),(12297641735351828480,3,[1,2,3],true),(868082074056920076,4,[0,3,4],false),(13889313184910721216,4,[0,3,4],false),(14355442858917939,4,[0,2,4],false),(225176545447116,4,[0,2,3],false),(67555025218437360,3,[0,1,4],false),(264913582878960,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
  · exact s20_s_6
  · exact s20_s_7
  · exact s20_s_8
  · exact s20_s_9
  · exact s20_s_10
  · exact s20_s_11
  · exact s20_s_12
  · exact s20_s_13
  · exact s20_s_14
  · exact s20_s_15
  · exact s20_s_16
  · exact s20_s_17
  · exact s20_s_18
  · exact s20_s_19
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(16,[]),(19,[]),(7,[]),(8,[]),(10,[]),(11,[]),(14,[]),(0,[]),(2,[]),(5,[]),(4,[]),(15,[]),(12,[]),(9,[]),(16,[(2,0,2)]),(19,[(0,1,2)]),(1,[]),(18,[]),(3,[]),(3,[(1,2,3)]),(1,[(1,2,3)]),(13,[]),(7,[(1,1,2)]),(1,[(2,3,2)]),(0,[(2,3,0)]),(3,[(1,2,3),(0,1,4)]),(3,[(0,1,2)]),(17,[(2,1,2)]),(3,[(2,2,3)]),(1,[(2,3,0)]),(3,[(1,0,3)]),(1,[(2,3,0),(1,2,4)]),(3,[(2,0,3)]),(1,[(1,0,2)]),(0,[(0,0,3)]),(3,[(2,1,2)]),(1,[(1,0,3)]),(14,[(2,0,2)]),(0,[(2,3,2)]),(15,[(1,0,2)]),(1,[(0,1,3)]),(10,[(2,2,0)]),(8,[(0,0,1)]),(0,[(2,3,0),(1,2,4)]),(10,[(2,1,0)]),(1,[(2,1,0)]),(1,[(2,1,2)]),(1,[(1,2,3),(2,4,0)]),(14,[(1,0,2)]),(3,[(0,1,2),(1,2,3)]),(2,[(2,0,2)]),(16,[(1,0,2)]),(1,[(2,1,3)]),(1,[(1,0,3),(2,4,2)]),(3,[(0,1,2),(1,3,4)]),(15,[(2,0,2)]),(0,[(0,0,2)]),(1,[(2,1,0),(1,2,4)]),(3,[(2,0,3),(0,1,2)]),(3,[(1,0,2)]),(1,[(0,0,3)]),(3,[(1,2,3),(2,4,1)]),(1,[(1,1,3)]),(1,[(0,1,3),(1,2,4)]),(1,[(2,3,0),(1,2,3)]),(2,[(0,0,2)]),(1,[(1,1,2)]),(0,[(1,2,3)]),(0,[(1,0,2)]),(6,[]),(1,[(0,1,3),(1,1,3)]),(17,[(0,0,1)]),(1,[(0,1,3),(1,2,3)]),(3,[(2,1,2),(2,0,3)]),(1,[(1,2,3),(0,1,4)]),(0,[(2,2,0)]),(0,[(0,2,3)]),(10,[(0,0,2)]),(3,[(2,1,2),(1,3,4)]),(3,[(2,1,3)]),(3,[(1,2,3),(2,1,2)]),(2,[(2,2,0)]),(8,[(2,1,0)]),(3,[(2,1,2),(1,0,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(2,2,0)]),(1,[(2,3,2),(1,1,4)]),(1,[(2,3,2),(1,0,3)]),(1,[(1,1,2),(1,3,4)]),(1,[(0,1,3),(2,1,2)]),(1,[(0,1,3),(1,1,2)]),(1,[(2,1,0),(2,1,2)]),(1,[(2,1,0),(1,1,3)]),(1,[(2,1,0),(1,1,2)]),(8,[(0,0,2)]),(1,[(1,1,3),(2,4,2)]),(3,[(2,3,2)]),(3,[(2,1,2),(2,2,3)]),(3,[(2,2,3),(2,1,4)]),(3,[(0,1,2),(1,0,3)]),(17,[(1,1,2)]),(0,[(2,3,0),(2,2,4)]),(8,[(2,2,0)]),(3,[(1,0,3),(2,4,2)]),(3,[(1,2,3),(2,1,4)]),(1,[(2,1,3),(1,2,4)]),(1,[(2,3,2),(1,0,4)]),(1,[(1,2,3),(0,0,4)]),(2,[(0,0,2),(1,3,4)]),(9,[(2,0,1)]),(9,[(0,0,2)]),(1,[(0,1,3),(1,1,3),(2,5,2)]),(3,[(2,1,3),(1,2,4)]),(3,[(2,2,3),(1,0,4)]),(19,[(2,2,1)]),(3,[(1,0,2),(1,3,4)]),(1,[(1,1,2),(2,0,2)]),(3,[(1,0,2),(2,1,2)]),(3,[(1,0,3),(0,1,2),(1,3,5)]),(3,[(1,0,2),(0,1,2)]),(3,[(0,1,2),(1,0,4)]),(3,[(1,0,3),(0,1,4)]),(3,[(1,0,2),(2,4,3)]),(1,[(1,1,2),(0,0,4)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,7,8,9,10,12,13,14,16,17,18,19,22,23,24,25],[0,1,2,3,4,6,11,15,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 125 125 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,4,2,6,3,5,7,11,8,13,9,10,14,12,17],[16,15,19,18,20,26,22,23,25,21,38,28,24,39,27,32],[29,44,43,31,33,30,50,40,49,36,45,48,35,56,42,132],[37,125,34,174,59,47,126,137,52,166,285,55,41,136,128,129],[133,54,58,51,46,134,127,135,162,182,216,65,62,543,138,140],[148,76,167,154,159,173,223,213,254,261,270,64,130,77,164,146],[147,150,151,158,155,161,145,142,143,144,179,219,203,303,194,195],[326,199,202,215,273,238,240,243,253,255,318,280,323,298,328,425],[53,329,139,131,264,224,157,152,153,317,160,178,168,149,73,141],[169,265,180,217,186,188,287,190,193,192,200,207,208,209,274,227],[233,236,289,291,257,256,271,260,278,290,269,276,279,343,330,292],[293,163,165,297,316,175,176,172,177,69,218,187,206,266,308,184],[185,183,294,191,275,197,201,210,212,211,248,246,225,221,220,281],[282,286,284,304,228,226,239,247,242,272,312,66,277,72,319,320],[324,301,325,79,84,580,640,74,61,647,612,81,441,80,300,189],[250,156,171,170,181,241,311,196,205,204,313,283,222,232,234,235],[231,237,244,249,245,288,314,262,259,267,268]]
def s20_d_3 : List (List Nat) := [[w62,w4,w7,w43],[0xcc00aa00cc00aa,0x3333770033337700,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w6,w19,w7,w0,w5],[w6,w75,w7,w0,w5],[w6,w16,w7,w20,w0],[w6,0x3333bb003333bb00,w7,w1,w0],[w62,w12,w4,w7,w0],[w62,w4,w3,w43,w2],[0xcc00aa00cc00aa,w77,w1,w0,w5],[w12,w4,w7,w0,w90],[w19,w4,w8,0xff30ff00ff30ff00,w0],[w19,w4,0xccccccf0ccccccf0,w2,w0],[w19,w4,0xfcfccc00fcfccc00,w2,w0],[w16,w4,w63,w0,w5],[w4,w7,w43,w41,w0],[0xcc008800cc008800,w77,w1,w0,w5],[w77,w1,w2,0xffccffaaffccffaa,w0],[w8,0xfcfca8a0fcfca8a0,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 7 [0xcc06dbd06d6d]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 16 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w65,w14,w4,w7,w1,w0],[w48,w12,w4,w7,w0,w5],[w48,w12,w4,w8,w2,w0],[w48,w19,w4,w8,w2,w0],[w48,w4,w3,w56,w2,w0],[0x30f0000030f0,w19,w4,w8,w2,w0],[w6,0x3300aa003300aa,w3,w1,w2,w0],[w6,w10,w7,w1,w0,w5],[w6,w10,w8,w1,w0,w5],[w6,w10,w3,w1,w37,w5],[w6,w129,w3,w1,w0,w5],[w6,w125,w29,w1,w2,w0],[w6,w13,w8,w1,w2,w0],[w6,w128,w3,w1,w2,w0],[w6,0xff88cc00ff88cc,w3,w1,w2,w0],[w6,w34,w3,w1,w2],[w6,w34,w3,w1,w2,w5],[w6,w19,w8,w1,w2,w0],[w6,w19,w8,w2,w0],[w6,w19,w8,w2,w0,w5],[w6,w19,w3,w2,w0,w5],[w6,w75,w7,w2,w0],[w6,w75,w3,w2,w0,w5],[w6,w40,w7,w2,w0],[w6,w122,w53,w3,w0],[w6,w16,w18,w7,w2,w0],[w6,w16,w7,w3,w0,w5],[w6,w16,w3,w2,w0,w23],[w6,w16,w3,w2,w0,w5],[w6,w14,w1,w54,w2,w0],[w6,w14,w1,w2,w25,w0],[w6,0x3333bb003333bb00,w3,w1,w2,w0],[w6,0x33cc33cc33cc33cc,w1,w2,w0],[w6,w4,w7,w1,w20,w0],[w6,w33,w7,w1,w0,w5],[w6,w7,w45,w1,w0,w5],[w6,w7,w8,w1,w0,w5],[w6,w7,w3,w47,w0,w5],[w6,w7,w1,w63,w2,w0],[w6,w7,w1,w2,w61,w0],[w6,w7,w1,w2,w92,w0],[w6,w7,w1,w2,w20,w0],[w6,w7,w1,w20,w0],[w6,w94,w3,w1,w0,w5],[w6,w42,w1,w2,w26,w0],[w6,w42,w1,w2,w0],[w6,w8,w35,w1,w2,w0],[w6,w8,w28,w1,w2,w0],[w6,w8,w1,w2,w25,w0],[w6,w8,w1,w2,w0],[w6,w8,w74,w2,w0],[w6,w8,w74,w2,w0,w5],[w6,w3,w1,w116,w2,w5],[w6,w3,w47,w2,w0,w23],[w21,w10,w3,w1,w9,w5],[w21,w19,w4,w8,w2,w0],[w21,w4,w7,w63,w2,w0],[w21,w7,w3,w1,w9,w5],[w62,w10,w4,w3,w1,w0],[w62,w12,w4,w3,w2,w0],[w62,w4,w7,w3,w1,w0],[w10,w120,w4,w3,w1,w0],[w10,w117,w4,w3,w1,w0],[w10,w4,w1,w91,w2,w0],[w129,w3,w35,w1,w2,w0],[w13,w12,w4,w7,w0,w5],[w13,w4,w7,w43,w2,w0],[w13,w4,w8,w17,w2,w0],[w13,w4,w3,w56,w2,w0],[w13,w8,w1,w2,w0,w9],[w13,w3,w17,w2,w9,w5],[0xf0f00000f0f000,w34,w4,w3,w1,w2],[w15,w19,w4,w8,w0,w5],[w76,w12,w4,w3,w2,w0],[w76,w4,w3,w17,w2,w0],[w76,w4,w3,w17,w2,w44],[w128,w3,w1,w2,w0,w9],[w34,w14,w4,w1,w2],[w34,w52,w3,w1,w2],[w34,w4,w8,w1,w0],[w34,w4,w3,0xf00000f0f00000f0,w1,w2],[w34,w4,w3,w32,w0],[w34,w4,w3,w28,w1,w2],[w49,w42,w1,w2,w26,w0],[w49,w42,w1,w2,w0],[w49,w8,w1,w2,w0],[w118,w4,w8,w1,w2,w0],[w118,w3,w1,w2,w9,w5],[0x3030000030300000,w19,w4,w8,w2,w0],[0x3030300030303000,w19,w4,w8,w2,w0],[w12,w16,w4,w7,w0,w5],[w12,w24,w4,w7,w0,w5],[w12,w117,w4,w3,w2,w0],[w12,w4,w7,0xcc00fcf0cc00fcf0,w2,w0],[w12,w4,w7,w2,w82,w0],[w12,w4,w7,w2,w0,w44],[w12,w4,w7,w41,w0],[w12,w4,0xcc80cc80cc80cc80,w2,w41,w0],[w12,w4,w3,w2,w0,w90],[w12,w4,w3,w2,w36,w5],[w12,w4,0xeca0eca0eca0eca0,w2,w0],[w19,w14,w4,w2,w0,w5],[w19,w4,w7,w1,w0,w5],[w19,w4,w7,w0,w5],[w19,w4,w42,w2,w26,w0],[w19,w4,w8,w43,w2,w0],[w19,w4,w8,w56,w2,w0],[w19,w4,w8,w17,w2,w0],[w19,w4,w8,w28,w2,w0],[w19,w4,w8,w2,w0,w93],[w19,w4,w8,0xff30fff0ff30fff0,w0,w5],[w19,w4,w3,w56,w2,w0],[w19,w4,w3,0xff30fff0ff30fff0,w0,w5],[w19,w8,w2,w0,w9,w5],[w19,w3,w2,w0,w9,w5],[w40,w4,w7,w0,w5],[0x3030ff303030ff30,w24,w4,w3,w2,w0],[w16,w18,w4,w7,w0,w5],[w16,w18,w4,w2,w0,w23],[w16,w14,w4,w7,w0,w5],[w16,w14,w4,w2,w0,w5],[w16,w4,w7,w43,w2,w0],[w16,w4,w7,w20,w0],[w16,w4,w63,w2,w0],[w16,w3,w2,w0,w93,w9],[0x3300bb003300bb00,w3,w35,w1,w2,w0],[0x3320ffa03320ffa0,w4,w3,w1,w2,w0],[0x3330330033303300,0x5550550055505500,w4,w1,w2,w0],[w18,w7,w1,w9,w5],[w18,w8,w1,w2,w9,w5],[w18,w1,w2,w9,w23],[w95,w4,0xcc00dd00cc00dd00,w1,w0,w51],[w95,w4,w1,w20,w0,w51],[w14,0x333333aa333333aa,w4,w1,w2,w0],[w14,0x5555550055555500,w4,w1,w20,w0],[w14,w59,w4,w7,w1,w0],[w14,w59,w4,w1,w20,w0],[w14,w4,w7,w47,w0,w5],[w14,w1,w2,0xffff88aaffff88aa,w5],[0x333333cc333333cc,w4,w1,w2,w0],[0x3333cc003333cc00,w4,w1,w2,w0],[w88,w4,w7,w1,w0],[w88,w4,w7,w1,w0,w5],[0x33ff20a033ff20a0,w4,w3,w1,w2,w0],[0x3f3f3f003f3f3f00,w4,w7,w1,w0,w5],[w120,w4,w7,w3,w1,w0],[w119,w8,w1,w2,w0],[w84,w8,w1,w2,w0],[w24,w4,w7,w43,w2,w0],[w24,w4,w3,w56,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 16) (nx := s20_x_4) (decHints s20_P 311 [0x3ba0f3b18b560df1,0xb001ea043e02205b,0xc6d6b55b5b555b06,0xd6bbd6b2e50c56d0,0xf533660e02e5fb5b,0x30f0e040c1e50cb0,0xd06d030fbd2dcb55,0xf5bcbcb05b5b07c2,0xb0e55b5b5e50e0b0,0x3175b0550e62d5,0x3b8b040f40f12f31,0xdf23070df211441,0xb0e03310111e0507,0xf1b50611b1b001b1,0x3b50fab1b5150fc0,0x771b1b1fc314d20f,0xe1bcd71b0e74d1b,0x1b40f4d71b1bfcfc,0x50e1b1e78b14d31b,0xccb6dcb5b5b111b5,0x1b515b5b1b577110,0x7717150f71ab0c0f,0x12e0110ccbcb0ccb,0xb0fcb171151cb151,0x2120f7c578b557cb,0xbdd0cb5b5b0cb033,0x4e51e0ddcbcb02ec,0x7084506c10660df1,0x44cc1e4040e03b3b,0xe466001e17e04400,0xcd3e500e1b3]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w52,w8,w1,w2,w0],[w123,w4,w7,w1,w20,w0],[w4,w89,w7,w1,w0,w5],[w4,w89,w8,w1,w2,w0],[w4,w7,w42,w1,w26,w0],[w4,w7,w3,w1,w0,w90],[w4,w7,w43,w1,w2,w23],[w4,w7,0xcfcfcc00cfcfcc00,w1,w2,w0],[w4,w7,w56,w1,w2,w0],[w4,w7,w56,w1,w0,w5],[w4,w7,w50,w1,w0,w5],[w4,w7,w1,w63,w0,w5],[w4,w7,w1,w55,w5],[w4,w7,w1,w92,w0,w5],[w4,w7,w1,w20,w0,w23],[w4,w7,w1,0xff3fff00ff3fff00,w0],[w4,w7,w47,w20,w0],[w4,0xcc00ccaacc00ccaa,w3,w1,w0,w5],[w4,0xcc00ccf0cc00ccf0,w3,w1,w0,w5],[w4,w111,w1,w20,w0],[w4,w42,w1,w91,w2,w0],[w4,w8,0xccccccf0ccccccf0,w1,w2,w0],[w4,w8,w35,w1,w2,w0],[w4,w8,w127,w1,w2,w0],[w4,w8,w66,w1,w2,w0],[w4,w8,0xf0f0f050f0f0f050,w1,w2,w0],[w4,w8,0xf0f0f0c0f0f0f0c0,w1,w2,w0],[w4,w8,w1,0xfcfccc00fcfccc00,w2,w0],[w4,w8,w1,w20,w0],[w4,w3,w43,w2,w41,w0],[w4,w3,0xcfcf00c0cfcf00c0,w2,w0,w36],[w4,w3,0xcfcf8080cfcf8080,w2,w0,w44],[w4,w3,w17,0xff00a000ff00a000,w2,w44],[w4,w3,w32,0xf0f0ff00f0f0ff00,w2,w0],[w4,w3,w1,w2,w55,w126],[w4,w3,w1,w2,0xff33a020ff33a020,w0],[w4,w3,w1,w20,w0,w87],[w4,w3,w1,w20,w0,w51],[w4,w1,w63,w2,w0,w23],[w4,w47,w2,w92,w0],[w33,0xccff88aaccff88aa,w1,w2,w0],[w7,w45,w35,w1,w2,w0],[w7,w121,w1,w2,w0],[w7,w1,w20,w0,w9],[w42,w1,w100,w2,w26,w0],[w42,w1,w2,w26,w0,w9],[w77,w1,w2,w0],[w77,w1,w2,w0,w5],[w8,w17,w1,w2,w9,w5],[w8,w28,w1,w2,w0,w9],[w8,w74,w2,w0,w9,w5],[w3,w17,w2,w36,w9],[w3,w127,w1,w2,w9,w23],[w3,w66,w1,w2,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 16) (nx := s20_x_4) (decHints s20_P 171 [0x5b04d1e7411b1b00,0xe10e020f1015b1,0x1005bcb0e05bcb10,0x5b0e711e5bcb100e,0x700e16ccb560df5b,0x1c0f01a0f3b541,0x232212fcd31000e1,0x7750106c3706c001,0x51ecc55b5b14e5b1,0xecb2e0502e1b001e,0xccc1b00cb03ecb00,0xe06b6b1b74f1bdcc,0xf31f5e06bdccc6b0,0x44dc400d441b0484,0x41fcc440e04400cc,0x3422344343440c0c]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5 : 204 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w65,w14,w4,w3,w1,w2,w0],[w65,w14,w4,w1,w2,w0],[w65,w4,w7,w3,w1,w0,w5],[w65,w4,w8,w1,w2,w0],[w69,w6,w3,w1,w2,w0],[w69,w14,w4,w1,w2,w0],[w69,w4,w3,w28,w1,w2,w0],[w48,w12,w4,w3,w2,w0,w5],[w48,w4,w7,w3,w1,w0,w5],[w48,w4,w8,w3,w1,w2,w0],[w48,w4,w8,w1,w2,w0],[w48,w3,w1,w2,w0,w9],[w6,0xcc000000cc00,w3,w1,w2,w0],[w6,w27,w13,w3,w1,w2,w0],[w6,w27,w45,w1,w2,w0],[w6,w27,w3,w35,w1,w2,w0],[w6,w27,w3,w1,w2,w25,w0],[w6,w21,w10,w3,w1,w2,w0],[w6,w21,w7,w3,w1,w2,w0],[w6,w11,w10,w4,w3,w1,w0],[w6,w11,w10,w3,w1,w0],[w6,w11,w13,w3,w1,w2,w0],[w6,w11,w15,w3,w1,w2],[w6,w11,w7,w3,w1,w0],[w6,w11,w3,w32,w1,w2,w0],[w6,w11,w3,w32,w2,w0],[w6,w11,w3,w35,w1,w2,w0],[w6,w11,w3,w1,w54,w0],[w6,w11,w3,w1,w2,w25,w0],[w6,w11,w3,w1,w2,w0],[w6,w11,w3,w1,w2,w5],[w6,w11,w3,w1,w25,w0],[w6,w11,w3,0xf0f0fff0f0f0fff0,w2,w0],[w6,0xcc004400cc0044,w3,w1,w2,w0],[w6,w10,w13,w3,w1,w2,w0],[w6,w10,w29,w1,w2,w0],[w6,w10,w4,w3,w1,w0,w5],[w6,w10,w7,w1,w2,w0],[w6,w10,w3,w50,w1,w2,w0],[w6,w10,w3,w35,w1,w2,w0],[w6,w10,w3,w1,w2,w25,w0],[w6,w10,w3,w1,w2,w0],[w6,w10,w3,w1,w2,w0,w37],[w6,w10,w3,w1,w2,w0,w5],[w6,w10,w3,w1,w0,w5],[w6,0xcc00ee00cc00ee,w3,w1,w2,w0],[w6,w129,w3,w1,w2,w0],[w6,w125,w3,w1,w2,w0],[w6,w13,w7,w3,w1,w2,w0],[w6,w13,w3,w1,w2,w0,w5],[w6,w60,w4,w3,w1,w2,w0],[w6,w60,w3,w1,w2,w0],[w6,0xffaaaa00ffaaaa,w3,w1,w2,w0],[w6,0xccc0ccc0ccc0ccc,w3,w1,w2,w0],[w6,w70,w3,w1,w2,w0],[w6,w12,w7,w1,w2,w0],[w6,w75,w3,w2,w0],[w6,w40,w3,w2,w0],[w6,w16,w7,w3,w1,w2,w0],[w6,w16,w7,w3,w2,w0],[w6,w16,w3,w2,w0],[w6,w29,w33,w1,w2,w0],[w6,w29,w45,w1,w2,w0],[w6,w29,w3,w1,w2,w25,w0],[w6,0x3300332233003322,w3,w1,w2,w25,w0],[w6,0x3300bb003300bb00,w3,w1,w2,w0],[w6,w124,w3,w1,w2,w0],[w6,0x3300ff003300ff00,w3,w1,w2,w0],[w6,w18,w4,w7,w1,w2,w0],[w6,w18,w7,w1,w2,w0],[w6,w14,w4,w1,w2,w0],[w6,w14,w1,w2,w0],[w6,w14,w1,w2,w0,w5],[w6,0x3333aaaa3333aaaa,w3,w1,w2,w0],[w6,0x3f003f003f003f00,w3,w1,w2,w0],[w6,w4,w7,w3,w1,w0,w5],[w6,w4,w53,w3,w1,w0],[w6,w4,w8,w1,w2,w0],[w6,w4,w3,w1,w2,w20,w0],[w6,w4,w3,w1,w2,w71,w0],[w6,w4,w3,w1,w20,w0],[w6,w33,w7,w1,w2,w0],[w6,w33,w3,w1,w2,w0,w5],[w6,0xcc004400cc004400,w3,w1,w2,w0],[w6,w7,w22,w1,w2,w0],[w6,w7,w45,w1,w2,w0],[w6,w7,w3,w35,w1,w2,w0],[w6,w7,w3,w1,w2,w25,w0],[w6,w7,w3,w1,w2,w0],[w6,w7,w3,w1,w2,w0,w23],[w6,w7,w3,w1,w2,w0,w5],[w6,w7,w3,w1,w0,w5],[w6,w7,w3,w47,w2,w0],[w6,w7,0xcccceeeecccceeee,w1,w2,w0],[w6,w7,w1,w2,w38,w0],[w6,w94,w3,w1,w2,w25,w0],[w6,w94,w3,w1,w2,w0],[w6,0xcc00ee00cc00ee00,w3,w1,w2,w0],[w6,0xcc00eeaacc00eeaa,w3,w1,w2,w0],[w6,w53,w3,w1,w2,w0],[w6,w53,w3,w1,w0],[w6,0xcc0ccc0ccc0ccc0c,w3,w1,w2,w0],[w6,w81,w3,w1,w2,w0],[w6,w45,w3,w1,w2,w0,w5],[w6,w45,w1,w2,w0,w31],[w6,w121,w3,w1,w2,w0],[w6,w8,w3,w1,w2,w0],[w6,w8,w3,w1,w2,w0,w5],[w6,w8,w1,w2,w0],[w6,w8,w1,w2,w0,w5],[w6,w3,w108,w1,w2,w0],[w6,w3,w46,w1,w2,w0,w5],[w6,w3,w32,w2,w0],[w6,w3,w35,w1,w2,w0,w5],[w6,w3,w28,w1,w2,w0,w5],[w6,w3,w1,w30,w2,w5],[w6,w3,w1,w54,w2,w0,w31],[w6,w3,w1,w54,w2,w0,w5],[w6,w3,w1,w54,w0,w5],[w6,w3,w1,w116,w2,w0],[w6,w3,w1,w103,w2,w0],[w6,w3,w1,w2,w25,w38,w0],[w6,w3,w1,w2,w25,w0,w31],[w6,w3,w1,w2,w25,w0,w5],[w6,w3,w1,w2,w61,w0],[w6,w3,w1,w2,w20,w0],[w6,w3,w1,w2,w110,w0],[w6,w3,w1,w2,0xffcc5544ffcc5544,w0],[w6,w3,w1,w2,w71,w0],[w6,w3,w1,w2,0xffccff44ffccff44,w0],[w6,w3,w1,w2,w26,w0],[w6,w3,w1,w2,w0,w37],[w6,w3,w1,w2,w0,w36],[w6,w3,w1,w2,w0,w85],[w6,w3,w1,w2,w0,w23],[w6,w3,w1,w2,w0,w83],[w6,w3,w1,w2,w0,w5],[w6,w3,w1,w25,w0,w5],[w6,w3,w1,w20,w0],[0xcc000000cc00,w18,w4,w1,w2,w0],[w27,w13,w3,w1,w2,w0,w9],[w27,w4,w3,w1,w2,w25,w0],[w27,w4,w3,w1,w2,w41,w0],[w21,w11,w10,w4,w3,w1,w0],[w21,w11,w4,w7,w3,w1,w0],[w21,w10,w4,w7,w1,w2,w0],[w21,w10,w4,w3,w1,w0,w5],[w21,w10,w3,w1,w2,w0,w9],[w21,w12,w4,w7,w2,w0],[w21,w4,w7,w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 204) (nx := s20_x_5) (decHints s20_P 1987 [0xdf46dbb482610015,0x40e873b3b0e45201,0x61047f44886d84bb,0xbf5b5b40d1b0e46d,0x1b1b440e6b440e83,0x11e40023358d02e4,0x10073b3b2e494f0,0x40f23a4f313bab4e,0x7bd8b1057f7b0fbd,0x2e4b0fab2310013b,0xe40e8ab43b821df,0x25520e0224430fab,0xe3550ee4233e430e,0x42305051e4002250,0xe5001e4aa4e1b0,0xe6b0500ea202e50e,0xe5b2352332350501,0xe6b1e066aa6aa021,0x6aa66aa233006600,0xaa330e6b01e641f0,0xe6b01e63e01e66b0,0xb6e433230e06b004,0xea232e6b441e31e6,0xe62ea2e42322b2b0,0x22b2e602e6b1e401,0x2e30e06e466a422f,0x6e40660e04400226,0x2ea2e40040e6b1e0,0x2e40ea0e6b44a0e4,0x6b30e6231e6b2e43,0x52250e30e52ea32e,0x305aa6b50446b6b,0xb6b550e6b20f5023,0xea50e00efb6bb4f6,0xe07c500e50e1bcb1,0xb22a5537c64d1e61,0x1b0505022a5022b2,0xe53e02330e502e,0x54d2e0400a0f051e,0xa0f004dcbcbaa6b0,0x6e1b6b1e050f5e0,0xe1b3e02330e1b3e,0xe56b6b4bf4e1b0e0,0x60df044020022332,0x56bc0fa566e60dfe,0x2500551b1baa1b1e,0xaa20f1b2ea002233,0xcd0e30047c23052d,0xf2552156133fbfb,0x321e060f60fa2656,0xe31e03e61e3de023,0xe54e26603e601e61,0xb66220442e6b2001,0xe02e21e32e04e25f,0x67f002e7c0660e33,0x7c1e9d0e032f50,0x58e255be21e07c9d,0x6b52fa5e640df42f,0x539e051f0ae3be2a,0x9d54e1b7c59d9d50,0xc6c4f660e57c50e,0xbe2672f62f50e60c,0xd4f1e0c2e6b8e255,0x50df350df2d000c6,0xe00e6b0051efb003,0x556b6bfbfb002020,0xdffb0e6b000e6b0,0x6b01b6b2a00e6b64,0x61f6620602a05a2a,0x23322003e661f5bf,0xd2dfb3e0550440e6,0x3321e00e661fa6a2,0xe50ea2a22ea2262,0x482f4551e07e30e0,0xb5b077f055441e54,0x9e062f2e5b71fed5,0x2e00e4188173b3b4,0xd1ebb4bb4bb4bb4,0x92f4fb2d2d43e00e,0x2dfbbe00d0d481f4,0x8d40e05e47e02dfb,0x40e044002d44fb,0xeadbadb1e31e01e5,0x584f562e32253e01,0x2300552e22e03e50,0x610aa225504403e,0xe03e61e31e01e60e,0xb5b41e5004e62e31,0x454543e5188187f5,0x25118812e51ebb45,0x82f4c5252a6ca6c1,0x3e00e52521881aa0,0xc1e31e00ea8811e3,0xb082f0e4c1ea6ca6,0x2e6b00e530e50e1,0x2d4456b91f055335,0xe51e6aa0e1b0591f,0xe1b2ea0e62250e30,0x502e58d5501be4f1,0xe01e6b5b51f5b3e0,0x21e56b6b97f4e1b0,0xb42f7c0e54401e52,0xba97fa26bf4f02e6,0xf22b6b66052322b2,0x250e32e54e1b5061,0xf50e00e50e053e02,0xf3006055055c4f05,0x66f4f0aa6054d0d4,0x91f1e072fd0f04d,0x59d4e1b62e0a2f0e,0x9d53605f0e629d2e,0xb02e1b6d0f5b2e6b,0x1b1b07c7c0e02e1,0x57c7cb4f04e66b1e,0x1e54e1baa0a62005,0x6b7c504400220233,0x62e04e1b6b15fa0e,0x2e61e57e02260e36,0x22ea002202332e1b,0xe01e6660dfa662a,0xdfa65e37e02262e3,0xe00e62e31e06660,0x2e54e2de325f2e3,0x20e5044003300e20,0x330e504e1b5b0e6b,0xa52f32aa00665e02,0xa40e05f4f6bf440e,0x1e6bdb04ea4e4a,0xa1ba1b1e32e01d04,0xa1ba61e301e1d01e,0xe56e1b2e01b0051e,0x6b05055e02250e32,0xfa2f0e0b2f30e02e,0x7bf5b5b2e1b05050,0xba7f5b1e56b4a1f4,0x6b0442e6bd2fc2f5,0x7f5e40443e5bcd5b,0xb44c7f1e0a2fe2fb,0x4e04e244004406b5,0x6b0022661e04e266,0x42e6b1e26be233fb,0x235fa34433e20e34,0xf22b2b44fbfb7bfa,0x1ea0d7f233fbc7,0x641f45f660e306b,0x81f6b0e64a74f006,0xfa45ea4662c6b6b,0x63e31e00e42ea44c,0x2261e31e00e622fa,0xa6b6b1e0d7f002e6,0x2e01e62324e01e62,0x850dfa500206b6b2,0x2fa1fa2a4a006ba2,0x32f04e200e404a9,0x6c3e05e22e032f1e,0xfed04c4ca252a6ca,0x200fe32e0ed2e071,0x4e21e6b035e6b52e,0x6b6bfbfb0e0440,0xa0e03e6b234e6baa,0x6b8d2e6b0e5a2a2a,0x2e6b554ee7f8e32e,0x20441e6b231e6b02,0xe32e08bf55f1e04e,0x53e0434423e03e4b,0xe22e3050543235e4,0x36e0222e523e3442,0xe50e404431f4462e,0x44200448d42e0440,0x305053e451e06603,0x40e05e420e30664e,0x60e0443e30e0448d,0x2ea44a15f0e43ea4,0x6ca6c1e31e01e400,0x35e071f2e04c4caa,0x56e0102e565f019e,0x2b62001016223050,0xe5b03e5b0e301012,0x2f233235f2f0e370,0x773f7f0e7c01177f,0x337e09bf007703f,0x5b0e0f1]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w21,w4,w81,w3,w1,w2,w0],[w21,w4,w8,w3,w1,w2,w0],[w21,w4,w8,w1,w2,w0],[w21,w7,w3,w1,w2,w0,w9],[w21,w3,w1,w2,w9,w5],[w11,w10,w24,w4,w3,w1,w0],[w11,w10,w3,w1,w0,w9],[w11,w13,w4,w3,w17,w2,w0],[w11,w15,w52,w3,w1,w2],[w11,w15,w4,w3,w32,w0],[w11,w15,w4,w3,w1,w5],[w11,w60,w4,w3,w1,w0],[w11,w34,w4,w3,w1,w0],[w11,w49,w3,w1,w2,w0],[w11,w12,w24,w4,w3,w2,w0],[w11,w12,w4,w7,w1,w0],[w11,w18,w4,w7,w1,w0],[w11,w14,w4,w1,w2,w0],[w11,w14,w4,w1,w2,w5],[w11,w84,w3,w1,w2,w0],[w11,w52,w3,w1,w2,w0],[w11,w4,w3,w114,w1,w2,w0],[w11,w4,w3,w17,w32,w2,w0],[w11,w4,w3,w17,w1,w2,w5],[w11,w4,w3,w35,w1,w2,w0],[w11,w4,w3,w66,w1,w2,w0],[w11,w4,w3,w28,w1,w2,w0],[w11,w4,w3,w28,w1,w2,w5],[w11,w4,w3,w1,0xf0f0ff00f0f0ff00,w2,w0],[w11,w4,w3,w1,w2,w26,w0],[w11,w4,w3,w1,w25,w0],[w11,w4,w3,w1,w113,w0],[w11,w4,w3,w1,w61,w0],[w11,w4,w3,w1,w20,w0],[0xff220000ff22,w4,w3,w1,w2,w0],[0xff300000ff30,w4,w3,w1,w2,w61,w0],[0xff300000ff30,w4,w3,w1,w2,w0],[w62,w4,w3,w1,w2,w41,w0],[w62,w4,w3,w1,w2,w0],[0x8800aa008800aa,w4,w3,w1,w20,w0],[0x88aaaa0088aaaa,w10,w3,w1,w2,w0],[w39,w14,w4,w1,w2,w0],[w39,w4,w8,w1,w2,w0],[w39,w4,w3,w1,w2,w55,w0],[w39,w4,w3,w1,w20,w0],[w99,w3,w1,w2,w0,w5],[0xcc000000cc0000,w4,w8,w1,w0,w5],[w10,0xccf0fc00ccf0fc,w4,w3,w1,w2,w0],[w10,w13,w3,w1,w2,w0,w9],[w10,w49,w3,w1,w2,w0],[w10,w14,w4,w1,w0,w5],[w10,w24,w4,w3,w1,w0,w5],[w10,w52,w3,w1,w2,w0],[w10,w59,w4,w3,w1,w0,w5],[w10,w4,w7,w17,w1,w2,w0],[w10,w4,w7,w1,w0,w5],[w10,w4,w8,w1,w0,w5],[w10,w4,w3,w50,w1,w0,w5],[w10,w4,w3,w28,w1,w0,w5],[w10,w4,w3,w1,0xf0fc00ccf0fc00cc,w2,w0],[w10,w4,w3,w1,w2,w0,w36],[w10,w4,w3,w1,w2,w0,w44],[w10,w4,w3,w1,w2,w0,w126],[w10,w4,w3,w1,w55,w5],[w10,w4,w3,w1,w41,w0],[w10,w4,w3,w1,w86,w0],[w10,w4,w3,w1,w26,w0],[w10,w4,w3,w1,w0,w37,w5],[w10,w4,w3,w1,w0,w5],[w10,w4,w3,w1,w37,w5],[w10,w3,w1,w2,w0,w9,w5],[w10,w3,w1,w0,w9,w5],[w125,w4,w3,w1,w2,w0],[w13,w102,w4,w3,w2,w0],[w13,w12,w4,w7,w2,w0],[w13,w12,w4,w3,w2,w0,w5],[w13,w12,w3,w2,w0,w9],[w13,w4,w7,w3,w1,w0,w5],[w13,w4,w8,w1,w2,w0],[w13,w4,w3,w43,w2,w0],[w13,w4,w3,w17,w2,w0,w5],[w13,w4,w3,w1,w2,w0,w37],[w13,w4,w3,w1,w2,w0,w23],[w13,w3,w17,w2,w0,w9],[w13,w3,w1,w2,w0,w36,w9],[w13,w3,w1,w2,w0,w9,w5],[w15,w34,w4,w3,w1,w2],[w15,w16,w4,w3,w1,w2,w0],[w15,w16,w4,w3,w2,w0],[w15,w112,w4,w3,w1,w2,w0],[w15,w115,w4,w3,w1,w2,w0],[w15,w4,0xaaffaa00aaffaa00,w3,w1,w2,w0],[w15,w4,w8,w1,w2,w0],[w15,w4,w8,w1,w0,w5],[w15,w4,w3,w50,w1,w2,w0],[w15,w4,w3,w32,w2,w0],[w15,w4,w3,w1,w2,w0,w51],[w15,w4,w3,w1,w2,w37],[w15,w4,w3,w1,w2,w36],[w15,w4,w3,w1,w2,w67],[0xff008800ff0088,w4,w3,w1,w2,w0],[0xff008800ff0088,w4,w3,w1,w2,w0,w67],[w76,w4,w3,w1,w2,w0],[w76,w4,w3,w1,w2,w0,w44],[w128,w4,w3,w1,w2,w0],[w60,0xaa00aa22aa00aa22,w4,w3,w1,w2,w0],[w60,w4,w3,w1,w2,w0,w37],[w60,w4,w3,w1,w0,w5],[w60,w3,w1,w2,w0,w9],[0xffaaaa00ffaaaa,w3,w1,w2,w0],[w34,w4,w3,w1,w2],[w34,w4,w3,w1,w2,w0],[w34,w4,w3,w1,w2,w0,w5],[w34,w4,w3,w1,w2,w5],[w34,w4,w3,w1,w0],[w34,w4,w3,w1,w0,w5],[w49,w70,w3,w1,w2,w0],[w49,w7,w3,w1,w2,w0],[w49,w3,w1,w2,w26,w0],[w49,w3,w1,w2,w0,w5],[0xccccccc0ccccccc,w4,w1,w2,w0],[w70,w4,w3,w1,w2,w26,w0],[w118,w4,w3,w1,w2,w0,w5],[w72,w40,w3,w2,w0],[w72,w3,w1,w2,w0,w5],[w72,w3,w104,w2,w0],[w12,w16,w4,w7,w2,w0],[w12,w24,w4,w7,w2,w0],[w12,w24,w4,w3,w2,w0,w5],[w12,w4,w7,w1,w2,w0,w23],[w12,w4,w7,w1,w2,w0,w5],[w12,w4,w7,w1,w0,w5],[w12,w4,w8,w1,w2,w0],[w12,w4,w8,w1,w2,w0,w5],[w12,w4,w3,w2,w82,w0],[w12,w4,w3,w2,w41,w0],[w12,w4,w3,w2,w0,w36],[w12,w4,w3,w2,w0,w44],[w12,w7,w1,w2,w0,w9],[w19,w4,w8,w1,w2,w0],[w19,w4,w8,w1,w2,w0,w5],[w19,w4,w8,w2,w0],[w19,w4,w8,w2,w0,w5],[w19,w4,w3,w1,w2,w0,w5],[w19,w4,w3,w2,w0],[w19,w4,w3,w2,w0,w5],[w75,w4,w3,w2,w0],[w40,w29,w4,w2,w0],[w40,w4,w7,w1,w2,w0],[w40,w4,w7,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 204) (nx := s20_x_5) (decHints s20_P 1859 [0x2310011231231231,0x5b88100145b2e400,0x1e5b2351e5b75f3e,0xe430e41e0e0f0042,0x4335e4f2fe0f0333,0xe61e0108f22004,0xf0619b3603e60066,0xc13318f31603e613,0x2e0113e00e1016e0,0x10e32e12e66e00e1,0x2e4000e11e0118f3,0xe01e4002242e30e0,0xc152285f2abf0040,0xefc000e1004e1f,0xe10028f01001e1,0xe41e00e13e5b011e,0x117e01007710e3b3,0xe401e184bb002e10,0x1e4002242e30e02,0x262e30e02e40040e,0xb2b10660e05e4002,0x2463346338f22b52,0x23b3b102322b2baa,0x10e338f33122e323,0xa0e4a4e610010023,0x110e2b10022e12e,0x222e170f70f6e01,0x16caa10e0111e010,0x111e01007310e33e,0x1e023325e50e11e0,0xe40e81e0210402e5,0xe41e0240e1440e02,0x3448bbbb40266202,0x220240e1441002e4,0xb70df0ebb4bb0e40,0xe6c80e468f58f48f,0xe8733778f180e01,0xc0e6c80f80f08bbf,0xe5001e1b886c4c4,0xe80f1e00e53e0233,0xe400e3d3b3b4110,0xb43e14414411e80f,0x111e400ee40df5b5,0x8250260100e1b1e5,0x733778f180080e18,0xe6c1108bbf03e4c7,0x5e17e4886c4c4c0,0x3f8005e11e013e30,0x3055b21000e1002,0x1b3e02e74e1b5023,0xe016e0880080e00e,0xe02334e1b95f8310,0xf1b50e06c001e6b5,0xf00e1fd100181ba5,0x100e64d60b8100b5,0xb50fcb23f810e06e,0x30010037fd1100ec,0x134232bb08101012,0xf4187701b631df44,0x5f0ecb13b440531d,0xe76e1b10012e0cbb,0xdf773e1b570df885,0x1b3e04e1b68f8670,0xe0881e05e780e00e,0x15e02e10cba0fcb5,0x2e042e8001e1000e,0x1e02ecb02ecb6056,0xcb0cbcbf2f002ecb,0x223325e501b1b60,0xb1b51b551b2e5110,0x12e0c2210e2aa3d1,0xe3b10e7c0e10e30e,0x7cfc88f0e71778b0,0xd5f223a4f11c5f11,0xc3351e2552271c5f,0x3362e0cc50df20c0,0xfc50dffcfcc50df2,0x7c5f38b8b122c50d,0x33f0440e83e14554,0xe2abe5f0eab0e1cd,0x33110e788f778e32,0x30028b7e5f43f1e4,0x3622321604400432,0xca50df23353f321e,0xe3a50dfa50df0c0,0x3343f9ca50df0e36,0x33f0e300432200e2,0x13f604e63dc43fdc,0x23b3b1e0111e32e0,0x6228b8b223b3b225,0xc0e10c1e1220c1e,0x22b2622b2b0111e,0x12c2c622b2522b2b,0xb01e198f400e51e0,0xe01102e1000e11e5,0x510e0a8f5b003e10,0xe623b20960df0172,0x64428b8b31e12232,0x61130e8b3310e32e,0x32e13e010102c112,0xe01e8b0c8b8b342e,0xf2c2e102b2b00220,0x1101001850df850d,0x23321e12c2c0e082,0xe120442c60f1e144,0xe0820e460f60f2c0,0x44200210012c2c0,0x60df88060df2c022,0x63f6c0df860df2c0,0x60df2c12344860df,0x44860df060dff5f0,0x1fb8f1e17e3b2552,0xe00e40e182544113,0x321e010e0446e040,0xe60f001e60f3e023,0xbe3be0de660f0e01,0xe6dbf33cbf1e11e6,0xce6be31e01e69e1d,0xe1017e36e041f0,0xe10010145f60e10e,0x6f73f83e11e61e00,0x5e31e046640e3880,0x1e11e004fe31e0,0x2e30e044ebf401e4,0x3e02e21e33e03e21,0x1e1b003e1b0020e3,0xe1b1e71e02e70e3,0x26f16f2e03e20e0,0x4c8f40e05e4be32e,0xfe540e0443e30e04,0x11012010e2be30a,0xbe3de50440e8fd8f,0x13e3005e15e4be1,0x17119e3be0de511e,0xb2e3c5709f711f8f,0xe70e183f117c578,0xc75519f575793f75,0x51e1b39ffcfc29ff,0x36f21fcf0f71b1b5,0x9ffbf75f0f522b1f,0x1700f00f559f04,0x17bcc5fbc030cf08,0xcf0f79f0e01069f0,0xbdbc1e083fbc00b,0xe51e04e100e501,0xab44018002e10e31,0x1e232e7b0fab00ab,0xe30e71137703f0e3,0x50df0e27789f6e71,0xdfe50df0e2e50dfe,0x1cf0e729ffc72e50,0xf6e0c48fb1f0e711,0x118b8b220c0c131d,0x235e729b9b30ca4f,0xed50df272231df0e,0x1f2e739f0e8c0e21,0xfcfc0e50776c0dfb,0x55006efc0e3550e0,0x4403e15b5b2e50e0,0x3e11eab55c2f2e50,0xb44018ab75fab2cf,0xb30fab56f746faba,0xcfc1f1e1abab2e5a,0xf1e55e16e0df12f3,0x14cfabab6e13e5d2,0xa3f5cf30fab6d0df,0xe199f1151b51be2f,0x1a8f1a8f0e17a9f0,0x7ab46fab0330030e,0x122550afe2ab2ab7,0x66f2ab216cf1abbe,0x199f115252b2fb9f,0x2110e0c0e17a9f5e,0x6fe7be1225508fe,0x7c2e5003e17e06e1,0x1e17e52e5b06e17c,0xe10e551f9e50e5b0,0xe1b3f4]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w40,w4,w3,w2,w0],[w40,w4,w3,w2,w0,w5],[w40,w3,w105,w2,w0],[w40,w3,w2,w0,w9],[0x3030ff303030ff30,w4,w3,w1,w2,w0],[0x30b030b030b030b0,w4,w3,w2,w0],[w122,w4,w53,w3,w0],[w122,w4,w3,w2,w0],[w16,w18,w4,w7,w2,w0],[w16,w73,w4,w3,w1,w2,w0],[w16,w73,w4,w3,w2,w0],[w16,w4,w7,w3,w1,w0,w5],[w16,w4,w7,w3,w0,w5],[w16,w4,w3,0xcf0f0000cf0f0000,w2,w0],[w16,w4,w3,w1,w2,w0,w23],[w16,w4,w3,w1,w2,w0,w5],[w16,w4,w3,w2,w0],[w16,w4,w3,w2,w0,w93],[w16,w4,w3,w2,w0,w23],[w16,w4,w3,w2,w0,w5],[w16,w3,w1,w2,w0,w9],[w16,w3,w2,w0,w9],[0x30f0f0f030f0f0f0,w4,w3,w2,w0],[w29,w33,w1,w2,w0,w9],[0x3300332233003322,w4,w3,w1,w2,w25,w0],[w124,w4,w3,w1,w2,w0],[w124,w3,w1,w2,w0],[0x3330330033303300,w4,w1,w2,w26,w0],[w18,0x7700770077007700,w4,w1,w2,w0],[w18,w4,w7,w1,w2,w0,w23],[w18,w4,w7,w1,w2,w0,w5],[w18,w4,w7,w1,w0,w5],[w18,w4,w7,w47,w2,w0],[w18,w4,w111,w1,w2,w0],[w18,w4,w8,w1,w2,w0],[w18,w4,w8,w1,w2,w0,w5],[w18,w4,w3,w1,w2,w0,w87],[w18,w4,w3,w1,w2,w0,w51],[w18,w4,w3,w1,w2,w51],[w18,w4,w1,w2,w0,w67],[w18,w4,w1,w2,w0,w23],[w18,w7,w1,w2,w0,w9],[w18,w3,w1,w2,w9,w5],[w95,w4,w3,w1,w2,w0,w51],[w95,w4,w1,w2,w0,w51],[w14,w119,w1,w2,w0,w5],[w14,w57,w4,w1,w2,w0],[w14,w59,w4,w3,w1,w2,w0],[w14,w59,w4,w1,w2,w0],[w14,w4,w33,w1,w2,w0,w5],[w14,w4,w89,w1,w2,w0,w5],[w14,w4,w7,w1,w2,w0,w5],[w14,w4,w7,w1,w0,w5],[w14,w4,w8,w1,w2,w0],[w14,w4,w8,w1,w2,w0,w5],[w14,w4,w46,w1,w2,w0,w5],[w14,w4,w28,w1,w2,w0,w5],[w14,w4,w1,w30,w2,w5],[w14,w4,w1,w2,w0,w5],[w14,w4,w1,w20,w0,w5],[w14,0xbbbbbbaabbbbbbaa,w1,w2,w0,w5],[w14,w1,w2,w0,w9],[w14,w1,w2,w0,w9,w5],[0x3333aaaa3333aaaa,w3,w1,w2,w0],[0x3333cccc3333cccc,w4,w1,w2,w0],[w88,w4,w3,w1,w2,w0],[w88,w4,w3,w1,w2,w0,w5],[0x33cc33cc33cc33cc,w4,w1,w2,w0],[w73,w3,w1,w2,w9],[w109,w4,w7,w1,w2,w0],[w109,w3,w1,w2,w9],[0x3f3f3f003f3f3f00,w4,w3,w1,w2,w0,w5],[w112,w4,w3,w1,w2,w0,w5],[0x55ff44cc55ff44cc,w4,w3,w1,w2,w0],[w120,w4,w3,w1,w2,w0],[w115,w4,w3,w1,w2,w0,w5],[0x7777000077770000,w4,w3,w1,w2,w5],[0x7777770077777700,w4,w3,w1,w2,w0],[0x8800aaaa8800aaaa,w7,w3,w1,w2,w0],[w119,w3,w1,w2,w0,w5],[w84,w3,w1,w2,w0,w5],[w107,w22,w1,w2,w0],[w107,w3,w1,w2,w0,w5],[0x88ff888888ff8888,w4,w3,w1,w2,w0],[w24,w4,w7,w3,w1,w0,w5],[w24,w4,w8,w1,w2,w0],[w24,w4,w3,w43,w2,w0],[w24,w4,w3,w1,w2,0xff00ffccff00ffcc,w0],[w24,w4,w3,w1,w2,w71,w0],[w117,w4,w3,w1,w2,w0],[0xa0eca0eca0eca0ec,w4,w3,w1,w2,w0],[0xa0ffa0a0a0ffa0a0,w4,w3,w1,w2,w0],[w57,w4,w3,w1,w20,w0],[w52,w7,w3,w1,w2,w0],[w52,w3,w1,w2,w0,w5],[w123,w4,w3,w1,w2,w20,w0],[w123,w4,w3,w1,w20,w0],[w64,w4,w8,w1,w2,w0],[w59,w4,w7,w3,w1,w0,w5],[w59,w4,w8,w1,w2,w0],[w4,0xaaee00ccaaee00cc,w3,w1,w2,w0],[w4,0xbb33aa00bb33aa00,w3,w1,w2,w0],[w4,w33,w7,w1,w0,w5],[w4,w89,w3,w1,w2,w0,w5],[w4,0xc0c0f0f0c0c0f0f0,w7,w1,w2,w0],[w4,w106,w3,w1,w2,w0,w5],[w4,w7,0xcc00fcf0cc00fcf0,w3,w1,w2,w0],[w4,w7,w22,w1,w0,w5],[w4,w7,w8,w1,w0,w5],[w4,w7,w3,w28,w1,w0,w5],[w4,w7,w3,w1,w91,w2,w0],[w4,w7,w3,w1,w2,w82,w0],[w4,w7,w3,w1,w2,w26,w0],[w4,w7,w3,w1,w2,w0,w44],[w4,w7,w3,w1,w41,w0],[w4,w7,w3,w1,w86,w0],[w4,w7,w3,w1,w26,w0],[w4,w7,w3,w1,w0,w23,w5],[w4,w7,w3,w1,w0,w5],[w4,w7,w3,w47,w0,w5],[w4,w7,w43,w1,w2,w0],[w4,w7,w50,w1,w2,w0],[w4,w7,w1,w63,w2,w0],[w4,w7,w1,w2,w61,w0],[w4,w7,w1,w2,w55,w0],[w4,w7,w1,w2,w92,w0],[w4,w7,w1,w2,w20,w0],[w4,w7,w1,w20,w0],[w4,w94,w3,w1,w2,w25,w0],[w4,0xcc00eeaacc00eeaa,w3,w1,w2,w0],[w4,w53,w3,w1,w0,w5],[w4,w53,w3,0xfcf0fff0fcf0fff0,w0],[w4,0xcc80cc80cc80cc80,w3,w1,w2,w41,w0],[w4,0xcc88cc00cc88cc00,w3,w1,w2,w86,w0],[w4,w42,w3,w1,w2,w26,w0],[w4,w42,w17,w1,w2,w26,w0],[w4,w42,w17,w1,w2,w0],[w4,w42,w1,w2,w26,w0],[w4,w42,w1,w2,w0],[w4,w22,w3,w1,w2,w41,w0],[w4,w22,w3,w1,w2,w0,w87],[w4,w22,w1,w2,w0,w67],[w4,w22,w1,w2,w0,w23],[w4,0xcccc00c0cccc00c0,w3,w1,w2,w0,w36],[w4,w81,w1,w2,w0,w31],[w4,w45,w1,w2,w0,w31],[w4,0xcccc8080cccc8080,w3,w1,w2,w0,w44],[w4,0xcccc8800cccc8800,w1,w2,w0],[w4,0xcccc8800cccc8800,w1,w2,w0,w51],[w4,w8,w3,w28,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 204) (nx := s20_x_5) (decHints s20_P 2180 [0x525e3ae12e008fe2,0xe011e05e1b3f1052,0xe37e06e18e5de311,0x2e51e02e53e07e5a,0xabf1e0be14455250,0xfe2001e11e0360df,0x72e13e79e1225508,0xe21e16e625f9e61e,0xe710e79e122660af,0x562f552e1c9f1710,0x8b023b01d9f1c3f1,0x8b266773b3b2258b,0xc2e1220c2e50e8b2,0xf1bc01e13e0c7e60,0x672f683f1bcbc783,0x7cf0e1d9f10e0c11,0x58b0e23e8b0e2117,0x400421e8b4e0c1e2,0x1033003b23b25504,0x5508fe23b23b2bc7,0x28cf0e8b2e79e122,0xb8b220e8b10e712e,0x5e5c4f0e58b23b28,0x21bc5e1c3f3e5c3f,0xf4e12e6d4f68b23b,0x3e5110e0c0e179c,0xdf21e67e504400e6,0xe61e5221e50c2460,0x6e602fe50c28cf21,0xe50335ee00afe2,0xe5002edd05b31df5,0x2332be0800126501,0x2e661f6fb1e05e6,0xe661fa6a2d2dfb5e,0xbabae06fb2d6ce01,0x700cf0df88350dfa,0x1e14e250df3e05e,0x76fdb3e3ddb44110,0x1800115bc3f5b511,0x1e5b0acf0e01003d,0xbd9f5b00d3f0cb11,0xbbcf15b5b510e015,0x11e5b52e186f10e5,0x2440edb551e5b0e7,0x1db552e178f180f2,0x10e9f500e500441e,0x1e54e123f12e5b0,0x1f1184bb1e102e10,0xdb41b6bbf26100d,0xdb01f11f9f263710,0x22440edb01f20140,0xb42e1d60dfd60df1,0x3e1db01f101f01fd,0xbdb2e4aa4114e0db,0x114e01e104040e0d,0x5b0503e11e4e3f44,0xf50e03d3df3f3d5b,0xb5500e3f0500e5e4,0x50e0d3f03d555b5,0xd0dd001f0661e30e,0xd1f001f01f00d3f3,0x1f01f3301f01f055,0xe1f9f2601f01f000,0x96f4bb101db40db1,0x4bbbb40e1dbdba6f,0x760df0e4040edb2e,0x40110100e13b440e,0xe4701df44b6f42e0,0xf040e044003b4473,0x40e173b3b4414e0a,0x16c26101043e3d1e,0xf4bb1bbbb0c6f100,0x173b3b0e4c6fe1,0x40e10e4bbbb1e401,0xb73b441d6f1af3b4,0x81e0109cf11f183,0x6dcbc6f0010e01af,0xb73b71e07cfccfcb,0x44b6f400e500103,0x5e123f100d6f5b5b,0x7710e3b110014bb,0xa9f11f184bb01ae,0x1f11fab370df110e,0xe08873f83e10e041,0x1001e11f1e400112,0xf0023f8080e011e0,0xe8003b887dcf88e1,0xdfc60df0e040801,0xb003bbbbb75ebbc6,0xf0d03fe0bb0e0bbb,0xd1e03ddccc3d141d,0x4e00d02e0d1e03e0,0x4dc0e40540241df4,0xe54e40e01e400cc4,0x9e34e01e54e002f,0x5200fe314511e3de,0xf11e01ce31e01e45,0x1001ecf114e01128,0x73b02e6b4f9e6de,0x100be6ce5de00e10,0xe51e1e6f10701,0x7e5be00e5b01e1,0xb1f6f106e52e32e5,0xe11e42b7712b3323,0x160f60f45e123321,0xe4002233510013e4,0x44712b44295ff1f4,0x41e303e1220e10e0,0x1223321e0d0e103e,0x40e14410d0d0e44e,0x3e02250e34e54e1b,0x60e41e00e50e05,0x20e044b6f42e01e4,0xe06e40e044002b44,0x443e30e044e9f40,0x1e1ee07e1d3e040e,0xe11e02e6000e65e0,0x11e0108b8b442002,0xdf2c6e1223328e0,0x1f04f1e01b60dfb6,0x40188154e1b7f0ff,0x440e1b550e40e51e,0x357733289f0e30e2,0x12e793f770ea0e25,0x4344552188152100,0x43e61e408e61002e,0xe54408f685f270df,0xe31b0e5044010019,0xc02e2c411e310014,0xdf2c3750df750df2,0x10e2af33750df750,0xf9faa17331e16c6c,0x6c4c6c6c0e4c6c01,0xe31e1b003e1b0af1,0x66007c7c3e02260,0xe04498f40e05e41e,0xe851001601e83e30,0x73371000e6c407f1,0x6c0e4c6c01f9f0ea,0x8d500af07f6c4c6c,0x554ebb881e5b01e5,0x881bb5b5b4e1bc6f,0xb1b0e4bbbb443ebb,0xc4e0223322e02e51,0xb4c110e4c2edb2e4,0xaf123321edb00ed,0xe00ecb91fcb5e11e,0x1100e13bf6f0e10,0x5b3b20d6f1af1331,0xb01e75b00880e70e,0x51b3b2013b3325b5,0x4e11e0f7f117732,0x8fecf0e5bb3f5b1e,0x2ecba2fcb10e5b2,0x11e0199f46f0e11e,0x1017700fa5f700e,0x87731703f77351b0,0xf441342301bbb201,0x1b104f7701739ffc,0x7729f5e73e1b664e,0x658f04f870df771b,0xe07c7c0e02e1b00e,0x17f77002e7bc2885,0x1100110061e01e7,0xe00e10e010e02e10,0x1bc116d0f6bcbc10,0xe15b1bc1560df13,0x93f0011bcbc3bccf,0x9f5b5b59f0e5b,0x5b0e0880111e049f,0x7e17c0e53e5b88f,0x567f2e51fd78b110,0xb4e1fbf1e7f8f70e,0xfc169f008b8b9bf8,0xe0185e72efc32f0e,0x5f01000b01705e13,0x5bbcf5b577f51e0b,0xacf1e0b1770e01e1,0x1002e3ded1e3d1e1,0xecb10e01801e7188,0xb0cb8807f75b5b70,0x5bcbcb71f82ff3fc,0x76f00e7c9f75b86f,0x1b621183e5b88701,0xe60e52e930df0880,0xe6aa4e677334e1b2,0x2e13e03e12e6000,0xfe33e19e36e12e30,0xf1e761bc70df6201,0xe730e80e0230e81c,0xe016f3af00e817f1,0x6f7c7c505075b710,0xb01721df0e00e7c2,0xe0775b001881e75,0xdfab55f4af5851b,0x12e03eab1e017f5e,0xb01e1ce58bfde501,0x22b1d1d260e11e5,0xb44601b1bbf0df88,0x554003710db22b01,0x1e1db45e01d1d2e4,0x33e165f4002e51e0,0x165f011e400110e7,0x100e14e4554001e,0xf1e7351b4431e1db,0x2e1d3e1770e4a70d,0x2fe11d1d1e5112e5,0x3e1f60df44f50df0,0x44540e1d2e4bbbb4,0xef50df042e11d1d,0x1230106e1f60df44,0x10]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_d_6_3 : List (List Nat) := [[w4,w8,w17,w1,w2,w0],[w4,w8,w17,w1,w2,w0,w5],[w4,w8,w28,w1,w2,w0],[w4,w8,w28,w1,w2,w0,w5],[w4,w8,w1,w30,w0,w5],[w4,w8,w1,w2,w0],[w4,w8,w1,w2,w0,w23],[w4,w8,w1,w2,w0,w31],[w4,w8,w1,w2,w0,w5],[w4,w8,w1,w2,w0,0xffffffccffffffcc],[w4,w8,w74,w2,w0],[w4,w8,w74,w2,w0,w5],[w4,0xcccccc0ccccccc0c,w1,w2,w0],[w4,0xcccccc0ccccccc0c,w1,w2,w0,w5],[w4,0xcccccc44cccccc44,w1,w2,w0,w5],[w4,w3,0xccfc00f0ccfc00f0,w1,w2,w0],[w4,w3,0xccffcc00ccffcc00,w1,w2,w0],[w4,w3,0xccffcc00ccffcc00,w1,w2,w0,w5],[w4,w3,w108,w1,w0,w5],[w4,w3,w56,w1,w2,w0],[w4,w3,w56,w1,w2,w0,w5],[w4,w3,w114,w1,w2,w0,w5],[w4,w3,0xdd00dd00dd00dd00,w1,w0,w5],[w4,w3,0xeca0eca0eca0eca0,w1,w2,w0],[w4,w3,0xececa0a0ececa0a0,w1,w2,w0],[w4,w3,0xeeaacc00eeaacc00,w1,w2,w0],[w4,w3,w50,w1,w2,w55,w0],[w4,w3,w50,w1,w2,w0,w37],[w4,w3,w50,w1,w2,w0,w5],[w4,w3,0xf030f0f0f030f0f0,w2,w0],[w4,w3,w17,w2,w41,w0],[w4,w3,w17,w2,w0,w36],[w4,w3,w17,w2,w0,w44],[w4,w3,w17,w2,w44],[w4,w3,0xf0f000a0f0f000a0,w2,w0],[w4,w3,0xf0f000c0f0f000c0,w1,w2,w0,w37],[w4,w3,w32,w1,w2,w0,w5],[w4,w3,w32,w2,w0],[w4,w3,w32,w2,w0,w36],[w4,w3,w32,w2,w0,w5],[w4,w3,0xf0f030f0f0f030f0,w2,w0],[w4,w3,w35,w1,w2,w0,w5],[w4,w3,w127,w1,w2,w0,w23],[w4,w3,w66,w1,w2,w0,w5],[w4,w3,w28,w1,w30,w2,w5],[w4,w3,0xf0f0f030f0f0f030,w1,w2,w0,w5],[w4,w3,0xf0f0f050f0f0f050,w1,w2,w0,w5],[w4,w3,0xf0f0f0c0f0f0f0c0,w1,w2,w0,w5],[w4,w3,w1,0xf0fc00ccf0fc00cc,w2,w0],[w4,w3,w1,w91,w2,w0],[w4,w3,w1,w54,w0,w5],[w4,w3,w1,0xff00a000ff00a000,w2,w0,w44],[w4,w3,w1,w103,w0,w5],[w4,w3,w1,w2,w25,w0,w31],[w4,w3,w1,w2,w101,w5],[w4,w3,w1,w2,w55,w5],[w4,w3,w1,w2,0xff3fff00ff3fff00,w0],[w4,w3,w1,w2,0xff5fff00ff5fff00,w0],[w4,w3,w1,w2,0xff77ff00ff77ff00,w0],[w4,w3,w1,w2,0xffa00000ffa00000,w41,w0],[w4,w3,w1,w2,0xffa0a0a0ffa0a0a0,w0],[w4,w3,w1,w2,0xffcfff00ffcfff00,w0],[w4,w3,w1,w2,0xffddff00ffddff00,w0],[w4,w3,w1,w2,0xfff0ff30fff0ff30,w0],[w4,w3,w1,w2,w0,0xffff00c0ffff00c0],[w4,w3,w1,w2,w0,w37],[w4,w3,w1,w2,w0,w93],[w4,w3,w1,w2,w0,0xffff3f00ffff3f00],[w4,w3,w1,w2,w0,0xffff44ccffff44cc],[w4,w3,w1,w2,w0,0xffff5f00ffff5f00],[w4,w3,w1,w2,w0,0xffff7700ffff7700],[w4,w3,w1,w2,w0,0xffffc000ffffc000],[w4,w3,w1,w2,w0,w23],[w4,w3,w1,w2,w0,0xffffcc44ffffcc44],[w4,w3,w1,w2,w0,0xffffcf00ffffcf00],[w4,w3,w1,w2,w0,0xffffdd00ffffdd00],[w4,w3,w1,w2,w0,w126],[w4,w3,w1,w2,w0,0xffffff30ffffff30],[w4,w3,w1,w2,w0,0xffffff88ffffff88],[w4,w3,w1,w2,w0,w90],[w4,w3,w1,w2,w37,w5],[w4,w3,w1,w2,w36,w5],[w4,w3,w1,w2,w67,w5],[w4,w3,w1,w2,w51,w31],[w4,w3,w1,w25,w0,w5],[w4,w3,w1,w113,w0,w5],[w4,w3,w1,w61,w0,w5],[w4,w3,w1,w20,w0,w5],[w4,w3,w47,w2,w0,w23],[w4,0xcccccceeccccccee,w1,w2,w0,w5],[w4,0xccccccfcccccccfc,w1,w2,w0,w5],[w33,w3,w1,w2,w0,w9,w5],[w106,w3,w1,w2,w0,w9],[w7,w3,w1,w0,w9,w5],[w53,w3,w1,w0,w9],[w45,w3,w35,w1,w2,w0],[w45,w3,w1,w2,w25,w0],[w121,w3,w1,w2,w0],[w8,w3,w1,w2,w0,w9,w5],[w8,w1,w2,w0,w9],[w8,w1,w2,w0,w9,w5],[w3,0xccff88aaccff88aa,w1,w2,w0],[w3,w105,w104,w2,w0],[w3,w50,w1,w2,w0,w9],[w3,0xf0c0f0c0f0c0f0c0,w1,w2,w0,w9],[w3,w17,w1,w2,w9,w5],[w3,w32,w1,w2,w0,w9],[w3,w32,w2,w0,w9],[w3,w35,w1,w54,w2,w0],[w3,w66,w1,w2,w0,w9],[w3,w28,w1,w2,w0,w9],[w3,w28,w1,w2,w0,w9,w5],[w3,w1,w100,w2,w26,w0],[w3,w1,w54,w2,w25,w0],[w3,w1,w116,w2,w0],[w3,w1,w2,w61,w0,w9],[w3,w1,w2,w20,w0,w9],[w3,w1,w2,w110,w0,w9],[w3,w1,w2,w71,w0,w9],[w3,w1,w2,w26,w0,w9],[w3,w1,w2,w0,w37,w9],[w3,w1,w2,w0,w36,w9],[w3,w1,w2,w0,0xffff88aaffff88aa],[w3,w1,w2,w0,w9,w85],[w3,w1,w2,w0,w9,w23],[w3,w1,w2,w0,w9,w83],[w3,w1,w2,w9,w85],[w3,w1,w2,w9,w23],[w3,w1,w2,w9,w31,w5],[w3,w1,w20,w0,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 204) (nx := s20_x_5) (decHints s20_P 1909 [0xf0e0440c8f045050,0x80e5b2cf5b01e21d,0x4bb1e5be5f5b0018,0xf445450e4e8f014f,0x56fab0abab1c7f5a,0xb744880110188144,0xbf41e02e11e04aba,0xb01e1ce58dde544e,0x2e13e40e50e11e5,0xe5005e15b4424f0e,0x3e15b00b21df0104,0xe11eab002e13e4,0x94f00e11e400110e,0xab1e10e015b006af,0x9e1ab0e5a7f5e53e,0x7f7afabab0e12e5b,0x11f0e1ab151b51bb,0x110e5b0e15eab11f,0xe41e102fe71e2de5,0xe80e11eab007e13,0x12b442007e13e411,0xee1335252110e80e,0x2e1002e633110e30,0x15e0773320110010,0x1e10e60011e00e,0x6f525210220e00e1,0xf5b1e00eab0e0ab3,0x11ab66f0eab100c,0xab79f10abd5fab4e,0xb4450540fab00110,0xb3e00e10e00e6002,0x3e62e930df0e51e8,0x4407e6719f75e1b,0x51b52e36e5970df7,0xe31881550e08e1b5,0x54e0773325e03e53,0x773b0531df023b22,0x3071fd3b2044004,0x5e0ae14e0de58830,0xb50dfb50df0e21e7,0xe72b50dfb50df0e2,0x3353f30e2440e2b4,0xe721e349b42e0c22,0x70e31e23e740df21,0x463f434432b4334e,0xe22e740df2e29e74,0xf44331df2b00fe71,0xe6de73e27e69e7f5,0x428b0e3047164431,0xe41e1de73e2de634,0x3e40e6226e8b6e73,0x18b8b2338b4747e1,0x1de73e2de5110e31,0xb667787fa235f01e,0xf44324f741df22b2,0x23b3b1120b21df34,0x40df24430077106f,0x306af44366773bfb,0x3e052528af744311,0x5200f77e078af1e7,0x2e01721df0e70052,0xf770e00f7700a5f,0xe40e145ea47e070,0x6331df622f230e41,0xdf014e00e13e0448,0xe38800100162850,0xe1b5f10e08180e01,0xe052521000e10e03,0x43e07e3b4e1e6f10,0x4e15e49e33e03e,0x636622f8843269e3,0x63e301012af2e34e,0xe80e052520e301e,0x5e53e49e31e0180,0x7e72e10e01e29e3,0x5e1be73e20e51e,0x6e73e45e134427e5,0x4e13e4222e8b3e24,0x3e14e45545e13e3b,0x3e13e40e63e13442,0xe41e642e11e8b442,0xb442042e14116603,0x19e73e20e52e11e8,0x2e1004e5000e55e,0xe40e511e01e8b442,0x3e1344243e140e13,0xb44205e11e6000e6,0x3e15e40e511e01e8,0x73e411e01e8b4420,0x1401e4002201017e,0x5e14e40e034412e0,0xebb4bb1e41344204,0x4fb1f470df1e432,0x50df544040101418,0x10042e1440e831e9,0xe88ba4f8b2e10e8,0x442e30e400e4244,0xe140e124e4bbbb40,0xb42e10040e12b440,0xe1224140e12e4bbb,0x2ea44110e43ea44,0x2b404ecb1e01e40,0x70f70f0011e01e80,0x1e01e80022002e80,0x800e8cbcb886c001,0xf3e13e30e08823f,0xf3e505f0e500f0,0x13e00f5b3e15b2e1,0x2e0110e01e41e05e,0x41e0401e8002b442,0x3b4422e0110e01e,0xbcbcc44504401e80,0x6001e61e01e64e0c,0xe6004ecb2066001e,0xe02ecbd3f2e0cb00,0x66e005fe6066e0f0,0xb03e2b604e61e02e,0x7f0e20aa5bfa20e2,0x22b5522b2aafbfb9,0xea2e6baa0a8e6baa,0x30e0acac01ea1e20,0xe4f6e00ea1ba1b1e,0xcb00600b9fae37e0,0xdd04fe5044d1f4cb,0x4403e52e5b33f5b,0xcbcba3f7af58d2e5,0xf0e414f0e044d1f4,0xe4001e40dd5b445a,0x665e0b31df03e65,0xfe55e01e6009e63e,0x31e5fc4e5be30e,0x29af29af1e504433,0xdd0e00edd3e02252,0xcc22cccc5520e02e,0x14f35f35f1e020,0xf43f3d8f035f0633,0x35f35f340e335f35,0x60e305e65edc2200,0xe61edc223e61e35e,0x2ee634437e61e0c1,0xb0e22b2b22a4bfa2,0x20ea22b0ea366222,0x550df550df3e01ea,0xdf005502062cc200,0xf3200cc02231e550,0xdfb40df050523334,0x1eb40df4e30e2b40,0x360dc5af23323323,0xbe22e053af0e00e4,0x1ea22aa4e26b67e0,0xe01e622fa69e3de0,0xf70f2e0fc1e0fc6,0x1e070f70f3530e27,0x201e70f1e070f70f,0x4c2e03d2e0f3f3d0,0x1e4c3e04c4c5e34c,0xecc2e54c01e4c1e0,0x1e54eccdddd1e50,0x2e500550221e5044,0x55001e51e3550e0,0xe054af0e0501e51e,0x2f02f3e302f02f2,0xe02f1e002f02f1e0,0xe4344200e43e0201,0x505340c34e43e00,0xe30640e353f3344,0x6e6ce04e43e30e4,0x550e309e520ee61e,0x5e4b8f4460442e0,0x255044005e5e3f3e,0x5056636e45e6344,0xfe55e42e62e36633,0x1e51ecc2e52ecc02,0xf7e6e3f06fe52ecc,0xbe6770df44741d,0x4434434f2e40e044,0xf3f3e0553e42e06,0x1e02e4c6e32e4c6e,0x4c02e4c]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ (s20_d_6_1 ++ (s20_d_6_2 ++ s20_d_6_3)))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 (LevelN_append s20_l_6_1 (LevelN_append s20_l_6_2 s20_l_6_3)))
def s20_x_6 := toC16 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6 : 580 = s20_d_6.length := by decide +kernel
def s20_d_7_0 : List (List Nat) := [[w65,w4,w3,w1,w2,w0,w5],[w69,w4,w3,w1,w2,w0],[w69,w4,w3,w1,w2,w0,w5],[w48,w4,w3,w1,w2,w0],[w48,w4,w3,w1,w2,w0,w5],[w6,w27,w4,w3,w1,w2,w0],[w6,w27,w3,w1,w2,w0],[w6,w21,w3,w1,w2,w0],[w6,w11,w4,w3,w1,w2,w0],[w6,w11,w3,w1,w2,w0],[w6,w10,w4,w3,w1,w2,w0],[w6,w10,w3,w1,w2,w0],[w6,w13,w3,w1,w2,w0],[w6,w15,w4,w3,w1,w2,w0],[w6,w15,w3,w1,w2,w0],[w6,w12,w3,w1,w2,w0],[w6,w29,w4,w3,w1,w2,w0],[w6,w29,w3,w1,w2,w0],[w6,w18,w4,w3,w1,w2,w0],[w6,w18,w3,w1,w2,w0],[w6,w4,w7,w3,w1,w2,w0],[w6,w4,w22,w3,w1,w2,w0],[w6,w4,w3,w1,w30,w2,w0],[w6,w4,w3,w1,w2,w38,w0],[w6,w4,w3,w1,w2,w0,w31],[w6,w4,w3,w1,w2,w0,w5],[w6,w33,w3,w1,w2,w0],[w6,w7,w3,w1,w2,w0],[w6,w22,w3,w1,w2,w0],[w6,w45,w3,w1,w2,w0],[w6,w3,0xcccceeeecccceeee,w1,w2,w0],[w6,w3,w46,w1,w2,w0],[w6,w3,w17,w1,w2,w0],[w6,w3,w35,w1,w2,w0],[w6,w3,w1,w30,w2,w0],[w6,w3,w1,w54,w2,w0],[w6,w3,w1,w2,w25,w0],[w6,w3,w1,w2,w38,w0],[w6,w3,w1,w2,w0],[w6,w3,w1,w2,w0,w31],[w6,w3,w1,w2,w0,w5],[0xc0c00000c0c0,w4,w3,w1,w2,w0],[0xcc000000cc00,w4,w3,w1,w2,w0],[w27,w21,w4,w3,w1,w2,w0],[w27,w39,w4,w3,w1,w2,w0],[w27,w13,w4,w3,w1,w2,w0],[w27,w18,w4,w1,w2,w0],[w27,w24,w4,w3,w1,w2,w0],[w27,w4,w22,w1,w2,w0],[w27,w4,w3,w1,w2,w0],[w27,w4,w3,w1,w2,w0,w5],[w27,w3,w1,w2,w0,w9],[0xf0000000f000,w4,w3,w1,w2,w0],[w21,w11,w4,w3,w1,w2,w0],[w21,w10,w4,w3,w1,w2,w0],[w21,w12,w4,w3,w2,w0],[w21,w4,w7,w3,w1,w2,w0],[w21,w4,w3,w17,w2,w0],[w21,w4,w3,w1,w2,w0,w5],[w21,w3,w1,w2,w0,w9],[w11,w10,w4,w3,w1,w0],[w11,w13,w4,w3,w1,w2,w0],[w11,w15,w4,w3,w1,w2],[w11,w15,w4,w3,w1,w2,w0],[w11,w15,w4,w3,w1,w0],[w11,w80,w4,w3,w1,w2,w0],[w11,w12,w4,w3,w1,w2,w0],[w11,w18,w4,w3,w1,w2,w0],[w11,w24,w4,w3,w1,w2,w0],[w11,w64,w4,w3,w1,w2,w0],[w11,w4,w7,w3,w1,w0],[w11,w4,w3,w17,w1,w2,w0],[w11,w4,w3,w32,w1,w2,w0],[w11,w4,w3,w32,w2,w0],[w11,w4,w3,w1,w30,w0],[w11,w4,w3,w1,w2,w0],[w11,w4,w3,w1,w2,w0,w31],[w11,w4,w3,w1,w2,w0,w5],[w11,w4,w3,w1,w2,w5],[w11,w4,w3,0xf0f0fff0f0f0fff0,w2,w0],[w11,w3,w1,w2,w0,w9],[0xffcc0000ffcc,w4,w3,w1,w2,w0],[w39,w10,w4,w3,w1,w2,w0],[w39,w15,w4,w3,w1,w2,w0],[w39,w18,w4,w3,w1,w2,w0],[w39,w4,w22,w3,w1,w2,w0],[w39,w4,w3,w1,w2,w38,w0],[w39,w4,w3,w1,w2,w0,w31],[w39,w4,w3,w1,w2,w0,w5],[w99,w3,w1,w30,w2,w0],[w99,w3,w1,w2,w0],[0xc000c000c000c0,w4,w3,w1,w2,w0],[0xcc000000cc0000,w4,w3,w1,w2,w0],[w10,w13,w4,w3,w1,w2,w0],[w10,w15,w4,w3,w1,w2,w0],[w10,w29,w4,w1,w2,w0],[w10,w24,w4,w3,w1,w2,w0],[w10,w64,w4,w3,w1,w2,w0],[w10,w4,w7,w1,w2,w0],[w10,w4,w3,w50,w1,w2,w0],[w10,w4,w3,w17,w1,w2,w0],[w10,w4,w3,w1,w2,w55,w0],[w10,w4,w3,w1,w2,w0],[w10,w4,w3,w1,w2,w0,w37],[w10,w4,w3,w1,w2,w0,w5],[w10,w4,w3,w1,w0,w5],[w10,w3,w1,w2,w0,w9],[0xcccccc00cccccc,w4,w3,w1,w2,w0],[0xf0000000f00000,w4,w3,w1,w2,w0],[w13,w15,w4,w3,w1,w2,w0],[w13,w12,w4,w3,w2,w0],[w13,w4,w7,w3,w1,w2,w0],[w13,w4,w22,w3,w1,w2,w0],[w13,w4,w3,w46,w2,w0],[w13,w4,w3,w17,w2,w0],[w13,w4,w3,w1,w30,w2,w0],[w13,w4,w3,w1,w2,w101,w0],[w13,w4,w3,w1,w2,w0,w36],[w13,w4,w3,w1,w2,w0,w5],[w13,w3,w1,w2,w0,w9],[0xf0f0f000f0f0f0,w4,w3,w1,w2,w0],[w15,w68,w4,w3,w1,w2,w0],[w15,w24,w4,w3,w1,w2,w0],[w15,w57,w4,w3,w1,w2,w0],[w15,w52,w4,w3,w1,w2,w0],[w15,w52,w3,w1,w2,w0],[w15,w4,w33,w3,w1,w2,w0],[w15,w4,w7,w3,w1,w2,w0],[w15,w4,w3,w46,w1,w2,w0],[w15,w4,w3,w1,w30,w2],[w15,w4,w3,w1,w2,w0],[w15,w4,w3,w1,w2,w0,w5],[w15,w4,w3,w1,w0,w5],[w15,0xaaffaaaaaaffaaaa,w3,w1,w2,w0],[w15,w3,w1,w2,w0,w9],[w60,w4,w3,w1,w2,w0],[w49,w3,w17,w1,w2,w0],[w49,w3,w1,w2,w0],[0xc0ccccc0c0ccccc,w4,w3,w1,w2,w0],[0xccc0ccc0ccc0ccc,w4,w3,w1,w2,w0],[w70,w4,w3,w17,w1,w2,w0],[w70,w4,w3,w1,w2,w0],[w102,w4,w3,w46,w1,w2,w0],[w102,w4,w3,w1,w2,w0],[w80,w4,w22,w1,w2,w0],[w80,w4,w3,w1,w2,w0,w5],[w72,w22,w3,w1,w2,w0],[w72,w3,w1,w2,w0],[w12,w24,w4,w3,w2,w0],[w12,w4,w7,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 580) (nx := s20_x_6) (decHints s20_P 5591 [0x42df140892df01e4,0x392df84d62df334d,0xe422ebb4eb42e68,0x6d4430f41b8b0feb,0x66880e462b442bd4,0xe120e130e5aaf8e5,0xae540f9e51e1baf2,0xf12e40e1004401e1,0x10e0c62df331742d,0x44e13e4044f82df4,0xe1960df4484f12f,0xdf2e70b09e2110e0,0xfbe25c2232e7b42,0x434439b03fe72e22,0xc42df140992df03e,0x344092df440e39b4,0xf8a0f850f4d9b3e4,0xb4332424474788c0,0x53e00e544330e489,0x28f173340e54e00e,0x52e04b51e021e514,0x45453344e0505030,0x4b2e02003e51ebb,0x445f441f33474f2e,0xe030e020e00e506b,0x6b02fe040f0e0cd0,0x306fe20e03e331f3,0x32233223e30e0223,0xce32e0c2f0d2f06e,0xe626ebeb440e6,0xf641b21df3341001,0x4b664b6625e6131d,0x262b2b3665005266,0x2e63346000e4002,0x44b42600e6e2f3e6,0x672f3346b0044b62,0xcd1e6c4f646bfd4f,0x3b4f326b46f6b1e0,0xe06cf262f25f339c,0x1f60306be1f92f40,0x360e06b6bb2f6b05,0x5052f092f44e342f,0x21b1bb51df1b1b0e,0x8173b3b71e5000e5,0x554b554b5521e518,0x1e50440e02330e52,0x5e5051b51b51b51b,0x1bc7f1b25e2fa2f6,0xafcaf1b500582f52,0x1e56b1b77f1b32fc,0x67f1ecaf25c1fd0f,0x40f5a6f71f2e02,0xe0f4f1e0d0f50505,0xcaf0caf91fcaf6b1,0xf6b55f15f0cafc2f,0xe200e28c06fe20b2,0xe296f20e32e2a9f0,0xb91ffba1f22e9c00,0x9c2e2fbfb31ffb3f,0xe6342f8d39c1e29c,0x1ea18811e33e00,0xe041e32e02202e1c,0xe1c1ea2ca2c1e33,0xe0081df0d7f00600,0x1c1caa2ca2c1e31,0xe35e04e3e1f4e38e,0x1e23e006fe2352fa,0x38e00e24cf0e28cf,0x1e29c9c225e075f0,0x7e02022c1df0a8e0,0x5e673b3b71061f,0x602330e0221e04b5,0xe602e661f6fb4e06,0x60e0350df350df2,0x90203c1df088f2e,0x5f6fb2d2dfb08f4e,0x20e033e01e661fa,0xf4f7e095f6e0c1f0,0xe55e06fb2d63e0,0x1dba11e32e0db040,0x30e02202eac1e055,0xb8f633dbf13f2e,0xadbadb1e32e0db04,0xc0df3e0d5f0eac1e,0x1e31e0db08e1df06,0xe33e0acacaadbadb,0xfa4f1e3701df5bf6,0x9e38e033f04e319,0xb1ba22df1b1b0e50,0xe50b0b1b1b1e521,0x554b5525e673b3b7,0x2e61b51b1e54b552,0x40e02252b2b36e50,0xf5fd5f50e607c504,0x31e01e5ac1b1b006,0xdaf5501e511ba11e,0x32e01d550e020daf,0x2b34e51ea1b51b1e,0xe050060ebf02202b,0xe31e03e61caa1e38,0x601e60e02664b664,0x76e060661e31e03e,0xa3e0102188173b3b,0xfbe7f7dfb1e05510,0x3e0207d7de7f7d6b,0x21e0602e7d04b05,0x34a32df048e05530,0xe05e514472df173,0x4bb4bb3341e04b44,0xb443e0201e5d1ebb,0xe0a7f00630023e04,0x841862df33410011,0x5e6172df148392df,0xb4eb334eb0043eeb,0xeb44241eeb1ebb4e,0x45a2ff5f4b4424eb,0x6344243f404473f,0x335504fe2660044,0x63f0e2bf0df0e20e,0xe20e00e2201df0e2,0xe21e095f05018f52,0xbb1f1b2506b06f05,0xc8f50f7f0516f521,0x61bd8f6e8f9d9d1b,0xd85f9d25edd0f51e,0x58f248f68f359c9,0x500cd5dcf6d0df2e,0xf503f0075f05018f,0xd633f0e026f0e0d0,0xf09dd2f9d09da1f9,0x6e0df0051f6f0f83,0xb1e31e01d00a2df0,0x9c33e00e5aa1ba1,0xf0e3d3f0e3e0f31e,0x9e38e026f04e3e5,0x9e92df4e90e0220e,0x2b1e2552e9f92df9,0x640df2359c3640df,0xf6bd1f6b16f59bf2,0x4b54ba06bc5f6b82,0x8f050c8f5050500,0x22b2074f05e0df00,0x9006b99f0022b02b,0xf7f6e07e909002e,0xe01cf0e030e028e,0x25e02b22b27e08bf,0x3e205f20226604fe,0x20e32e236bfb2e6b,0x4e29c9c3300e2c6f,0x9e28c222e03666f3,0x2f0e3e3f1e305fe0,0x2df2e26e01e24e3f,0x210f22ba2dfce2e9,0xfbe8f2e22b2b200e,0x2fbfb41ffb3fb32f,0x2b202b2b222b2b2e,0x2b1e22b2b220222b,0x31e0372fa3f3222b,0x22fa61b2df37cf2e,0xe381fce305fe01e6,0x9ba2df6e92e3b3f1,0xe90b2df0e90b2df9,0xb06b16f622b2b262,0x6babf2e6b06b7bf6,0x622b236222b2b2aa,0x4b64ba061e2b22b2,0xe9ac4f6c3fd9f60a,0x990b2df7e9f92df2,0xf22b2b21c990b2df,0x9f39fa5f77f09fd8,0xfc9fa04bf82fa0a2,0x22b2b222b22b2a45,0x8fa1e2b22b22b2b2,0xc1c0aa6bfd4fccff,0xfb2d2dfb2e0a4ba1,0x2e026b6be7f09f6b,0x3f3e07d7d0cf0df,0xe026b6bfb2d6b8e0,0xc4bbe9ae0ed2e032,0x5e9c2e0ed0c1f1e9,0x45e0df3e081fe1f0,0xd5d4abf4c9f4fb33,0x3fb00fe04b2e0205,0xf1e0332e0202e3fb,0x9f0040e0b7f2e09c,0xf4ccff8f4a3f3349,0x44b424ebeb4c3fd9,0xf0f83f03006f4b42,0x5cf2cf2e055f15f0,0x8f0040f40056f3cf,0xb9f2e38d366fcbfa,0x92f43b3f0e324332,0xe10ae592f81f42e0,0xe102fe71e2de53b7,0x762df21e17b3ce51,0xe5cd9e51e1eaf2e1,0xe1004401e194fb,0x3e32e42e3b1e022,0xe30e03e40e04040e,0x1040e33e03e34312,0x10e50e1221e1661e,0x1e42e122b2b1e5,0x1e5111e405573341,0xe21e1071e1410e4,0xe12217b7b31e1266,0xf0440e33e1455772,0xc711e72e131f65,0x94f6e0db09e1df0e,0xfe314511e308fe0,0xe5255221e5041e50,0xf50e72b2b32e54b0,0xf1551002e465002d,0x550e40e51e4014ec,0xe39e196e50e43e1b,0x1100be509fe35e58,0xe1ee09e52e06e100,0xe1010102e45e01,0xe10e00e11e00e1,0x740e02e14e01e41e,0x551e011e0100344,0xe52e055005500550,0xe365f3dd2e50003f,0x18e2502e51e03e52,0xde69b0e122faf24e,0x2443e5c1e1de73e2,0x40e310e3002e40e3,0x42e398f002e41e34,0xfcff6f001e40022,0x73241df1e73341e3,0x1001b1b557111e,0xf1f2bbbb23b71881,0xe9f04402e71eec77,0x6f01e700f1f00c2f,0x20ee244f2200fcfb,0xe206fe02e2991df2,0x71b5579e093f2e03,0x770e11e73312df1e,0x7812df1001770b0b,0xd2fd6fbb2bb23b71,0x4402e71e3c77f1f,0x5b5b7f1f7793f1e7,0xe39ae2f6f36f0770,0x40bfe03e28e01e21,0x2e3440e310e3002e,0x3e417f446e9b11,0x41af407f43b6f36f,0x444e3242e37404,0xf0e363e31e05344,0x9f0d6f08e8c93e32,0xe54f9e33e54f2e0e,0x222e54f0e317f302,0xf1e10de127f03fe1,0x2f49f606260df604,0xcf260df05e16b2fe,0x32e12e60e3260dff,0xe11e680e12217b7b,0x332e142f60440e33,0x961df1131e8b59f1,0xcf1e60ee1181df,0xe15e62e1fd10e32e,0xe32e12e6281df0a,0xe60e0133271df31,0x9e61e32e0721df60,0xf0fd018e36e052f0,0xe30e02e6581df0b5,0xfe39e09e3fd379f2,0x3e6001e15010e004,0x2210e2b115110e0,0x100821df33002e40,0x4e0113e01e1231df,0x1e1da1df011e011,0x2217b7b33e125510,0xf10110e046600100,0x5c76f1e01e1331d,0x110e01e1e6f0e12e,0xf11db551ae1df010,0x1007312e3000e194,0x3e34478f400e60e0,0xe186f11e04e138f1,0x202df41e60111e00,0x664b0e6266244144,0x1e40e62262e5c577,0xe40e61e403e6100,0x61e404f676f5c466,0x262e30e02e6eb443,0x1e31e0481f1e4002,0xe10b5e10662e04e6,0x651f5e65e121f02f,0xf2e1e6f2e10be10e,0xe02aa28bf6f8b086,0x2387f2e39b023f1,0x40acf046060024f0,0x9f3001389f336e04,0x31e12e63324f2e35,0x362df0e12e5c1e13,0x1e10440de125f6e6,0x4e18e631e8b4487f,0x61e1662df2e15c5c,0x4487f00fe1662f9e,0x109ee179f2e18b8b,0xe18e6ee006fe32e0,0x69b2e1faf212e5c6,0xe13e300fe1681fde,0x1932df110e03e401,0x111e4007713b3b31,0x5e01e400baf012e0,0x9f03e101133003bf,0xf19b9b32e12e6006,0x42e6011662df362d,0x24f47f49e12e492f,0xd01e1348b6af8b44,0xde69b9b01fe10e0f,0x44e21df1e157fce1,0xaf5c4e18e6fd118b,0x5e63e5c1e19b2e1f,0x31e13e300fe16b4f,0xe68c31e6560e00e6,0xeb2e6aa2df9a2df1,0x649f1e6030dd5e6,0x4e609e60e307e61e,0x117e011000e1681f,0xb3b42e06e1001100,0x3e01e104fe01e173,0xe10e63e1001e64e1,0x2213e68600e68671,0xf3f440e122b2b0e1,0xe1c1811e1b1e50e1,0x3381000e1001e2c3,0xe2c4e6880e600e6,0x4422b2b2180f80f1,0x1edb61412c1e62e1,0xdb0e1001edb680f,0x557337ac1df1db0e,0xedb2eac0dbdc1df0,0xaf880f122b2b2440,0x5111edb116180f83,0xe141413d3ddbac15,0x1b1b1001e1d6162,0x532df05573370e10,0x1e5115e1d655101b,0xdb2e12210e2b2e1b,0x671e10e61e1440e1,0x108603e7d2e51e68,0x4e1e7f3e6111e60e,0x341000e18441e188,0x6443e80f23e45573,0x4161e421e41550e1,0x4412b44280f80f0e,0xe600e63341002e18,0x60e16eeb00660e40,0xf4180e64e440df1e,0x2b44297f480f44e4,0x5e64b8e60e460e41,0xe01000e1ce307fe0,0x2e101010e94bbe92,0xe5014af3e32310e0,0xe1f72df1e10e2a,0xe11e200fe11e2de5,0x34e0951e04b51e01,0xe133c52df31e07b,0x17e0ae14e09e52e0,0x1e12660e202eec1e,0x31461df12e77b7b3,0x2e10b0b771b1b557,0x91f14f08f41df0e8,0x10e018ec71774e1,0x30e12c661001e10b,0x471df010e0171df3,0x1b741df1b00e53e0,0x73b3b01000b0b00,0xf2e102e1001127f1,0x6002e11e76e1ce1d,0x73b02e6f4f0afe,0x21e5302df71e50e1,0xb31e52554b4b550e,0xe74e1b34432e72b2,0x51df01178351df80,0x3e1b551b771e5070,0xf050e004f53fec77,0x2334e5001e5d02d,0x73b3b01e5ed54e,0x55001108451df8,0x2df2e194e10e00e5,0x9e51e1522df5e122,0x1f8b64f6e16e5d0f,0xf3e50e137f18b8bf,0xe11eec0e1375222d,0xf4e5952df1a52df0,0x7151df04e16e567,0xf2aa21c41df7ec11,0xf62df0e41df1e064,0xf01b5052e06e7101,0xf01000b2e0ec705a,0x8551df80e71e064,0xdf3e52e077ec0011,0xf0100952df335522,0xe0b31df05e51e0ba,0xe10b010073b07e10,0xeecbe51e0251df02,0xdde500e1baf12e02,0x7f100eec06e18e5e,0x2df8af8af4e50e12,0x14e571f51e05e1a5,0xdf651df13b73b74e,0xe14664e1001e1851,0x2df410e0b52df330,0x1e13e0672df014f8,0xb15f951df18810b8,0x10b86e137f115851,0xe10e02e13b887188,0xbfcb21f37f1ecb0,0xf651df00c41df0bf,0x812e0251df01851d,0x53f10010b692df0b,0xfa51dfcb0cb0bfcb,0xbcb8cb34fcb55fa2,0x100b41df12e010c,0xdf0bfb6f0bf07af0,0x3e50e10bf80bfd41,0xf50e0556a2df0e53,0xe5600fe500e57b2d,0xf9af09af14f9af67,0xdf951df03e59afe9,0xce5ed2e5049f6a51,0x9e56e07e1001100,0x4b5be01e10ae13e,0x24e09b0e37e0921e,0x239b9b88ce3de07e,0xe30e10012c6680e3,0xadad63e3571df380,0x337b7b0e31771223,0x2314e310c1e38832,0xf227b221ee21bf1e,0xdf2e215e76e2b91d,0xf10e2f51df7e2261,0xe51df12e70e1d51d,0xb771e10e3b1e60c1,0x1f2e6078b0170e10,0xdf12e77b7b30e16a,0x77d51df70e131561,0xb061df8b711e70e1,0xe42df170e11b5578,0x4e32e100771001e7,0xe10e3711212ad16,0x1e1332e12217b7b3,0xe21e7b8e22e310e3,0x1df02fe11e26600f,0x333e2fafbe21e1c5,0x61df02fe2e52df22,0xf37b22101fe72e26,0x8b3e11e6359f361d,0xe3266ad664e35c8b,0x13113e3111e35e11,0xe35c4e8b002e20e3,0x5e70e31e2ad32e21,0x5e8b1e27b31e20e3,0xdf1e33e233e72e23,0xe28b8b6e72e2761,0x23e8b5c5c1e20e8b,0x480e30e100146642,0x3e3572df084092df,0xb62628d861df3e9b,0xdf818061dfe51df9,0x61df133178788161,0xe31312e9b289b9b3,0xe65dc020dc52110,0xf28b2df761df2e3,0xf51df2e8c5ead332,0xdc65fdc3dc14fdc6,0x661df361e3663ead,0x61df32ead8c8c0e3,0x22338e7be21e6368,0x8e3be76e3be26e3,0x500111e0cf1df11e,0xe1022b2b2e02200e,0x3e1d61df330e101,0x11c1c2c14e0671df,0x402df2c0e30113e0,0x732231e1c0e20e30,0xe610011e342e357,0xc630e1c2c0e30188,0x36330e2af331c1c2,0x10e2c2e6eb1e61df,0x1660e14422b2b21e,0x71df0e1c61df331e,0x6011412c3e62c013,0x41e32e02e1c1e06,0x1e34e0118811e35e,0x1c1c0e064ea882c,0x1e00e3702df4e38e,0xae3de00ea882c1e3,0x11e02200e50030cf,0x310077000e11e03b,0x100e10012c61e12e,0xe5001102e12e02e,0xe1f42df10602df60,0x1f1073b3b000b001,0xf10e31e101e60e12,0x10e00e1b61dfa61d,0x232e6110e00e10e0,0x135e62e39b131e12,0x9ee01130e16e32e,0x1c1e005fe101fe60,0x4e09b4e38e09202e,0xb60e01ae3be09e1c,0x2e32e0702df40ebe,0x82e06862c00a8841,0xd018e30e088f61df,0x1e09b9b03fe0110f,0xe0071df6e01e47e3,0xe38e091c00fd3e35,0xae3be09e1c4e0eb4,0xdf1c2e0eb4e39e06,0xe1c8e32e1cce01b2,0xf281c001e6062e02,0x775e0b2c71df1e60,0xafd71df002e71e3b,0x88173b3b71002e1b,0xb7fa7ff71df60f01,0x73b01881be0b60f,0x223e069f1e71df80,0x1df1e308fe09e24b,0x1e24e3781df0e398,0x81df4e9c4bbe96e0,0x1df05e9c2e05af08,0x1001100be50acfa8,0xe16e70e09e56e07e,0x7e13e7be51e06e74,0x3e505f00fe501177,0x1e11e73e1774e177,0xe39b0c81df1e01e2,0x81df226222e02e22,0x3c81df1e36e00e27,0xe36e18e62e00e25e,0x19b1000e2faf2110,0x201fe16f2fde600e,0x10e22e600e13e311,0xe1227e62e39b131e,0x1330e13e3c51df31,0x921e04b51e010e31,0xe02e10e09b5e38e0,0xf1e300fe00e62e20,0x51e08e5018e3c51d,0xce5dafdaf551e02e,0x30e016e0173b1ce0,0x8492df800452df3,0x541e0545e0552df1,0xe0542e01e40e0600,0x55011e01002b4422,0x91df36e000fe54b,0xe04e10e3e81df2e3,0x10e94bbe9ee34e13,0xf3e32310e02e1010,0xe79e24e90f01f81d,0xdf2215e277ff1df7,0x275e2c91df2e2a91,0x7291df5222e90f2e,0x2af76f391df2af5e,0x110b0b322df2e0b0,0x122df5e0b422df0b,0xc511e3c291df71e5,0x75f7cd91df50fcf,0x91df1e0191df5e3c,0xe3cd51df0e3c1014,0x91df591df03c93f2,0xe6f16]) s20_cfg (s20_l_6) s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := [[w12,w4,w3,w1,w2,w0,w5],[w12,w3,w1,w2,w0,w9],[w40,w4,w22,w3,w2,w0],[w40,w4,w3,w1,w2,w0],[w40,w4,w3,w2,w0],[w16,w4,w7,w3,w1,w2,w0],[w16,w4,w7,w3,w2,w0],[w16,w4,w3,w1,w2,w0],[w16,w4,w3,w2,w0],[w29,w4,w33,w1,w2,w0],[w29,w4,w22,w1,w2,w0],[w29,w4,w3,w1,w2,w0,w5],[w29,w3,w1,w2,w0,w9],[0x3300ff003300ff00,w4,w3,w1,w2,w0],[w18,w68,w4,w1,w2,w0],[w18,w57,w4,w3,w1,w2,w0],[w18,w4,w7,w1,w2,w0],[w18,w4,w3,w1,w2,w0,w5],[w18,w3,w1,w2,w0,w9],[w14,w4,w3,w1,w2,w0,w5],[w14,w4,w1,w2,w0],[w14,w4,w1,w2,w0,w5],[w73,w4,w7,w3,w1,w2,w0],[w73,w4,w3,w1,w2,w0],[0x3f003f003f003f00,w4,w3,w1,w2,w0],[w109,w4,w3,w1,w2,w0],[0x4444cccc4444cccc,w4,w3,w1,w2,w0],[0x44cc44cc44cc44cc,w4,w3,w1,w2,w0],[0x4c4c4c4c4c4c4c4c,w4,w3,w1,w2,w0],[0x5050f0f05050f0f0,w4,w3,w1,w2,w0],[w112,w4,w3,w1,w2,w0],[0x5500ff005500ff00,w4,w3,w1,w2,w0],[0x55ff000055ff0000,w4,w3,w1,w2,w0],[0x5f005f005f005f00,w4,w3,w1,w2,w0],[0x5f5f00005f5f0000,w4,w3,w1,w2,w0],[w115,w4,w3,w1,w2,w0],[0x7700770077007700,w4,w3,w1,w2,w0],[0x7777000077770000,w4,w3,w1,w2,w0],[w68,w4,w22,w1,w2,w0],[w68,w4,w3,w1,w2,w0,w5],[w84,w3,w1,w2,w0],[w107,w3,w1,w2,w0],[w24,w4,w7,w3,w1,w2,w0],[w24,w4,w22,w3,w1,w2,w0],[w24,w4,w3,w17,w2,w0],[w24,w4,w3,w1,w30,w2,w0],[w24,w4,w3,w1,w2,w0,w5],[w57,w4,w3,w1,w2,w0,w31],[w57,w4,w3,w1,w2,w0,w5],[w52,w3,w1,w2,w0],[w64,w4,w7,w3,w1,w2,w0],[w64,w4,w3,w1,w2,w0,w5],[w59,w4,w3,w1,w2,w0,w5],[w4,0xc000c000c000c000,w3,w1,w2,w0],[w4,0xc0c00000c0c00000,w3,w1,w2,w0],[w4,w33,w7,w1,w2,w0],[w4,w33,w3,w1,w2,w0,w5],[w4,0xc0c0f0f0c0c0f0f0,w3,w1,w2,w0],[w4,w106,w3,w1,w2,w0],[w4,0xcc000000cc000000,w3,w1,w2,w0],[w4,w7,w22,w1,w2,w0],[w4,w7,w3,w17,w1,w2,w0],[w4,w7,w3,w1,w2,w0],[w4,w7,w3,w1,w2,w0,w23],[w4,w7,w3,w1,w2,w0,w5],[w4,w7,w3,w1,w0,w5],[w4,w7,w3,w47,w2,w0],[w4,w7,w1,w2,w38,w0],[w4,0xcc00cccccc00cccc,w3,w1,w2,w0],[w4,w53,w3,w1,w2,w0],[w4,w53,w3,w1,w0],[w4,0xcc0ccc0ccc0ccc0c,w3,w1,w2,w0],[w4,w111,w3,w1,w2,w0],[w4,w22,w3,w1,w2,w0],[w4,w22,w3,w1,w2,w0,w5],[w4,w22,w3,w104,w2,w0],[w4,w22,w1,w2,w0,w31],[w4,w81,w3,w1,w2,w0],[w4,0xcccc0c0ccccc0c0c,w3,w1,w2,w0],[w4,w45,w3,w1,w2,w0],[w4,w8,w3,w1,w2,w0],[w4,w8,w3,w1,w2,w0,w5],[w4,w8,w1,w2,w0],[w4,w8,w1,w2,w0,w5],[w4,w3,0xccff0000ccff0000,w1,w2,w0],[w4,w3,w108,w1,w2,w0],[w4,w3,w43,w1,w2,w0],[w4,w3,w114,w1,w2,w0],[w4,w3,0xdd00dd00dd00dd00,w1,w2,w0],[w4,w3,0xdddd0000dddd0000,w1,w2,w0],[w4,w3,0xf0000000f0000000,w1,w2,w0],[w4,w3,w46,w1,w2,w0,w83],[w4,w3,w46,w1,w2,w0,w5],[w4,w3,0xf000f0f0f000f0f0,w1,w2,w0],[w4,w3,w50,w1,w2,w0],[w4,w3,0xf050f050f050f050,w1,w2,w0],[w4,w3,0xf0c0f0c0f0c0f0c0,w1,w2,w0],[w4,w3,w17,w1,w2,w26,w0],[w4,w3,w17,w1,w2,w0,w5],[w4,w3,w32,w1,w2,w0],[w4,w3,w32,w2,w0],[w4,w3,0xf0f03030f0f03030,w1,w2,w0],[w4,w3,w35,w1,w2,w0],[w4,w3,w66,w1,w2,w0],[w4,w3,w28,w1,w2,w0],[w4,w3,w28,w1,w2,w0,w5],[w4,w3,w1,w30,w2,w0],[w4,w3,w1,w30,w2,w0,w5],[w4,w3,w1,w30,w2,w5],[w4,w3,w1,w30,w0,w5],[w4,w3,w1,0xff000f00ff000f00,w2,w0],[w4,w3,w1,0xff003300ff003300,w2,w0],[w4,w3,w1,w54,w2,w0],[w4,w3,w1,w103,w2,w0],[w4,w3,w1,w2,w25,w0],[w4,w3,w1,w2,0xff00ffccff00ffcc,w0],[w4,w3,w1,w2,w82,w0],[w4,w3,w1,w2,w101,w0],[w4,w3,w1,w2,w113,w0],[w4,w3,w1,w2,w61,w0],[w4,w3,w1,w2,w55,w0],[w4,w3,w1,w2,w20,w0],[w4,w3,w1,w2,0xff550000ff550000,w0],[w4,w3,w1,w2,0xff88ff88ff88ff88,w0],[w4,w3,w1,w2,w41,w0],[w4,w3,w1,w2,w86,w0],[w4,w3,w1,w2,w110,w0],[w4,w3,w1,w2,0xffcc0000ffcc0000,w0],[w4,w3,w1,w2,w71,w0],[w4,w3,w1,w2,w38,w0,w5],[w4,w3,w1,w2,w26,w0],[w4,w3,w1,w2,w0,w87],[w4,w3,w1,w2,w0,w37],[w4,w3,w1,w2,w0,w36],[w4,w3,w1,w2,w0,0xffff2222ffff2222],[w4,w3,w1,w2,w0,0xffff3030ffff3030],[w4,w3,w1,w2,w0,0xffff3300ffff3300],[w4,w3,w1,w2,w0,w67],[w4,w3,w1,w2,w0,w44],[w4,w3,w1,w2,w0,w51],[w4,w3,w1,w2,w0,w85],[w4,w3,w1,w2,w0,w23],[w4,w3,w1,w2,w0,w31,w5],[w4,w3,w1,w2,w0,w83],[w4,w3,w1,w2,w0,w5],[w4,w3,w1,w2,w0,w5,0xffffffccffffffcc],[w4,w3,w1,w20,w0],[w33,w3,w1,w2,w0,w9],[w7,w3,w1,w2,w0,w9],[w22,w3,w105,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 580) (nx := s20_x_6) (decHints s20_P 5351 [0x592df80110e04660,0x82df45e0152df108,0xdf252df352df1e0c,0x30e05252009b391,0x1df0e0691df591df,0x51df9b2e0791df89,0x100324d2e9b09be,0x2b2df0e052e011e,0x3e090f00e58e060e,0xc2e90f6e0d91df03,0xf002e8cf51df1e8,0x4e3202e90f1e03e9,0xf0e5ba1df55ce37b,0x1004e15e0de5e81d,0x322338e78e26e04e,0x1df5e72e300fe26e,0x2e2ae322338e77a,0x12511e52e323110,0xa1df10e0f2ca1df5,0x1df1e016a1df0e18,0x3c1e10e3b1e501aa,0x68f6e5078b03e11e,0x17b1df0e12e3c3e5,0x77191df73e12b1df,0xdf8b78b70e1770e1,0xf1e10e3c2e58b4b1,0x58b8b78b72e1191d,0x1df1e13e548f01fe,0x1df9e13b1df0e1bb,0x78e20e15b1df111b,0xe2182df0e22e3c8e,0x73e2db1df00fe200,0x3c3c0e21223c3cde,0xa61df18b1df13c22,0xab1df2123c1e72e2,0xf521e60e526b1df2,0x7171e15558f2eb1d,0x1ee7b61df1cb1df1,0xf0c1df501e11e76e,0xe3b8e11e095f350d,0xe1af1df1d4e01e16,0x2ee40df3b577e09,0x1e105e16a1df7ae,0x6bf1df60ebeb67e,0xe0121f10212df330,0x1e600f42df052df1,0x3b7002e100111e01,0x33e011e0108b8b7,0xf6e01e600b92df0e,0xdf04a2df602e650d,0x1e06e64e067e00c1,0x210e35e19e60ce6,0x6e5fde600e19b12e,0xb0b00e13e300fe1,0xedb1ae0b3eac0edb,0xb0d1dfdbdb5c1df9,0xbacac1edb2eac5ed,0x4400440173b1dbd,0x1010e02df10af0e1,0xb2b2440edb2eac0e,0xb4e1502df10af122,0xf1e17331100e11ed,0xb410011fc1dfec1d,0x140e1dbac110eacd,0xdf2e0b622df5e0b1,0x22df722df0e0b112,0x571db55db113e0b8,0xd5f2d1df502e3d5b,0xf75b9c1df5b5533f,0x1df6c1df00e71b1d,0xf3e5b75b1094f11d,0xe086f18c1df7c1d,0xe3449f1df40ebeb6,0x1b22df108692df83,0xb003d1df001f442e,0x8c1df7c1df05db5d,0x2e0bc1dfcc1df4e0,0xdf6e33e011e013e3,0x92df61e30c2df3b2,0xdf2e00a2dfac2e0d,0xeac8e32eac9e02d1,0x2eac0e03d1df002,0x8f1df40ebeb600ac,0x2df800012df33044,0x4112e021f10869,0xf0d6d0d8d1df00bb,0xfcd1df0011f0ad1d,0x1df3e07af800dd1d,0xb712f41e0ed1dffd,0x2fe0b11e01003b73,0x7f0d7d1df73b3b70,0xbf43f6e1df0d00d9,0xf0073b03b73b70dc,0x5e1dfbb0047f3e1d,0xf11f11f06d1df4bb,0xd1df84e1df80bd1d,0xdffd1df1e0dd1dfc,0xf11f4aaf742dfed1,0x7e1df0ebb884bb11,0xbb9d1dfbbbba8fbb,0xf880e1df0d4bd40d,0x43b471e1df044011,0xf402e1df011f11f7,0xe50057f47f42e057,0x1e1eaf107f1df500,0x1f10773b3b000b00,0x10e31e1003e54e12,0xe102e13b1df2b1df,0x1e00e10e03e10e01,0x9b6e38e0921e04b5,0x1e61e34e00b11e0,0xae300fe0de1df050,0x2df1e1ce3b8e6001,0xe3b663fde600e128,0x21e04b51e01e106f,0xe3b772df01fe3b9,0x5001252e20e02e1,0x7e0ee1df6e0fe1df,0x7e1001100be5be3,0xe55e01e1de0ee53e,0xe1382df8e120e13b,0x1991e5112e58e900,0xce51e12b22b200fe,0xfe5011778e14b3e7,0x78e21e106fe79900,0x76e3de26e322338e,0x38e78e20e30000fe,0xe2b222b2b0e210e2,0x2e21be74e2badade,0xe6c61df11f1df12b,0x19b1002e20e35e18,0x300fe19900fe600e,0x9202e1c2e00e13e,0xe1c2e10e09b5e38e,0x35e18e601be3de0e,0xe1482df0e11e20e1,0x1200fe19900fe600,0xb51e00e18b8b22b2,0x72df5e38e0921e04,0xe90000fe910e38,0x22b2b8e78e2be3be,0xfee2b222b2b0e212,0x22b2b9e73e290f90,0xf14f1df1222b2b1e,0x20e138e197e6d61d,0xe900e1582df0e11e,0xe15c1dfce199ae66,0xc1e00e18b8b22b21,0x72df5e38e09202ea,0xe3de0eeac2e10e39,0xb0e11e00e35f1df9,0xd4e53e1632dfee14,0x1d1d0e50112e51e1,0xe1004401e10b9e1,0x43e14f1df330e100,0x1445f1df0e4192df,0xf1df41144d82df41,0x4453e4ebeb410046,0xb4420b43e140e152,0xe94bbe9110e00e12,0x9f1df3e32329e0b0,0xb0e99b2dfbe9378f,0x22b11e0baf1df6e0,0xdf01bf1df0022b01,0xe51e7652df53e930,0x2df01e6b12df6715,0xe54b53e930df07a1,0x72b2b32e1b0e6771,0x7291df70e534432e,0xe36df1df3c770e57,0xf15e51e7752df372,0xafdaf552e317432d,0x1b551b530e54e1dd,0x102df32332b2b32e,0x8e21e30e7550e363,0x2df3e2d52df3e24b,0x23e10f6e2062dff5,0xb00fe71e22e10f5e,0x2f2e610010e34432,0xe304e6232b72df32,0x2664b1e630e622f0,0x665e35732af331e6,0x880e61000e40e363,0x4244e82df4423e41,0xeb0e40eeb43f1df4,0xdf9b4b44e440dfeb,0x1df4553fdf1df391,0x2e9b2424474744ef,0x331e144166330e46,0xe100e4292df41e17,0xe5d42f1df41e1001,0xb8b4424140e15e40,0x1f1df331e1663e18,0x61e43e641c2e40e1,0x427d1df44e166246,0xbbe90e414118b8b4,0xdf0602df03020e94,0x2df3e32322e0741,0xe5c1f503721df7,0xb3b03e51e0852df5,0x5009e6c12df60073,0x50e053e02250e31e,0x1e31e04e1f41e00e,0xf40e01e40e04e688,0xe0443e30e044a02d,0x881bb3341000e460,0xbeb2e4ebeb454ebb,0xf41b34fb02df624e,0xd1df48d1df44c02d,0x50e42c0e462b4429,0x221bf20e11e206fe,0x2fe700e1682df1e1,0x595504b550e01e10,0xe10e344f34e000fe,0xf02fe55e0ae13e04,0xe13c3c3e17b2e518,0xe3cce130e1ee1df9,0xdf1461e1f02df111,0xe100e1525206fa92,0x1df1e13b41e10442,0x1f02df0e13303b0f,0xe132377ad1df5e,0x3ae72e304fe2110e,0xee7112df70be3223,0x2b92df04fe20e300,0xb3b20010e238e73e,0xe20011e2de3b223,0x4b551e01212df00,0xe07b36e000fe5955,0x3ae00e133fb1df31,0xaaf2e526f06fe5be,0xdf8e1732df1e19e5,0x1e10b7e18a1df7a1,0xa20e1412df11e5b0,0x70881df01b5050a2,0x712df1e064f003c,0x72e3c0e0101072df,0x4f1e70b1e013e02e,0x2df912df0e70e076,0x52e0773c001177d1,0x212e3c5e5c1f06fe,0xe100e1eaf12e01bf,0x3c01e10b5e12e0b2,0xdf4e50e121f100e,0xf792df00f6e56d,0xe05e1bb1df7b1df1,0x16c1df5e1491df11,0xb8b73b70b6c1df3e,0xe12df1e18be12df8,0x12e683f6e63e121f,0x1df8b1df19b9b30e,0x591df11e0440e1cb,0x3e17c1df1137f1e1,0xc061dfbc10bcd1df,0x10e01e18b8b73b7b,0x6bccbdf1df5ecb1,0x2df6f0ff5fc92df6,0xc127f37f16b0f6b0,0x1df4b1dfbc022dfb,0xdf12e01e12df005b,0x12df0691df010f02,0x512df18c1df0e04,0x6fbc00bdd1df0010,0x1bc50fbc612dfbc3,0x585f5e52e3cae50e,0x1792df3e11bf3c3e,0x9c1df9e13c2e130e,0xe1022df111e3c1e1,0x1df19e603f02fe60,0xe1073b00b0b9e1ce,0x100113e006fe50b9,0x12e01e13e07e1001,0x4f0afe67e01e104e,0xdf21e17b36e11e6a,0xfe100e19b12e00b1,0xe1b22df15e371301,0xf60633710011e600,0x31e16619fb8fd92d,0x2df0fa1df73c22df,0x6fe50e305e0b01b2,0xe171bf3e75e5a9f0,0xe16e74e1ae711777,0x17b31e12e908fe51,0x882df8e1ea1df21e,0xac1df8e122e100e1,0xf0e01e12b22b21e1,0xb36e002fe5902eda,0xe04e10e344f31e07,0xdf04eb060ee34e13,0xe051b51b0e010f81,0xe3aa1df309b9b31,0x1dfbe1df001100e1,0x11e00e1412df10ae,0xe011e014e30e02e,0x5091df0e55a2df55,0xe10e344f34e002fe,0x145109fe34e13e04,0x39e1df02fe01d4e0,0x546f08fe54e010de,0xe1baf8e120e134e,0xdf04e1932df9e10,0xfe51e1360df98f36,0x37e1744f8e71e308,0x6e92e0de35e1308e,0x90e50112e51e93e5,0xa1df21e17b31e12e,0xdf9e1000edaf8e15,0x50e10022b04e1a32,0x1e17b35e55cf0afe,0xe1eaf8e13a1df2,0x8e1791df00eab0e1,0x1e1bc1df0e1642df,0xb11462e1ab07fab0,0x1b51b2cf1a2df14b,0xf2a1df19b9b31e15,0x40e00e121f114a1d,0x11891dfabab11e04,0x411b41df0e1512df,0x1e1842df40cc1df4,0xbe32dfed1dffd1df,0xe5110e00e1aba0fa,0x5e4f515ab5ef1df1,0x6f73f2a2df5a02df,0x91dfab942dfab555,0xf1542df2e10a1dfe,0xdfab161dfab1bc1d,0x742df1ab1afabf32,0xabab414bb1f61df1,0xcf43a2df441881bb,0x5430f454c02df443,0xff91dfaba42dfab1,0x41df11512df11a1d,0xffd1dfcc1df44111,0xf18810b3e1dfed1d,0x2df242dfab44042d,0x11ababc0f4abab14,0xdf8071df811342df,0x54e00e1071dff61,0xdfe01e63e390204b,0x1ae32e10e09b5e30,0x5fe11e64cf08fe60,0xf1000e21bf21e130,0xc01122e100e1982d,0x4e00e1152df100e3,0xff1df30090204b05,0x22dfee00ea2a21e3,0x2df0e344f3e3be01,0xe3261df4e310e3c7,0x2b07fe72e20afe5a,0x2b552b2b5001552b,0xe50821df452df06e,0x30e10b05fe19908f,0xe1a82df1001e20e1,0x10022b00e12b1100,0x2edaf4e00e1552df,0x5e307fe00e900ce9,0x24e0ce310e3d72df,0xb4e0be692204b2,0xe10e3de0b81df0e,0x13e22e61e03e22e3,0x3e20e12e34e1225e,0xf8e12e666f2e65e1,0x2e34400e9b170e1d,0x2110e30e11e9b0e1,0x223309fe72e304fe,0x6fe20e3004e2ae3,0x222df9e73e26a2df,0x82df0e210e20bbe7,0xec1e2ecec2100e2b,0x171df1b52df122ec,0x5fe72e203fe66e7,0x1e23e60222b2b5e6,0x3e27a2df04fe21e6,0x113b3b8e1005fe1,0x2df2201e10e203e1,0xf6e04e2981df22fa,0xf4e33e0132df032d,0xe3001c81df3c81d,0xeb069e01e20e31e2,0xdf035f440a81df04,0x42df6e0a2a2008a2,0xe0188333e0f32df0,0xe3361df35cd81df0,0x224f1e324f0e3246,0x9fe73e29a2df08fe,0x5c5c31100e26e5c0,0xf15c225c5c0e2122,0xe62e2177131362d,0xe7166cf2aa2df62,0x62df2125c77172e1,0x271df1662df15c25,0xdf00e10afe006fe2,0xf2bf315e010e0e72,0x26e9c6e75e01e22b,0xb05fe72e22e10f9e,0x23e2b3e10f1222b2,0xdf862df3222b2b1e,0xe2ca2df06fe23b21,0x2001223b3b07fe73,0x1e23b3b220013b3b,0x3bfa62df0223b3b,0xfe73e2da2df06fe2,0x2200e29b23e39b05,0x9b3229b9b1e29b9b,0xfea2df44646436af,0x1b40df2b40df2b9,0x32dfd41df612df01,0x784f7142df242dfe,0x44018814471e1df,0xdf3241e9b44880e3,0xf6af0e3e21df3b62,0x7e696604bae6e21d,0xe01000e1ce307fe0,0x3f07e64af66eb663,0x11de30e0ee12e60b,0x1e1281df381df00,0x2e1dfee104fe612e,0xdf2e1383b62df5e1,0xde32e011181df481,0xe39e0342dfce01e4,0xe6133581df681df6,0x31e1ee3de16e306f,0xe07e696604bae68e,0x1e13e03e12030bf,0x996e63e96e66e98e,0xb22b23e121305fe1,0xdf1100e14b0e11e2,0x169cf06fe60e1172,0x3e12130e10b05fe,0x1000e1eaf13e073b,0x94e1c2e90e1372df,0x2992e1c5e90e1c2e,0x81922df688622b2b,0xf472dfa01c1df180,0xb222b2b226882a28,0x2df861e2b22b22b2,0x3e1c0aa131df639,0xe15170df5002df1e,0x1e04e10afe011e04,0xdf7729e01e12e01,0x9322a60df882e2a6,0xf991df8e34b352e3,0xfe302e313787812d,0xa2a2e21e0be32207,0xafe090204b0500a,0x72df1e0107b03fe3,0x4fe5990afe53e05,0x32e5222b122b2b1,0x1df1492df82e022b,0x155531df0e50e023,0xf1270f70f2e2100,0xf70f2270f70f227,0x108cf22b2df70f07,0xdf4e0b1422df1010,0x1e000feec9e0b422,0x80e0331df1592df8,0xe08bbf631dfc82df,0xb050e05f3f511e32,0xfe0522dfae090204,0xe0100b00b01fe300,0x33710015e0672df2,0x13af84c4c502df17,0x4c284c4c2802df4c,0x5bf13f3b2df4c04c,0x822df722df3e0b4c,0x3719e0b722df6e0b,0xf88e377337731773,0xe19b81e038f1692d,0xe00e9006e94bee61,0xfe7d0ae601fe302f,0xb2112130bfe19908,0xe1d82df4e11e2b22,0xf2e94e340df2e900,0x2e340df5e90e340d,0xa91df0ec30df7799,0xdf6351df87b12df6,0x7432df7718771d22,0x2dfaec30df0e7ecf,0x86860e21ec30dfd5,0xff9fe82df80a72df,0x3029908feeb08fb,0xdf0451df80c12df6,0x232323e018001e22,0xb1e0bbbb8e322332,0xb3e12e21e11e6ebe,0xf0df24b2df5211e3,0xe10cfe3b7bde155b,0x4e11e32e0113b3b6,0x8fe1ae090204b05,0x3102df1e10ae19e3,0xb2df50112154e153,0x1aafbe155d3febf5,0xe00e18e321300fe,0xe7f00100100e19b1,0xb8871001009e1585,0xe012e00e127f113,0x10e00e10e00e1001,0x2202f882e202f002,0xf002f02f2202f02f,0xf1e70e3f26b2df02,0x551df87d12df912d,0x32df232df1f22df0,0xe00b4c1df0018003,0x889f82e000fe9b1,0x62e900189f9b9b0e,0x2b2b22e64b64e9ee,0xdc1df44532df1e62,0x222b4421e602e616,0xce67b632e6162df6,0xf50145154541e522,0x52455244a6f47b2d,0x1101003e10100e,0x8af461df8af10011,0xaf24342262df0440,0x1df04f82df408af8,0xe10bd71df111e047,0xebb2bb2e2bb7720,0x42bbbb96fbb8b2df,0x8bb91df2e5c54225,0x832df34437f41df7,0x52df2e5c0e714771,0xe5cfaf562df4e5ce,0x3571df34092df434,0xe902fe50e21e5c1e,0xb20b8e002fe54b04,0x1e55e01e54e02b22,0x4e00ebb2bb2e25e0,0xe03323206fe0205,0xc82df6e01031e02,0xb056e02e64646e01,0x73b10b0cfe090204,0x13e02031e071e01,0x3e91e012e0109b1e,0x5d4e90e5d2e92e5d,0x32df3e101010e01e,0x5e5d0d1df01006,0x22b40122b10d1df,0xdf402b2b2234222b,0x2df411671df04192,0xe1771df871df14d8,0xdf4e92ef30df2e90,0x8c332e8c4e94ef30,0x1df7a12dfc91df2e,0x71b32df734773705,0xff52df2e8c0e7147,0x33ef30df4e8c062d,0xdf41272df34438c3,0x2971dfa71df14e82,0xeeb2e92eeb6e90e,0x22b2b10e91eeb4e9,0xfec1df4292df42e1,0xc32dfd32df11fc1d,0xb5d1df04d1df1104,0x4222b24422122b10,0x71df144112b2b223,0xe10371df1eeb113,0xab2df55012515e3b,0xb2250201df2db2df,0x1044017fe3b552e3,0xe5113bb71df2e3b1,0xfbb2df5502e64541,0x24552454dcf4eb2d,0x732df3e10100e5,0xaf542df111d1df01,0xf11d1df001100a,0x62df044000f561df,0x441000f00f243429,0xf440e11e09b41101,0x642df46e07e4fb2d,0x447300a62df0e044,0x800372df0101003,0x44eaf4012e0e71df,0x440e62e21773e100,0x2266244c6f4cb2df,0x77113442e1233166,0x1314411ee9b0e711,0x1fdeeb0e1331e9b1,0xf1121f101016eebe,0xaf742df110e01127,0x9b0b3e1df001100a,0x7e40e12e011010de,0x1df2e04842df40e0,0x300e62df3b4473e,0x1e0b5e1e71df3e80,0x4cbcf4c902df7337,0x701dfdbf0c2df4c0,0x5e0b822df0b1e74c,0x5338f692df3e3737,0x60e54b2df0e502e,0x1e5db2dfab2df550,0xf4e50e37e5fe1df0,0xf02e56e8c7e50c1d,0x34e5222e50dda92d,0x5eb1dfdb1df1e58c,0xeb2dfbb2df550e05,0x91dfae5de1df01e5,0xe52d1df2e52e655d,0xdfd6f460df01e63,0xc1f5e6c92df5e646,0x35a2df31e0952e06,0x5004e10e3ba1df2e,0xbe39e55e0be]) s20_cfg (s20_l_6) s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := [[w22,w3,w1,w2,w0,w9],[w3,w46,w1,w2,w0,w9],[w3,w17,w1,w100,w2,w0],[w3,w17,w1,w2,w0,w9],[w3,w1,w30,w2,0xffaaaaaaffaaaaaa,w0],[w3,w1,w30,w2,w0,w9],[w3,w1,w2,w38,w0,w9],[w3,w1,w2,w0,w9,w31],[w3,w1,w2,w0,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 580) (nx := s20_x_6) (decHints s20_P 298 [0x3ca1df31e08c34e0,0xf52e060e35b2df0e,0x6e32e56e06e58e1d,0x600e6502e51e02e5,0x3dddc31e61e8c665,0x6cb2df0e61e8c5e6,0xce61e32e636e600e,0xdf0e091e208fe022,0x2335e20e060e0fa2,0x10f0bfe03e22e01e,0xe060e36b2df3e32e,0xe3661df1e39c10f2,0xf003e10f0e08c8c1,0xe0202e10f0e08a2d,0xe0960e101fe309f,0xe6be35e60efe03e1,0x62e066081df60e07,0x62e7d9e063e0602e,0x32e07a2df06dccc,0x1e61e05503e7d1e,0x2e5dde07d05e7d6e,0xe0cc0e3dc3dc0e0,0x332e0ca2df03e5d,0xe0601e5d0e0fb2df,0xe5d1e05d00f71df2,0xc92df6030a92df4,0x2df0e0a51df951df,0x2df3eeb3d1df00fb,0x4002a2df3a2df51a,0xf366e1df7e1df005,0x17f338a2df33861d,0x3da2dfea2df3eeb3,0xeb0066060e320f43,0xeb0e6ebe1f40e03e,0x5e]) s20_cfg (s20_l_6) s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := (s20_d_7_0 ++ (s20_d_7_1 ++ s20_d_7_2))
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append s20_l_7_0 (LevelN_append s20_l_7_1 s20_l_7_2))
def s20_x_7 := toC16 s20_d_7
set_option maxHeartbeats 0 in
theorem s20_n_7 : 309 = s20_d_7.length := by decide +kernel
def s20_d_8 : List (List Nat) := [[w6,w4,w3,w1,w2,w0],[w6,w3,w1,w2,w0],[w27,w4,w3,w1,w2,w0],[w21,w4,w3,w1,w2,w0],[w11,w4,w3,w1,w2,w0],[w39,w4,w3,w1,w2,w0],[w10,w4,w3,w1,w2,w0],[w13,w4,w3,w1,w2,w0],[w15,w4,w3,w1,w2,w0],[w80,w4,w3,w1,w2,w0],[w12,w4,w3,w1,w2,w0],[w29,w4,w3,w1,w2,w0],[w18,w4,w3,w1,w2,w0],[w68,w4,w3,w1,w2,w0],[w24,w4,w3,w1,w2,w0],[w57,w4,w3,w1,w2,w0],[w64,w4,w3,w1,w2,w0],[w4,w33,w3,w1,w2,w0],[w4,w7,w3,w1,w2,w0],[w4,w22,w3,w1,w2,w0],[w4,w3,w46,w1,w2,w0],[w4,w3,w17,w1,w2,w0],[w4,w3,w1,w30,w2,w0],[w4,w3,w1,w2,w38,w0],[w4,w3,w1,w2,w0,w31],[w4,w3,w1,w2,w0,w5],[w3,w1,w2,w0,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 309) (nx := s20_x_7) (decHints s20_P 1672 [0xe9261df0e90b3e9,0x1df992971df20e9c,0x4b4b99381df0e958,0x9c994b4b994b4b99,0xb994b4b994b4b20e,0x22b2b22e4b0e94b4,0xf42f45fc0f51fb2f,0xb22b22b2d2f12f25,0x31f50f62f52f2b22,0x82f9c9c981f992f9,0xc72f0e4bf4f9a2f9,0xf20fd0fc4f41f9c9,0xbfe2f84f32fd4fc2,0x9c4d9cb4f9ccd9c6,0xb09174fa0f77f91f,0x1c51dfa1f0904b14,0xf1871df07b17b0ed,0x81df1bd1681df171,0x2bf5c7f1e50b0b02,0xf12fb7f50555f515,0xb0a1f2e10105584,0x2bf8bf2bf17bf0e,0x201a7f02bf15f2bf,0x20b3ed2930e54f39,0xf27be0f3161df30b,0x1df330f2781df3d7,0x2e254f7727b7b318,0xd248f54f354f254f,0xf2f79bf75f2e7b34,0xbe0f1e7b7715f737,0x4b691305f68f32e7,0x10b10b171f1964b1,0x5cebf5cd7f1061df,0x1df6c0dfa8f7b17b,0xd71df63f1771df67,0xc5f613a1df13f73f,0xbf633f2e65c6d5f6,0x88f5c5c16a0f50fd,0xf1b8f1158f1143f1,0xf5ccbf5c95f5c1e5,0x5f13f73f63f15c05,0xf0e90b3e94bf08fa,0x71df0e97b0e9b51d,0xe9691df0e94b992,0xb2e93e4b2e9d81df,0xfe8f622b2b2992e4,0x626f55fd8fc8f606,0xf6c1f62b22b2622b,0xb1f1954b14b59116,0xa4f1eecf0f1151df,0x9f85f10b0b1171df,0x81dfa9fbd1791df9,0x6f515ec529f0e51b,0x520fc0f5cf51cf50,0xe0b1b1f10becec5,0xcf7fec10b10b139f,0xe0df1ecf2fec19fe,0xd9203f58f16e0df5,0x70b20b7f0f2921ea,0x6f21e7ba3f7a51df,0xabf30f2891dfd9f5,0x2ad2e2ad772881df,0xe7badcd27cfad2ad,0x76cf7f7f766f4cf2,0xbb9f3e7ba3f778bf,0x3cf95fc3fb3f1e7,0xf4b04b1c201df1c9,0xb085f05af95bf8c,0x60df356f027f00b0,0xf96fa6f071df30e1,0x9fd71dfd1f33a1d,0xcf8f1c31cc9f1c00,0xf31fdcf1c01c16f1,0xf0df030bf0df1c74,0x33cf3d3f2e003f0c,0x8fa5f96fa6fd1f3e,0x9907b1e0b2e94bf0,0xe9981df0e9a61df,0xe9991df0e9b61df,0xb99ae4b3e9c61df,0x2b22b21e0bf6f6e,0xb0b00c5ff1f0022b,0x7b1e0b0920e90f0,0x1df0e0ba81df0b0b,0xf0e0ba91df0e0b86,0x7b2293f21e0b961d,0x7f90f090f290f27b,0x6f0b7b3e0b041f20,0x2e7b4cf1e7b5e0b3,0xb0088f98f07b75f,0x97f90e0b04b4b0e,0xd41df0b0b07b2e0b,0x1df0e0b151df0b0b,0x71e0b761df0e0bb9,0x2f45fb5f602e63b6,0xd0b39f7e0b79f16c,0x73b0173b11e0bf,0xb04b4b0e0b00169f,0x7b2e0b0b31df90e0,0xdf1e0bc41df0b0b0,0x51df1e0b5a1dfc81,0xbc51df0b0b951df8,0xce6f73371e0b76f0,0xfd2f57fac0ac26fa,0x7e0b86f0b1e7ace2,0x3e5f47f3e37377bf,0x1df9917b9914b2e9,0xbbf0e9e81df0e963,0x99f9f0e9c91df0e9,0x4b1e92e4b4e90e0b,0xfbf2e122b2b1994b,0x2b2122b176f0b10b,0xb3e909f1bcf12b2,0x1df0e94b9923f0e9,0xd91df0e938f0e9f8,0x92e4b2e9531df0e9,0xf93f2e7b992e4b5e,0x77c7f7f3f729f7e4,0xdf4af1e7b3af1e7b,0x910b3e9c9fd5f141,0xdf9917b0e9e21df9,0x9e91df9914b99131,0xe92e4b6e9331df0e,0x2e122b2b1994b4b2,0xb2122b1e6f1241df,0xf0e9f8f114f12b22,0xe96af9900b0e967,0x91df0e989f9907b,0xe9ee4b99231df0e9,0x22e01cf07af03020,0xb591333f53f3e323,0x21252e21e54b1954,0xe7b5572f26a1df5,0xf1191df134f10b0b,0xdf3b64f1b21df1f0,0xe7b3b3bf3bed1f91,0x17179f0e137f10b2,0xdf1b41df14e7b77,0xf1e54b1954b591bf,0xa1df67af2e63c5e4,0x146fb1f16c4fb2f7,0xb17b3c551df3c34f,0xb10cf59f49f04f7,0x1df251dfe41df10b,0x37f124f87f71f10a,0x1df0b0b36f0b3c3c,0xbf41df10b1b1f165,0xf3c66f3c186f0b10,0x51df13c9bf3c051d,0xcf0df43f1451df3,0xb6f954b8a1df4b59,0x1f6f00fbf14b0e9f,0x4f505c8f51533f3f,0xf58da1f55d4f42f4,0x37b07b7be51df364,0x1e41df317fd6f1af,0xb0acf185f1391df,0xd0e1f41df101010b,0xb0a1f0f51df0b0f,0x101d51df3e36cf31,0x2e24b1924b291177,0x666bf2aa1df620e6,0xe710b194f10b134f,0x11e7ba3f77172e10,0x12a1dfe61dfd61df,0xa3f1e7bfcfecfd7f,0x2d3f1f61df13e7b,0x4bba1df4b29010f0,0x23af24b0ccfe1f92,0xf010f210f27b7b2,0x64f00b4f2ca1df1,0xdf1e70b0701df00b,0xbe0f31e0719f7051,0x91df471dfd61df07,0x3e7b028f65f56f05,0xf07b7be0f2e7bb9f,0x34af10010cbf571d,0x964bda1df4b69663,0x601e64b083f6d0df,0x101691f52fea1df,0xb02cf00b0e41df0,0xf37b3d61df1e02e1,0x3f12e3b3f317b39c,0xe71dfe3fd1f0f5f6,0xf063f1081dff71df,0xf7d173b3b71001d1,0x7d04b1e0b0917de8,0xe0b7dd0f51ffa1df,0x1173b18e0b651df3,0x73b07b1e0b0371df,0x1491df00b46f10,0xe0b18f0b0b0291df,0x8f5d241df73b3b73,0x2f25f0b1df5d05dd,0xe0b4b1e0b090b5d3,0x3b73b74e0bf51df7,0x1e0b7a71df7073b0,0xdf0b0b8f1a1df07b,0xb8d0bc6f2e0b481,0xb141dfebf1febbcf,0xfebc1feb14feb9be,0xb77f62f1b1dfeb53,0xeb96debeb9741dfe,0xdf98f9b9bb41dfeb,0xdf491df451df351,0xfd51df69f6e0df5e,0xf461df47fa7f1a1d,0xdf561df661df361d,0xf0b78fbdb0f0b4a1,0x9bf61df721df821d,0xb68f9b571df9bc3f,0xf9b9bb71dfc71df9,0xdfe71df9b9b30f40,0x6f13f73f081dff71,0x73f96fe3fa6f96fa,0xf8c8c6a1df13ff5f,0xf5cffa1df7a1df07,0x57fb7f0b1df44fb5,0x8c7cf8caa1df3e4b,0x3e4b8c48f8cca1df,0xdcfdbf1b1dfea1df,0x4b67f2e4b]) s20_cfg (s20_l_7) s20_n_7 rfl (by decide +kernel)
def s20_x_8 := toC16 s20_d_8
theorem s20_n_8 : 27 = s20_d_8.length := rfl
def s20_d_9 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_9 : LevelN true s20_T 9 s20_d_9 := levelStep_fast (nl := 27) (nx := s20_x_8) (decHints s20_P 42 [0xb4b74f4ba0f4b31f,0x45f4b12f4b41f4b7,0x7bc2f4bbd6d72f4b,0xf84f51fd2fc0f7b,0xbb2fcdb0f25fe2f2,0xf7b30f7b42f7b4d7,0x50f40f62f52]) s20_cfg (s20_l_8) s20_n_8 rfl (by decide +kernel)
def s20_x_9 := toC16 s20_d_9
theorem s20_n_9 : 1 = s20_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 10 := lowSearch s20_B s20_l_9 (by decide +kernel)

def stop_T : Nat := 1522186618931235840
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,32,33),(1,8,10),(2,18,22),(3,2,10),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[1,2,3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact stop_s_0
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,14,15,16,17,18,19,20,21,24,25,26,27,28,29,33,35,37,39,42,45,46,47,48,49,50,51,52,56,58,60],[0,1,2,3,4,5,6,7,8,9,12,13,22,23,30,31,32,34,36,38,40,41,43,44,53,54,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 (Nat.pow 2 32 - 1) 32 32 (Nat.pow 2 32) (mkRep 32 32) (Nat.pow 2 1024 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w4,w3,w1,w2,w0,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x2ffe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16924557454778315775
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 33) (p2 := 41) (p3 := 45) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127780__k13

theorem PEqualNP.Outside.V_meta_127780__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924557454778315775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924557454778315775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127780__k13.upper, PEqualNP.Outside.V_meta_127780__k13.lower⟩
