import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127681__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 18374966859414961920
def w18 : Nat := 15914838024376868060
def w19 : Nat := 13889313184910721216
def w20 : Nat := 17940362863843014904
def w21 : Nat := 14178673876263027908
def w22 : Nat := 4919131752989213764
def w23 : Nat := 18446462603027742720
def w24 : Nat := 18446727516610621680
def w25 : Nat := 18229723555195321596
def w26 : Nat := 868082074056920076
def w27 : Nat := 18420003542893920160
def w28 : Nat := 6845575888801652480
def w29 : Nat := 18014673391583296000
def w30 : Nat := 70369817935872250
def w31 : Nat := 17364456273855836410
def w32 : Nat := 17316604797659443280
def w33 : Nat := 12295014589755599520
def w34 : Nat := 6147507294877799760
def w35 : Nat := 12249977906276641280
def w36 : Nat := 18422818335611355050
def w37 : Nat := 47851476196393130
def w38 : Nat := 6124988953138320640
def w39 : Nat := 17294086455919964160
def w40 : Nat := 18442521884633399280
def w41 : Nat := 67555025218437360
def w42 : Nat := 1080880403494997760
def w43 : Nat := 18413248040372076424
def w44 : Nat := 14699973487531969536
def w45 : Nat := 18371495701205264896
def w46 : Nat := 7378697629483820646
def w47 : Nat := 14757170082422194176
def w48 : Nat := 17361376567555522560
def w49 : Nat := 17149969068787297792
def w50 : Nat := 6121611201877398772
def w51 : Nat := 71776119077928960
def w52 : Nat := 18370444568088866304
def w53 : Nat := 1296755218007916544
def w54 : Nat := 17226248787493645824
def w55 : Nat := 13474975696904305408
def w56 : Nat := 17650732843681447936
def w57 : Nat := 18082228416801733360
def w58 : Nat := 18446649520004508160
def w59 : Nat := 15996728705539886080
def w60 : Nat := 8427489396000060660
def w61 : Nat := 17650807902529930308
def w62 : Nat := 18082139425079339520
def w63 : Nat := 14699974363705298124
def w64 : Nat := 9838338564826909900
def w65 : Nat := 15948877959487933440
def w66 : Nat := 6148820867675914240
def w67 : Nat := 18226291996584102912
def w68 : Nat := 6196765072216249600
def w69 : Nat := 6148914326164296960
def w70 : Nat := 14757394382794312704
def w71 : Nat := 17937986853574576128
def w72 : Nat := 3746713415867891712
def w73 : Nat := 8574984534393648896
def w74 : Nat := 57421771435671756
def w75 : Nat := 1220494122279768304
def w76 : Nat := 18446724286795214336
def w77 : Nat := 17207390840222969548
def w78 : Nat := 18398892232440938240
def w79 : Nat := 17216886076613765802
def w80 : Nat := 9871759028214794376
def w81 : Nat := 12321754755499010730
def w82 : Nat := 4966983229185606894
def w83 : Nat := 6196671613727866880
def w84 : Nat := 14719114078010526788
def w85 : Nat := 17169109659265855044
def w86 : Nat := 2516987647930278638
def w87 : Nat := 9847833801217706154
def w88 : Nat := 66992066674950382
def w89 : Nat := 18370463191067066096
def w90 : Nat := 18370182884321394688
def w91 : Nat := 17225987103726174208
def w92 : Nat := 1085086035472220160
def w93 : Nat := 1220475499301568512
def w94 : Nat := 76279718706348032
def w95 : Nat := 17149970090989514478
def w96 : Nat := 17505529139060285952
def w97 : Nat := 2521771846362145314
def w98 : Nat := 17651002172490708212
def w99 : Nat := 3674993371882992384
def w100 : Nat := 723578337436019370
def w101 : Nat := 5832250510525092080
def w102 : Nat := 18226345803934399728
def w103 : Nat := 3526372316402430192
def w104 : Nat := 18446686903399861248
def w105 : Nat := 2497847057451721386
def w106 : Nat := 12307399677712313036
def w107 : Nat := 12614488001201809920
def w108 : Nat := 4919281870686178508
def w109 : Nat := 13527593556008217258
def w110 : Nat := 17207315197258934784
def w111 : Nat := 18446742978492890880
def w112 : Nat := 14766965554206919918
def w113 : Nat := 14747824963728362666
def w114 : Nat := 15982242639840564480
def w115 : Nat := 8598835140628919040
def w116 : Nat := 7397838219962377898
def w117 : Nat := 8426363478913086704
def w118 : Nat := 8646704578378548224
def w119 : Nat := 12288259087233755784
def w120 : Nat := 3732415143318664140
def w121 : Nat := 14920368394347727872
def w122 : Nat := 9857403804399208584
def w123 : Nat := 18226292872757431500
def w124 : Nat := 15924971278159633664
def w125 : Nat := 4957412933946328268
def w126 : Nat := 9799982325021313024
def w127 : Nat := 9857404096456984780
def w128 : Nat := 18374686483949813760
def w129 : Nat := 8608349214746279936
def w130 : Nat := 8584554829632927522
def w131 : Nat := 15963252459116748168
def w132 : Nat := 12250071364765024000
def w133 : Nat := 17197820544983690922
def w134 : Nat := 8594125124872206148
def w135 : Nat := 6144129543616877892
def w136 : Nat := 12316969972951591662
def w137 : Nat := 13513256877861419912
def w138 : Nat := 17159539364026576418
def w139 : Nat := 17149707385019826176
def w140 : Nat := 2449995581255328256
def w141 : Nat := 15986934255957377024
def w142 : Nat := 18394107449893519172
def w143 : Nat := 12259548201515919906
def w144 : Nat := 2459715994191571626
def w145 : Nat := 4971767573646361668
def w146 : Nat := 12249978636421081770
def w147 : Nat := 14771750482783227084
def w148 : Nat := 18081952508102574080
def w149 : Nat := 280375465148160
def w150 : Nat := 12614301084225044480
def w151 : Nat := 5832161518802698240
def w152 : Nat := 364510094925168640
def w153 : Nat := 6172840429334713770
def w154 : Nat := 14738254668489084040
def w155 : Nat := 12297641735351828480
def w156 : Nat := 3689292520605548544
def w157 : Nat := 13522827173100698538
def w158 : Nat := 3675217672255110912
def w159 : Nat := 13489312229022214656
def w160 : Nat := 14700029562624999168
def w161 : Nat := 3508357643010846896
def w162 : Nat := 15982393049595305420
def w163 : Nat := 8589302374813881600
def w164 : Nat := 9838301035402668714
def w165 : Nat := 17216923606038006988
def w166 : Nat := 17149931685391944704
def w167 : Nat := 13474826163322893056
def w168 : Nat := 9857254562875572428
def w169 : Nat := 15924952586461957120
def w170 : Nat := 9800057091812019200
def w171 : Nat := 8574909767602942720
def w172 : Nat := 4957338167155622092
def w173 : Nat := 17207409531920646092
def w174 : Nat := 2450014272953004800
def w175 : Nat := 8646629811587842048
def w176 : Nat := 4899991162510656512
def w177 : Nat := 13546546207307792384
def w178 : Nat := 18226067696211984384
def w179 : Nat := 14920144093975609344
def w180 : Nat := 18432388630850633676
def w181 : Nat := 3526318509052133376
def w182 : Nat := 220394906815758336
def w183 : Nat := 14771525306237779968
def w184 : Nat := 17149894301996591616
def w185 : Nat := 15924821744578221312
def w186 : Nat := 13474957005206628864
def w187 : Nat := 8574947150998295808
def w188 : Nat := 4957412349830775876
def w189 : Nat := 1224997790627664128
def w190 : Nat := 18384537154654240546
def w191 : Nat := 3684563667122271010
def w192 : Nat := 6125175870115086080
def w193 : Nat := 15987159432502824140
def w194 : Nat := 14699749187159851008
def w195 : Nat := 17216698429492559872
def w196 : Nat := 264913582878960
def w197 : Nat := 18432107379212156928
def w198 : Nat := 18432387754677305088
def w199 : Nat := 13527405908887011328
def w200 : Nat := 18422537230001766400
def w201 : Nat := 18389041707765399552
def w202 : Nat := 18422817605466914560
def w203 : Nat := 8102099357864587376
def w204 : Nat := 13524516048731159472
def w205 : Nat := 8606510212828919664
def w206 : Nat := 17330115802703130752
def w207 : Nat := 17908837185407744136
def w208 : Nat := 4391076639198428400
def w209 : Nat := 17582321230185296896
def w210 : Nat := 17601461820663854148
def w211 : Nat := 4593741714853740480
def w212 : Nat := 18429010879589711808
def w213 : Nat := 4539697694678990592
def w214 : Nat := 597861973183170636
def w215 : Nat := 5497853135693827148
def w216 : Nat := 14159533285784470656
def w217 : Nat := 17699416607230588320
def w218 : Nat := 3539883321446117664
def w219 : Nat := 14450019894223751304
def w220 : Nat := 18162168529976884236
def w221 : Nat := 14142644529479861316
def w222 : Nat := 17351508227355635916
def w223 : Nat := 14754017507706719424
def w224 : Nat := 4968672104816067828
def w225 : Nat := 10342674360942759816
def w226 : Nat := 17339123139398922400
def w227 : Nat := 17917844522103535784
def w228 : Nat := 5479838462302243852
def w229 : Nat := 17870556004450629632
def w230 : Nat := 14703351238792891404
def w231 : Nat := 8070573679429316608
def w232 : Nat := 9291067801709084912
def w233 : Nat := 13835269164735971328
def w234 : Nat := 8390334132129920112
def w235 : Nat := 864704322795998208
def w236 : Nat := 614750729487779976
def w237 : Nat := 9869789184413698296
def w238 : Nat := 4918005835902239808
def w239 : Nat := 9280934547926319308
def w240 : Nat := 17654379923751630080
def w241 : Nat := 17673520514230187332
def w242 : Nat := 12682330067674640384
def w243 : Nat := 5692636791740321536
def w244 : Nat := 13892690936171643084
def w245 : Nat := 17312101129311547456
def w246 : Nat := 13511005043687472000
def w247 : Nat := 54044020174749888
def w248 : Nat := 307375364743889988
def w249 : Nat := 5711777382218878788
def w250 : Nat := 9836011671804479616
def w251 : Nat := 14429753386658220096
def w252 : Nat := 14468034567615334600
def w253 : Nat := 327641872309421196
def w254 : Nat := 3963228146148325120
def w255 : Nat := 17307597460963651632
def w256 : Nat := 14123503939001304064
def w257 : Nat := 55169937261723844
def w258 : Nat := 18062524867779689130
def w259 : Nat := 14846905667382070794
def w260 : Nat := 10127624197330734220
def w261 : Nat := 4551519824092217130
def w262 : Nat := 17510262536618963712
def w263 : Nat := 13871298511519137920
def w264 : Nat := 866956156969946120
def w265 : Nat := 768438411859724970
def w266 : Nat := 7668058320836127338
def w267 : Nat := 18392981532806545216
def w268 : Nat := 3074316605982386858
def w269 : Nat := 922126094231669964
def w270 : Nat := 16909585770718358186
def w271 : Nat := 6143003626529903936
def w272 : Nat := 17938111029669066992
def w273 : Nat := 12150897202622933152
def w274 : Nat := 6533133897166379690
def w275 : Nat := 10304393179985645312
def w276 : Nat := 12610271374108307200
def w277 : Nat := 1083695196212432650
def w278 : Nat := 11596945995831746800
def w279 : Nat := 1083132237668945672
def w280 : Nat := 4679311413463761136
def w281 : Nat := 18377781652132396810
def w282 : Nat := 9259542123273814144
def w283 : Nat := 68680942305411316
def w284 : Nat := 5476460711041321984
def w285 : Nat := 12898506148373639936
def w286 : Nat := 17050888365133589664
def w287 : Nat := 11595820078744772844
def w288 : Nat := 18037191733322775120
def w289 : Nat := 14411738713266636800
def w290 : Nat := 3673304496252531450
def w291 : Nat := 18028747355170470450
def w292 : Nat := 345656545701004492
def w293 : Nat := 4251462920413657856
def w294 : Nat := 18430136796676685764
def w295 : Nat := 633891319966337228
def w296 : Nat := 778571665642490574
def w297 : Nat := 18017488184300730890
def w298 : Nat := 10088217099286645760
def w299 : Nat := 8286749760128316160
def w300 : Nat := 4669178159680995532
def w301 : Nat := 15875430926332779600
def w302 : Nat := 5826620925090222300
def w303 : Nat := 4665800408420073664
def w304 : Nat := 12695841072718327856
def w305 : Nat := 10091594850547567628
def w306 : Nat := 16915778314696714944
def w307 : Nat := 12541590431802895884
def w308 : Nat := 17555862178641408930
def w309 : Nat := 3490342969619263600
def w310 : Nat := 18228597638108347640
def w311 : Nat := 1128731879691390890
def w312 : Nat := 886096747448503372
def w313 : Nat := 13853283838127554624
def w314 : Nat := 904111420840086668
def w315 : Nat := 13901135314323947754
def w316 : Nat := 913681716079365294
def w317 : Nat := 9277556796665397440
def w318 : Nat := 8084084684473004080
def w319 : Nat := 15402545749803718080
def w320 : Nat := 6704836252929907980
def w321 : Nat := 16927600444109941482
def w322 : Nat := 4629771061636907072
def w323 : Nat := 13763210471169638144
def w324 : Nat := 12286007253059807872
def w325 : Nat := 18134583561346022314
def w326 : Nat := 624321024727058602
def w327 : Nat := 8138128704647753968
def w328 : Nat := 6075448601311466576
def w329 : Nat := 18067028536127584954
def w330 : Nat := 759431075163933322
def w331 : Nat := 11529390970613309440
def w332 : Nat := 5764695485306654720
def w333 : Nat := 4921383587163161676
def w334 : Nat := 9839389423065401484
def w335 : Nat := 17215835218375274218
def w336 : Nat := 2461817710668554794
def w337 : Nat := 12144141700101089416
def w338 : Nat := 3674993375305596672
def w339 : Nat := 13889313185112050880
def w340 : Nat := 17072280788506026144
def w341 : Nat := 18446744069414584320
def w342 : Nat := 17361641480329937088
def w343 : Nat := 868082077290777804
def w344 : Nat := 18446744072648442048
def w345 : Nat := 17361641477096079360
def w346 : Nat := 4042322160
def w347 : Nat := 14757395255733783564
def w348 : Nat := 17072280788708142252
def w349 : Nat := 3689292523839356928
def w350 : Nat := 4557430890971578560
def w351 : Nat := 6872316419095150656
def w352 : Nat := 13889313181676863488
def w353 : Nat := 18428941610344513536
def w354 : Nat := 4557430887737720832
def w355 : Nat := 16204198715729174752
def w356 : Nat := 3435973836
def w357 : Nat := 18432388630837264128
def w358 : Nat := 18446687779573137408
def w359 : Nat := 3689292524041469952
def w360 : Nat := 2314885532974358688
def w361 : Nat := 18432332555744182272
def w362 : Nat := 13902824186733134064
def w363 : Nat := 17577817562038730736
def w364 : Nat := 18446744072850558156
def w365 : Nat := 14757451330624749312
def w366 : Nat := 17361641477111808240
def w367 : Nat := 1374463284883508300
def w368 : Nat := 3689348817318890700
def w369 : Nat := 13889313185719185648
def w370 : Nat := 12153149036662136992
def w371 : Nat := 15914838022018846800
def w372 : Nat := 3327647952707432110
def w373 : Nat := 2459565878785256106
def w374 : Nat := 4557374597896277004
def w375 : Nat := 3472328299461538032
def w376 : Nat := 3182967607031278764
def w377 : Nat := 2025524840544099420
def w378 : Nat := 15046755948164042832
def w379 : Nat := 17361641478443520080
def w380 : Nat := 15046755948703019120
def w381 : Nat := 11574427653553291392
def w382 : Nat := 17365863666171248640
def w383 : Nat := 2459565878650512034
def w384 : Nat := 18374910784321883136
def w385 : Nat := 18432332555744971788
def w386 : Nat := 14757451330826862348
def w387 : Nat := 14757395255531667456
def w388 : Nat := 3233857728
def w389 : Nat := 4278255360
def w390 : Nat := 4294901760
def w391 : Nat := 6872316419297266764
def w392 : Nat := 14757395259573989616
def w393 : Nat := 1080880404300316416
def w394 : Nat := 17361641480532053196
def w395 : Nat := 4539697693873671936
def w396 : Nat := 1085102595552362688
def w397 : Nat := 17361641477904543792
def w398 : Nat := 18229723554993205488
def w399 : Nat := 17216961134316923562
def w400 : Nat := 18229723554386857164
def w401 : Nat := 18446744069616700428
def w402 : Nat := 1157442766487179344
def w403 : Nat := 18229723551961463868
def w404 : Nat := 18446744070762025040
def w405 : Nat := 2863311530
def w406 : Nat := 14916149565009694464
def w407 : Nat := 2459565878212593800
def w408 : Nat := 3472328298653073600
def w409 : Nat := 217020518665817100
def w410 : Nat := 2459565878616826016
def w411 : Nat := 3689348817925239024
def w412 : Nat := 1085102592318504960
def w413 : Nat := 868082077088661696
def w414 : Nat := 1085102596360827120
def w415 : Nat := 13889313181878979596
def w416 : Nat := 14699973484310694912
def w417 : Nat := 3674993375104267008
def w418 : Nat := 18446687779573140492
def w419 : Nat := 18446744070223048752
def w420 : Nat := 14974415773995368448
def w421 : Nat := 3689348813882916864
def w422 : Nat := 14757395259776105724
def w423 : Nat := 12297829381765628032
def w424 : Nat := 14757395258765525184
def w425 : Nat := 14974415777229226176
def w426 : Nat := 17578661995559780352
def w427 : Nat := 18229723551152999436
def w428 : Nat := 1085102595754478796
def w429 : Nat := 18229723550950883328
def w430 : Nat := 4244438268
def w431 : Nat := 18446744073456906480
def w432 : Nat := 1085102592520621068
def w433 : Nat := 17361641481340517628
def w434 : Nat := 13889313185112837324

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 8585117788176414500
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (71777214294589695,5,[0,2,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(71777214294589695,5,[0,2,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,5,8,9,13,14],[0,1,3,4,6,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,32,256,512,8192,16384]
def s1_QM : List Nat := [1,2,8,16,64,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 6 6 64 1090785345 68719476735 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [36832]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 18068717411758045888
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [64,128,2048,4096]
def s2_QM : List Nat := [4,8,16,32,256]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 4 5 32 33825 1048575 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8536140394893047414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,32,64]
def s3_QM : List Nat := [1,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w3,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w4,w15],[w16,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 6944656592455360608
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [32,64]
def s5_QM : List Nat := [2,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 2 4 16 17 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w14,w19],[w16,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w14,w4,w2],[w16,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9178476093011689312
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,6,9,10,11,12,13,14],[1,2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,512,1024,2048,4096,8192,16384]
def s6_QM : List Nat := [2,4,8,16,128,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 63 8 6 64 4467856773185 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,1,3,4]]
def s6_d_4 : List (List Nat) := [[w0,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [1]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 26 [5368919590179348,2062173798914]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 6723976843408465232
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,6,8,10,11],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [16,64,256,1024,2048]
def s7_QM : List Nat := [1,4,32,128,512]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 5 5 32 1082401 33554431 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3761688987579986996
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32]
def s8_QM : List Nat := [1,2,8,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w4,w20],[w21,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w4,w2],[w22,w4,w2],[w4,w2,w15],[w11,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16091607007031779152
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [16,64,256,512,1024,4096]
def s9_QM : List Nat := [1,4,32,128,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 6 5 32 34636833 1073741823 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6870050270317335122
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (1085102592571150095,4,[1,3,0,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(14757395258967641292,4,[0,3,2,4],false),(14355442858917939,4,[0,2,4],false),(1095216660735,4,[1,0,2],false),(1085102592571150095,4,[1,3,0,4],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(3,0,1)]),(4,[]),(0,[(1,1,2)]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,6,9,12,14,16,17,18,20,24,27,30],[2,7,8,11,19,21,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,64,512,4096,16384,65536,131072,262144,1048576,16777216,134217728,1073741824]
def s10_QM : List Nat := [4,128,256,2048,524288,2097152,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 7 7 127 12 7 128 (ofL [72624976668147841,132104]) (ofL [1152921504606846975,16777215]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,4,2,6,1,5,8,9,7,10,3,11]]
def s10_d_4 : List (List Nat) := [[w3,w2,w5,w17,w23],[w13,w3,w2,w17,w24],[w11,w3,w4,w17,w24],[w9,w3,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w13,w3,w2,w17,w23],[w3,w4,w2,w15,w17,w23],[w11,w3,w4,w2,w17,w23],[w3,w2,w25,w17,w23],[w3,w4,w2,w17,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 53 [190875228314814464,1288069724424372800,5985657126243140113,5452049]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 5 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 5) (nx := s10_x_5) (decHints s10_P 30 [16365520301209977312,3533972346377375745,1966595]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 6179032973313070528
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,1024,16384]
def s11_QM : List Nat := [4,16,2048,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8585026528711287844
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,5,10,18,24,25,29,30],[0,1,3,4,6,8,9,11,14,16,17,22,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,32,1024,262144,16777216,33554432,536870912,1073741824]
def s12_QM : List Nat := [1,2,8,16,64,256,512,2048,16384,65536,131072,4194304,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [114656]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w3,w5],[w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w3,w2],[w13,w3,w2],[w3,w2,w25],[w26,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 6503297094361569856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[6,9,11,12],[0,1,2,3,4,5,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,512,2048,4096]
def s14_QM : List Nat := [1,2,4,8,16,32,128,256,1024,8192,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 2047 4 11 2048 8594130945 17592186044415 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,2,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s14_d_3 : List (List Nat) := [[w3,w4,w2,w27],[w28,w3,w4,w2],[w3,w4,w2,w29],[w30,w3,w4,w2],[w11,w12,w4,w17],[w3,w4,w31,w17],[w3,w4,w32,w17],[w33,w4,w2,w17],[w34,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [6923]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 9 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w14,w3,w4,w2,w17],[w3,w4,w2,w15,w17],[w11,w3,w4,w2,w17],[w12,w3,w4,w2,w17],[w35,w3,w4,w2,w17],[w3,w4,w2,w17,w36],[w37,w3,w4,w2,w17],[w38,w3,w4,w2,w17],[w3,w4,w39,w2,w17],[w3,w4,w2,w17,w40],[w41,w3,w4,w2,w17],[w42,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 9) (nx := s14_x_3) (decHints s14_P 42 [81348473283166977,6557605575637678891,10016304709228915457,155]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 12 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 12) (nx := s14_x_4) (decHints s14_P 27 [16183811040197214464,917532257126776850]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9176224258837741400
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[2,1,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,8,9,10,11,13,14],[0,1,2,5,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,256,512,1024,2048,8192,16384]
def s15_QM : List Nat := [1,2,4,32,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 31 8 5 32 35468117025 1099511627775 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,3,5,4,1,6]]
def s15_d_3 : List (List Nat) := [[w0,w3,w2,w43],[w0,w14,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w3,w2,w17],[w14,w3,w4,w2,w17],[w11,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 9 [14245123072]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 16 [6773731741790232640,482]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 8571588142974658048
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,16,20),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (281470681808895,4,[0,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297641735351828480,3,[1,3,2],false) := mkSlice (w := 17) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (18446462603027742720,6,[0,3,1,2],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(17294086455919964160,4,[0,1,4],false),(281470681808895,4,[0,1,3],false),(12297641735351828480,3,[1,3,2],false),(18374686483949813760,4,[0,1,2],false),(1085102592571150095,6,[0,4,1,3],false),(6148914691236517205,4,[2,3,1,4],false),(18446462603027742720,6,[0,3,1,2],false),(1085086035472220160,4,[0,3,1],false),(17361641481138401520,6,[0,1,3,4],false),(13889313184910721216,3,[0,3,4],false),(264913582878960,4,[0,1,3],false),(16557098929935,4,[0,1,3],false),(11574427654092267680,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,2),(1,3,1)]),(1,[(0,1,2),(0,0,2)]),(1,[(0,0,2)]),(2,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(3,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(1,[(0,1,2)]),(3,[(1,0,2)]),(3,[(3,1,2)]),(4,[]),(5,[]),(6,[]),(1,[]),(7,[]),(8,[]),(9,[]),(4,[(0,0,2),(3,4,3)]),(6,[(0,0,2),(0,0,1)]),(1,[(3,0,2)]),(6,[(2,0,2)]),(4,[(1,0,2),(0,4,3)]),(1,[(3,1,2)]),(4,[(1,0,2),(2,4,3)]),(10,[(0,1,2)]),(11,[]),(4,[(2,0,2),(3,0,2)]),(6,[(0,0,2)]),(8,[(0,0,1)]),(4,[(2,0,3),(3,4,2)]),(8,[(0,0,2),(1,4,3)]),(11,[(0,0,2),(0,1,2)]),(4,[(2,0,3),(1,4,2)]),(8,[(0,1,2),(3,4,3)]),(4,[(1,2,3),(0,4,0)]),(7,[(0,0,1)]),(6,[(0,0,1)]),(4,[(3,0,1),(3,0,3)]),(6,[(0,1,2)]),(3,[(1,1,2)]),(12,[]),(4,[(0,2,3)]),(7,[(2,1,2)]),(6,[(2,1,2)]),(4,[(0,0,2)]),(11,[(0,0,2)]),(11,[(3,0,2)]),(4,[(1,0,2)]),(11,[(0,1,2)]),(11,[(3,1,2)]),(4,[(2,0,2)]),(8,[(3,0,1)]),(4,[(0,0,3)]),(4,[(3,0,2)]),(4,[(2,0,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(3,2,3)]),(10,[]),(10,[(0,0,2)]),(4,[(3,0,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[9,10,13,14,18,20,21,22,23,25,26,28,29,30],[1,2,4,5,6,7,8,11,12,16,17,19,24,27,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [512,1024,8192,16384,262144,1048576,2097152,4194304,8388608,33554432,67108864,268435456,536870912,1073741824]
def s16_QM : List Nat := [2,4,16,32,64,128,256,2048,4096,65536,131072,524288,16777216,134217728,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 64 64 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,4,19,15,7,28,14,13,18,16,17,39,41,30,31,46],[27,64,23,44,51,24,69,11,55,3,76,71,8,47,38,66],[68,70,77,83,73,10,147,54,65,67,72,36,74,75,79,80],[82,42,48,53,56,60,81,92,93,175,189,63,78,123,129,136],[174,179,84,85,86,87,94,98,115,130,132,135,139,140,143,144],[151,155,161,162,163,195,50,2,89,90,95,96,99,100,111,114],[116,119,121,122,124,125,127,128,131,133,146,149,150,153,168,176],[187,188,194,197,222,223,235,61,12,88,91,25,106,108,110,112],[117,118,33,134,141,142,145,148,154,169,172,173,177,182,190,191],[192,193,198,52,208,313,97,101,103,107,109,113,120,126,137,138],[152,159,164,165,166,167,170,171,178,180,181,183,184,43,186,196],[199,224,230,231,232,243,244,251,253,399,400,20,21,102,104,105],[34,157,160,185,49,200,204,205,210,211,212,213,215,225,226,227],[228,229,233,234,236,242,248,249,250,258,262,402,6,32,156,158],[45,202,203,206,207,209,214,218,219,220,221,237,238,239,240,241],[245,252,254,255,256,257,259,260,261,263,264,265,266,269,280,281],[295,296,298,299,308,309,310,311,317,324,333]]
def s16_d_2 : List (List Nat) := [[w22,w44,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w46,w47,w48,w17],[w0,w47,w49,w48],[w50,w4,w49,w23],[w51,w3,w4,w52],[w53,w3,w4,w52],[w53,w3,w4,w54],[w3,w55,w44,w56],[w22,w35,w44,w56],[w22,w4,w45,w17],[w22,w44,w57,w58],[w22,w35,w59,w2],[w60,w35,w44,w23],[w35,w44,w61,w23],[w22,w44,w62,w23],[w3,w63,w61,w17],[w64,w4,w62,w17],[w35,w4,w65,w48],[w66,w44,w4,w62],[w66,w35,w4,w67],[w3,w44,w47,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 10 [2237197268710504112,3254525708]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w68,w3,w4,w62],[w69,w35,w4,w62],[w35,w3,w70,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 0 []) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := (s16_d_3_0 ++ s16_d_3_1)
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append s16_l_3_0 s16_l_3_1)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 23 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w22,w35,w44,w2,w23],[w3,w4,w71,w17,w23],[w72,w73,w3,w4,w2],[w51,w73,w3,w4,w48],[w46,w47,w2,w17,w23],[w46,w4,w48,w17,w23],[w74,w0,w49,w2,w23],[w0,w47,w49,w2,w23],[w0,w47,w1,w48,w17],[w75,w0,w4,w49,w23],[w0,w4,w49,w2,w76],[w53,w0,w4,w49,w2],[w0,w4,w49,w48,w23],[w0,w77,w48,w17,w23],[w0,w4,w62,w17,w23],[w0,w3,w4,w48,w78],[w0,w4,w79,w48,w17],[w80,w3,w4,w48,w17],[w0,w81,w4,w48,w17],[w22,w44,w49,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 9 [2215152845207287472]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w75,w22,w4,w49,w23],[w53,w22,w4,w49,w2],[w82,w3,w44,w2,w23],[w83,w3,w4,w49,w2],[w3,w84,w49,w2,w23],[w3,w44,w85,w2,w23],[w72,w3,w4,w49,w2],[w86,w3,w49,w2,w23],[w87,w1,w48,w17,w23],[w3,w47,w4,w49,w48],[w53,w3,w4,w49,w2],[w88,w53,w3,w4,w2],[w3,w4,w89,w17,w76],[w3,w4,w52,w17,w23],[w51,w3,w4,w49,w48],[w3,w4,w49,w89,w76],[w53,w3,w4,w49,w89],[w3,w4,w49,w90,w23],[w3,w4,w49,w91,w23],[w75,w3,w4,w49,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 4 [3974945868]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w75,w53,w3,w4,w49],[w53,w3,w4,w49,w48],[w92,w53,w3,w4,w49],[w93,w53,w3,w4,w49],[w94,w53,w3,w4,w49],[w3,w4,w49,w52,w23],[w3,w4,w49,w54,w23],[w3,w63,w1,w48,w17],[w3,w4,w95,w48,w17],[w3,w4,w96,w17,w23],[w46,w6,w4,w17,w23],[w13,w72,w22,w2,w17],[w13,w22,w47,w48,w17],[w13,w3,w4,w48,w78],[w97,w3,w4,w48,w17],[w3,w55,w44,w98,w23],[w3,w55,w4,w56,w17],[w22,w35,w44,w98,w23],[w22,w35,w4,w56,w17],[w22,w3,w44,w56,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 22 [482091167083445084,3654848704680044,3180]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w99,w22,w3,w56,w17],[w3,w4,w56,w61,w17],[w100,w22,w4,w56,w17],[w22,w35,w6,w44,w23],[w22,w44,w85,w2,w23],[w35,w44,w85,w2,w23],[w22,w4,w57,w17,w58],[w22,w35,w44,w57,w23],[w22,w101,w35,w44,w23],[w22,w35,w44,w2,w58],[w22,w83,w35,w44,w2],[w22,w35,w44,w102,w23],[w103,w22,w35,w44,w23],[w22,w35,w44,w2,w104],[w72,w22,w35,w44,w2],[w22,w35,w44,w48,w23],[w92,w22,w35,w44,w23],[w35,w4,w61,w17,w23],[w22,w4,w62,w17,w23],[w105,w103,w22,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 24 [17997792443797380096,13330900209489681690,562581684411482623]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w105,w72,w22,w2,w17],[w60,w3,w44,w17,w23],[w3,w44,w61,w17,w23],[w99,w3,w61,w17,w23],[w3,w47,w4,w61,w17],[w51,w3,w4,w61,w17],[w22,w3,w63,w48,w17],[w3,w44,w4,w57,w58],[w35,w3,w4,w57,w104],[w101,w3,w106,w4,w23],[w83,w3,w4,w62,w17],[w83,w3,w107,w4,w17],[w35,w3,w4,w59,w2],[w83,w3,w106,w4,w2],[w3,w4,w59,w2,w17],[w108,w35,w44,w2,w23],[w66,w3,w4,w62,w17],[w64,w35,w4,w48,w17],[w35,w4,w65,w2,w23],[w66,w35,w44,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 21 [13911356401260375468,5570112509421149881,98294815]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w66,w35,w4,w62,w17],[w66,w4,w62,w17],[w105,w35,w4,w2,w104],[w35,w3,w4,w102,w104],[w35,w3,w44,w47,w48],[w35,w109,w44,w2,w23],[w3,w44,w4,w62,w23],[w35,w3,w4,w67,w23],[w3,w4,w110,w48,w17],[w3,w47,w4,w62,w17],[w35,w3,w4,w62,w111],[w103,w3,w44,w112,w23],[w72,w3,w44,w112,w2],[w103,w3,w113,w4,w23],[w72,w3,w113,w4,w2],[w38,w64,w4,w48,w17],[w3,w4,w114,w48,w17],[w3,w4,w65,w48,w17],[w66,w3,w4,w67,w17],[w115,w3,w4,w48,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 29 [14180636672667806667,16959866517204287992,15047644624958459788,97632260]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w116,w4,w2,w17,w23],[w117,w3,w4,w17,w23],[w118,w3,w4,w2,w17],[w103,w119,w44,w4,w23],[w103,w120,w3,w4,w23],[w99,w3,w44,w47,w48],[w72,w3,w4,w67,w17],[w72,w3,w4,w121,w17],[w72,w119,w44,w4,w2],[w120,w72,w3,w4,w2],[w3,w47,w4,w67,w17],[w3,w44,w79,w48,w17],[w3,w44,w47,w67,w17],[w99,w3,w79,w48,w17],[w122,w3,w4,w48,w17],[w3,w63,w4,w123,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 23) (nx := s16_x_3) (decHints s16_P 3 [1838399]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ ((s16_d_4_3 ++ s16_d_4_4) ++ (s16_d_4_5 ++ s16_d_4_6)))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append (LevelN_append s16_l_4_3 s16_l_4_4) (LevelN_append s16_l_4_5 s16_l_4_6)))
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 136 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w0,w4,w124,w2,w17,w23],[w13,w0,w4,w48,w17,w23],[w3,w4,w124,w2,w17,w23],[w22,w73,w3,w2,w17,w23],[w3,w55,w4,w2,w17,w23],[w22,w35,w4,w2,w17,w23],[w22,w3,w44,w2,w17,w23],[w99,w22,w3,w2,w17,w23],[w125,w3,w4,w2,w17,w23],[w73,w3,w4,w2,w17,w23],[w126,w3,w4,w48,w17,w23],[w92,w126,w3,w4,w17,w23],[w38,w0,w4,w2,w17,w23],[w127,w3,w4,w2,w17,w23],[w73,w3,w1,w2,w17,w23],[w73,w3,w44,w4,w2,w23],[w74,w73,w3,w4,w2,w23],[w73,w3,w4,w48,w17,w23],[w92,w73,w3,w4,w17,w23],[w73,w3,w4,w2,w128,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 24 [12193456437410050151,282762831394711864]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w51,w73,w3,w4,w2,w23],[w129,w0,w3,w4,w48,w17],[w46,w3,w4,w2,w17,w23],[w0,w3,w4,w49,w2,w23],[w88,w0,w3,w4,w2,w23],[w46,w3,w2,w17,w23],[w46,w0,w4,w2,w17,w23],[w46,w4,w2,w17,w23],[w74,w0,w1,w2,w17,w23],[w0,w47,w1,w2,w17,w23],[w0,w4,w49,w2,w17,w23],[w0,w4,w49,w2,w23],[w0,w4,w1,w48,w17,w23],[w0,w77,w2,w17,w23],[w0,w35,w44,w4,w2,w23],[w74,w0,w35,w4,w2,w23],[w0,w35,w4,w48,w17,w23],[w92,w0,w35,w4,w17,w23],[w130,w3,w4,w2,w17,w23],[w3,w4,w131,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 50 [6659745994024817644,874380171329862668,13820336673379949602,112351053730685551,9034622880770818]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w38,w4,w131,w2,w17,w23],[w0,w4,w131,w2,w17,w23],[w38,w0,w4,w48,w17,w23],[w92,w38,w0,w4,w17,w23],[w0,w3,w4,w2,w78,w23],[w0,w132,w3,w4,w2,w23],[w66,w0,w3,w4,w48,w17],[w0,w4,w133,w2,w17,w23],[w72,w0,w3,w4,w2,w17],[w134,w3,w4,w2,w17,w23],[w135,w0,w4,w2,w17,w23],[w0,w136,w4,w2,w17,w23],[w3,w137,w4,w2,w17,w23],[w0,w4,w79,w2,w17,w23],[w0,w3,w47,w4,w48,w17],[w51,w0,w3,w4,w48,w17],[w80,w3,w4,w2,w17,w23],[w0,w81,w4,w2,w17,w23],[w3,w124,w1,w2,w17,w23],[w22,w44,w1,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 25 [14132644705180455135,15041455738453819908,602868149253]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w22,w4,w49,w2,w17,w23],[w22,w4,w49,w2,w23],[w82,w3,w4,w2,w17,w23],[w83,w3,w4,w1,w2,w17],[w35,w3,w44,w1,w2,w23],[w35,w3,w4,w49,w2,w23],[w3,w84,w1,w2,w17,w23],[w3,w4,w85,w2,w17,w23],[w37,w3,w44,w1,w2,w23],[w37,w3,w4,w49,w2,w23],[w86,w3,w4,w2,w17,w23],[w72,w3,w4,w1,w2,w17],[w3,w44,w4,w49,w2,w23],[w86,w3,w44,w2,w17,w23],[w86,w3,w1,w2,w17,w23],[w3,w44,w1,w102,w17,w23],[w103,w3,w44,w1,w17,w23],[w3,w44,w1,w2,w17,w104],[w72,w3,w44,w1,w2,w17],[w3,w44,w49,w1,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 55 [17397671617385075340,10445150427337990528,436355595056624235,17302336281432788255,17577797773701989601,65490666496]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w88,w3,w44,w1,w2,w23],[w3,w44,w1,w48,w17,w23],[w92,w3,w44,w1,w17,w23],[w3,w44,w1,w2,w17,w23],[w3,w4,w138,w2,w17,w23],[w74,w3,w4,w49,w2,w23],[w87,w1,w2,w17,w23],[w99,w3,w1,w48,w17,w23],[w3,w47,w4,w49,w2,w23],[w3,w47,w4,w1,w48,w17],[w53,w3,w4,w1,w2,w17],[w88,w3,w4,w49,w2,w23],[w75,w3,w4,w49,w1,w23],[w53,w3,w4,w49,w1,w2],[w3,w4,w49,w89,w17,w23],[w75,w3,w4,w49,w17,w23],[w3,w4,w49,w2,w17,w76],[w53,w3,w4,w49,w2,w17],[w3,w4,w49,w48,w17,w23],[w92,w3,w4,w49,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 55 [15189834666608691904,5609162751604707084,17411212958883773199,17435703141763321841,12923645334807839479,10631522014155464533]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w3,w4,w49,w2,w128,w23],[w51,w3,w4,w49,w2,w23],[w3,w4,w49,w89,w23],[w75,w3,w4,w49,w23],[w3,w4,w139,w49,w2,w23],[w3,w4,w49,w2,w76],[w53,w3,w4,w49,w2,w23],[w53,w3,w4,w49,w2],[w3,w4,w49,w48,w23],[w92,w3,w4,w49,w23],[w3,w4,w49,w2,w17,w23],[w3,w4,w49,w2,w23],[w51,w3,w4,w1,w48,w17],[w3,w63,w1,w2,w17,w23],[w3,w4,w95,w2,w17,w23],[w140,w3,w4,w48,w17,w23],[w22,w3,w124,w2,w17,w23],[w22,w4,w124,w2,w17,w23],[w3,w4,w124,w48,w17,w23],[w92,w3,w4,w124,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 98 [2517845527101181747,14019612328059415647,12752701252691783929,1274797279327609117,16569043536296618673,18102484988056490575,2634353716271894801,3999564883365606642,229439149871669797,17665232301283406927,161793891659588]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w13,w3,w4,w141,w48,w17],[w22,w46,w4,w2,w17,w23],[w13,w22,w6,w4,w17,w23],[w13,w22,w44,w2,w17,w23],[w13,w22,w47,w2,w17,w23],[w13,w22,w4,w48,w17,w23],[w13,w3,w4,w2,w78,w23],[w13,w132,w3,w4,w2,w23],[w13,w66,w3,w4,w48,w17],[w13,w72,w3,w4,w2,w17],[w13,w3,w47,w4,w48,w17],[w51,w13,w3,w4,w48,w17],[w97,w3,w4,w2,w17,w23],[w3,w55,w4,w98,w17,w23],[w22,w35,w4,w98,w17,w23],[w22,w3,w44,w98,w17,w23],[w99,w22,w3,w98,w17,w23],[w22,w3,w4,w56,w17],[w3,w6,w4,w17,w142,w23],[w3,w6,w55,w4,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 60 [1139707514857991971,12778107628111984077,454673285933782258,8282426436317414991,3395985901932775471,17294264173097325097,1087671154310717718,720474866]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w22,w35,w6,w4,w17,w23],[w22,w3,w6,w44,w17,w23],[w99,w22,w3,w6,w17,w23],[w22,w3,w44,w2,w142,w23],[w22,w3,w84,w2,w17,w23],[w22,w3,w55,w44,w2,w23],[w3,w55,w44,w4,w2,w23],[w74,w3,w55,w4,w2,w23],[w3,w55,w4,w48,w17,w23],[w92,w3,w55,w4,w17,w23],[w22,w83,w3,w4,w2,w17],[w22,w35,w3,w44,w2,w23],[w22,w4,w85,w2,w17,w23],[w35,w4,w85,w2,w17,w23],[w22,w35,w4,w57,w17,w23],[w22,w101,w35,w4,w17,w23],[w22,w35,w4,w2,w17,w58],[w22,w83,w35,w4,w2,w17],[w22,w35,w44,w4,w2,w23],[w22,w35,w44,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 48 [481897457340429040,6174878292896838319,220401693607645686,17820727190102204656,1306190084487131104,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w22,w35,w44,w2,w23],[w74,w22,w35,w4,w2,w23],[w99,w22,w35,w2,w17,w23],[w22,w35,w4,w48,w17,w23],[w92,w22,w35,w4,w17,w23],[w22,w3,w112,w2,w17,w23],[w37,w22,w3,w44,w2,w23],[w22,w38,w44,w2,w17,w23],[w99,w22,w38,w2,w17,w23],[w105,w22,w4,w2,w17,w23],[w72,w22,w3,w4,w2,w17],[w99,w22,w3,w44,w2,w23],[w22,w44,w133,w2,w17,w23],[w105,w22,w44,w2,w17,w23],[w22,w3,w44,w102,w17,w23],[w103,w22,w3,w44,w17,w23],[w22,w3,w44,w2,w17,w104],[w72,w22,w3,w44,w2,w17],[w22,w3,w44,w48,w17,w23],[w92,w22,w3,w44,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 73 [3386714818230680623,17365087590370203899,17541310473696509487,5694432753034010438,17303375199670173369,30150836731458061,2247844372191180045,4680118571198705668,319546601174921668,597035115532079]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w22,w119,w4,w2,w17,w23],[w22,w143,w4,w2,w17,w23],[w99,w134,w3,w2,w17,w23],[w22,w134,w3,w2,w17,w23],[w99,w22,w3,w48,w17,w23],[w92,w99,w22,w3,w17,w23],[w144,w22,w4,w2,w17,w23],[w22,w3,w47,w4,w48,w17],[w3,w4,w61,w17,w23],[w51,w22,w3,w4,w48,w17],[w145,w3,w4,w2,w17,w23],[w22,w146,w4,w2,w17,w23],[w22,w3,w147,w2,w17,w23],[w22,w3,w63,w2,w17,w23],[w101,w3,w4,w77,w17,w23],[w3,w4,w77,w2,w17,w58],[w83,w3,w4,w77,w2,w17],[w35,w3,w44,w77,w2,w23],[w3,w44,w77,w2,w17,w23],[w3,w4,w77,w48,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 56 [22443369327365616,1823695422047932209,9845697563725868817,11546969895677981057,17609433718350672352,245089725344]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w125,w3,w4,w57,w17,w23],[w125,w101,w3,w4,w17,w23],[w125,w3,w4,w2,w17,w58],[w125,w83,w3,w4,w2,w17],[w125,w35,w3,w44,w2,w23],[w125,w3,w44,w2,w17,w23],[w99,w125,w3,w2,w17,w23],[w125,w3,w4,w48,w17,w23],[w92,w125,w3,w4,w17,w23],[w3,w4,w57,w17,w58],[w35,w3,w44,w4,w57,w23],[w35,w3,w4,w148,w17,w23],[w149,w35,w3,w4,w57,w23],[w35,w3,w150,w4,w17,w23],[w101,w35,w3,w44,w4,w23],[w74,w101,w35,w3,w4,w23],[w38,w83,w3,w4,w2,w17],[w127,w35,w3,w4,w2,w23],[w35,w3,w44,w4,w2,w58],[w83,w35,w3,w4,w48,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 40 [5907804335691241323,14652176817376595659,18066656122569989303,2175047240878341360,2639200435]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w92,w83,w35,w3,w4,w17],[w151,w83,w35,w3,w4,w17],[w152,w83,w35,w3,w4,w17],[w83,w35,w132,w3,w4,w2],[w83,w35,w3,w44,w4,w2],[w74,w83,w35,w3,w4,w2],[w83,w3,w44,w4,w2,w17],[w99,w83,w3,w4,w2,w17],[w153,w3,w4,w2,w23],[w35,w3,w154,w4,w2,w23],[w108,w35,w4,w2,w17,w23],[w35,w155,w44,w4,w2,w23],[w66,w35,w3,w4,w48,w17],[w64,w35,w4,w2,w17,w23],[w66,w35,w44,w4,w2,w23],[w66,w35,w4,w48,w17],[w35,w4,w133,w2,w17,w23],[w72,w35,w3,w4,w2,w17],[w35,w44,w4,w133,w2,w23],[w105,w35,w44,w4,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 66 [7058212342851671583,17892696813045395915,7417446270191841128,17806953270816806511,513387562282618753,13290099921470357568,959806875345428158,9891845]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w35,w3,w44,w4,w102,w23],[w103,w35,w3,w44,w4,w23],[w35,w3,w44,w4,w2,w104],[w72,w35,w3,w44,w4,w2],[w35,w3,w44,w47,w2,w23],[w156,w35,w3,w44,w2,w23],[w35,w3,w44,w4,w48,w23],[w92,w35,w3,w44,w4,w23],[w35,w3,w106,w4,w2,w23],[w35,w3,w44,w4,w2,w23],[w35,w157,w4,w2,w17,w23],[w3,w4,w110,w2,w17,w23],[w158,w35,w3,w4,w2,w23],[w35,w3,w47,w4,w48,w17],[w3,w159,w4,w2,w17,w23],[w35,w109,w4,w2,w17,w23],[w35,w3,w160,w4,w2,w23],[w35,w3,w4,w62,w17,w23],[w3,w4,w62,w17,w23],[w35,w3,w107,w4,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 81 [17382840107357110770,8061990050771201942,13182350909812791540,2576972803149525279,3465153127118737951,16978675733022187343,13196143182886417392,11885297732030551292,13506162236066876395,13598747703626106364,6421132]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w3,w44,w112,w2,w23],[w161,w3,w84,w4,w17,w23],[w161,w3,w84,w17,w23],[w37,w127,w3,w4,w2,w23],[w3,w44,w113,w4,w2,w23],[w37,w103,w3,w44,w4,w23],[w37,w72,w3,w44,w4,w2],[w3,w44,w162,w2,w17,w23],[w3,w4,w162,w48,w17,w23],[w127,w3,w44,w2,w17,w23],[w99,w127,w3,w2,w17,w23],[w127,w3,w4,w48,w17,w23],[w92,w127,w3,w4,w17,w23],[w38,w64,w4,w2,w17,w23],[w38,w66,w4,w48,w17],[w105,w38,w4,w2,w17,w23],[w72,w38,w3,w4,w2,w17],[w38,w87,w4,w2,w17,w23],[w3,w4,w114,w2,w17,w23],[w38,w3,w47,w4,w48,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 56 [4539769454997721088,1580999801376396285,4107305124584308717,2368615446700046615,72075212246528280,6953101040]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w163,w3,w4,w2,w17,w23],[w38,w164,w4,w2,w17,w23],[w3,w44,w165,w2,w17,w23],[w3,w4,w166,w2,w17,w23],[w3,w167,w4,w2,w17,w23],[w108,w3,w44,w2,w17,w23],[w99,w108,w3,w2,w17,w23],[w168,w3,w4,w2,w17,w23],[w3,w4,w169,w2,w17,w23],[w170,w3,w4,w2,w17,w23],[w171,w3,w4,w2,w17,w23],[w64,w3,w4,w48,w17],[w3,w4,w48,w78],[w172,w3,w4,w2,w17,w23],[w132,w3,w44,w4,w2,w23],[w99,w132,w3,w4,w2,w23],[w170,w132,w3,w4,w2,w23],[w132,w3,w4,w173,w2,w23],[w174,w132,w3,w4,w2,w23],[w172,w132,w3,w4,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 61 [6014610521024968581,17807119749949296947,113031259671599456,1241967796653517118,365853359905949105]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w3,w4,w65,w2,w17,w23],[w66,w3,w44,w4,w48,w17],[w115,w3,w4,w2,w17,w23],[w99,w66,w3,w4,w48,w17],[w175,w3,w44,w4,w2,w17],[w126,w4,w133,w2,w17,w23],[w126,w3,w4,w102,w17,w23],[w103,w126,w3,w4,w17,w23],[w126,w3,w4,w2,w17,w104],[w72,w126,w3,w4,w2,w17],[w103,w3,w4,w133,w17,w23],[w72,w3,w4,w133,w2,w17],[w105,w176,w4,w2,w17,w23],[w105,w3,w4,w102,w17,w23],[w105,w103,w3,w4,w17,w23],[w105,w3,w4,w2,w17,w104],[w105,w72,w3,w4,w2,w17],[w105,w3,w4,w48,w17,w23],[w92,w105,w3,w4,w17,w23],[w3,w177,w44,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 57 [775172187826948127,1188677554192906527,9867808264575713359,18022378803304553325,1728854127537082679,3477329316436713216,1437709065]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w103,w176,w3,w4,w17,w23],[w72,w176,w3,w4,w2,w17],[w3,w44,w4,w102,w17,w104],[w3,w4,w102,w17,w104],[w72,w3,w44,w4,w102,w17],[w3,w44,w4,w178,w17,w23],[w3,w44,w4,w179,w17,w23],[w103,w99,w3,w44,w4,w23],[w103,w3,w44,w4,w17,w104],[w103,w72,w3,w44,w4,w17],[w103,w3,w44,w4,w180,w23],[w99,w72,w3,w4,w2,w17],[w87,w3,w44,w4,w2,w23],[w99,w3,w44,w4,w2,w104],[w99,w72,w3,w44,w4,w2],[w99,w3,w44,w47,w2,w23],[w99,w3,w44,w4,w48,w23],[w158,w3,w44,w4,w2,w23],[w72,w3,w44,w4,w2,w17],[w72,w3,w44,w4,w48,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 51 [8002233589099243663,10039018104137302474,2043217623921759959,15273464816183629231,15228919390397640496,2472477520]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w92,w72,w3,w44,w4,w17],[w181,w72,w3,w44,w4,w17],[w182,w72,w3,w44,w4,w17],[w72,w3,w44,w4,w2,w180],[w119,w3,w44,w4,w2,w23],[w119,w44,w4,w2,w23],[w120,w3,w44,w4,w2,w23],[w120,w3,w4,w2,w23],[w3,w44,w47,w4,w48,w17],[w3,w44,w79,w2,w17,w23],[w3,w44,w47,w48,w17],[w3,w109,w44,w2,w17,w23],[w3,w44,w4,w67,w17,w23],[w3,w4,w67,w17,w23],[w3,w44,w4,w121,w17,w23],[w74,w87,w3,w4,w2,w23],[w87,w3,w4,w48,w17,w23],[w92,w87,w3,w4,w17,w23],[w99,w3,w4,w183,w48,w17],[w99,w3,w47,w4,w48,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 88 [2037310152850510943,6193667677805213023,4540477685257990148,4588220216018718887,18234701366242259011,1031232276740177995,7885177276004169431,14328391801523925599,15650085645829545089,67986207244]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_18 : List (List Nat) := [[w99,w3,w79,w2,w17,w23],[w99,w3,w47,w48,w17],[w99,w3,w109,w2,w17,w23],[w3,w4,w184,w2,w17,w23],[w3,w4,w79,w48,w17],[w3,w4,w185,w2,w17,w23],[w3,w186,w4,w2,w17,w23],[w187,w3,w4,w2,w17,w23],[w3,w81,w4,w48,w17],[w3,w63,w4,w48,w17],[w122,w3,w4,w2,w17,w23],[w188,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_18 : LevelN true s16_T 5 s16_d_5_18 := levelStep_fast (nl := 136) (nx := s16_x_4) (decHints s16_P 61 [17419870921496479807,1246744447484448643,13520798633554737,1385157558629110109,4148474895086334705,506688702867]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := ((((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)))) ++ (((s16_d_5_9 ++ s16_d_5_10) ++ (s16_d_5_11 ++ (s16_d_5_12 ++ s16_d_5_13))) ++ ((s16_d_5_14 ++ s16_d_5_15) ++ (s16_d_5_16 ++ (s16_d_5_17 ++ s16_d_5_18)))))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_9 s16_l_5_10) (LevelN_append s16_l_5_11 (LevelN_append s16_l_5_12 s16_l_5_13))) (LevelN_append (LevelN_append s16_l_5_14 s16_l_5_15) (LevelN_append s16_l_5_16 (LevelN_append s16_l_5_17 s16_l_5_18)))))
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 372 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w13,w0,w4,w2,w17,w23],[w13,w3,w4,w2,w17,w23],[w22,w0,w3,w4,w2,w17,w23],[w22,w0,w3,w2,w17,w23],[w22,w3,w4,w2,w17,w23],[w126,w3,w4,w2,w17,w23],[w0,w3,w4,w2,w17,w43,w23],[w73,w0,w3,w4,w2,w17,w23],[w73,w3,w4,w2,w17,w23],[w129,w0,w3,w4,w2,w17,w23],[w0,w3,w4,w1,w2,w17,w23],[w0,w3,w1,w2,w17,w23],[w0,w4,w1,w2,w17,w23],[w0,w35,w4,w2,w17,w23],[w0,w3,w4,w2,w17,w36,w23],[w38,w0,w3,w4,w2,w17,w23],[w38,w0,w4,w2,w17,w23],[w66,w0,w3,w4,w2,w17,w23],[w0,w3,w44,w4,w2,w17,w23],[w0,w3,w4,w2,w17,w180,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 265 [12839131859034207154,12912466645171597859,6999371940824748583,1231431451130557361,6598755565678882,14321934040978108764,8604277068288909584,15120384219843811782,7984796444905816162,7460344449279722086,5565717878582621014,3967544130968023183,4584929579319227061,2454761924163887662,3327948116973642081,3396543129583803853,6919218682304398880,7420558220331214806,17406348728772787215,10331774314412674840,11020836128484903155,6855876929775794575,3403884319366926111,8017800086228307811,4388384]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w74,w0,w3,w4,w2,w17,w23],[w99,w0,w3,w4,w2,w17,w23],[w0,w3,w47,w4,w2,w17,w23],[w156,w0,w3,w4,w2,w17,w23],[w0,w3,w4,w48,w17,w23],[w92,w0,w3,w4,w17,w23],[w0,w3,w4,w2,w128,w17,w23],[w51,w0,w3,w4,w2,w17,w23],[w13,w3,w1,w2,w17,w23],[w22,w4,w1,w2,w17,w23],[w35,w3,w4,w1,w2,w17,w23],[w37,w3,w4,w1,w2,w17,w23],[w3,w44,w4,w1,w2,w17,w23],[w3,w44,w1,w2,w17,w23],[w74,w3,w4,w1,w2,w17,w23],[w99,w3,w1,w2,w17,w23],[w3,w47,w4,w1,w2,w17,w23],[w3,w4,w49,w1,w2,w17,w23],[w3,w4,w49,w1,w2,w23],[w3,w4,w49,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 307 [3444493981679224768,17667959073131352817,1259842556766574164,3110787775821169351,2143765207778915123,14073514729518607404,3398875469098316482,15065141858717416326,17375470873208016898,1652975017494732741,2751509641881399136,2387226804809265697,17955607764246013729,1954318624078504610,16209021375090506543,5701821985983524143,7351017122410733352,8013873030112612204,742976231214879220,5736348975795024368,2306965457304613627,917643745922643490,15155160878151639042,3155104845419444157,2246538767032656671,2464025551474663718,16314554885620261362,74643305850343953,4679805169917047025,8534189922350924786,13066947148674716199,1258467059616099114,2159]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w3,w4,w49,w2,w23],[w88,w3,w4,w1,w2,w17,w23],[w88,w3,w4,w1,w2,w23],[w88,w3,w4,w2,w23],[w189,w3,w4,w2,w17,w23],[w3,w4,w1,w48,w17,w23],[w92,w3,w4,w1,w17,w23],[w3,w4,w1,w2,w128,w17,w23],[w51,w3,w4,w1,w2,w17,w23],[w0,w3,w4,w2,w17,w23],[w3,w4,w1,w2,w17,w23],[w140,w3,w4,w2,w17,w23],[w13,w3,w4,w2,w17,w190,w23],[w13,w3,w4,w124,w2,w17,w23],[w3,w4,w124,w2,w17,w23],[w13,w3,w4,w141,w2,w17,w23],[w13,w22,w3,w4,w2,w17,w23],[w13,w22,w3,w2,w17,w23],[w13,w22,w4,w2,w17,w23],[w13,w3,w4,w2,w17,w36,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 352 [1373495567928392207,17456219204451245615,8010410679069762051,17430321663377910569,428425757941591990,2451681287154498498,16290120317926503455,17298291126647726081,2602519701049385699,2848652250939670561,3391793403165332751,2591012022627548688,1221874211349459313,4544731477225574720,17447527843912385156,1297071902709195506,98833412068102707,2469086609501155074,12912587316018054929,2459311931608080914,15352533121723277857,2477579180038947342,3689051462411257895,13844734797565535570,8035255930092451508,2459001019104163582,572624913607850119,1596118325435822627,7016909685066394911,17794323508936778465,2755962450061292070,14021373]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w13,w38,w3,w4,w2,w17,w23],[w13,w66,w3,w4,w2,w17,w23],[w13,w3,w44,w4,w2,w17,w23],[w74,w13,w3,w4,w2,w17,w23],[w13,w3,w47,w4,w2,w17,w23],[w13,w3,w4,w48,w17,w23],[w92,w13,w3,w4,w17,w23],[w13,w3,w4,w2,w128,w17,w23],[w51,w13,w3,w4,w2,w17,w23],[w22,w3,w4,w98,w17,w23],[w22,w3,w6,w4,w17,w23],[w176,w3,w4,w2,w17,w23],[w22,w3,w4,w2,w17,w142,w23],[w22,w3,w55,w4,w2,w17,w23],[w3,w55,w4,w2,w17,w23],[w22,w35,w3,w4,w2,w17,w23],[w22,w35,w4,w2,w17,w23],[w37,w22,w3,w4,w2,w17,w23],[w22,w38,w4,w2,w17,w23],[w22,w3,w44,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 307 [17385569526604608143,13317799339080044373,8355935497260852727,436700561594723292,14524530131201500656,4579471796473942301,12837555413930092471,10606548799820282663,5989866601900548386,17294241213440993823,17689883558679863683,10142917371156876456,9173295531767567041,1231927775658621171,3536945799626233724,6629697705995473203,9507112651657780145,769847672788031407,1258905612257923585,720452696251781941,11370575317359734545,10164045599539116785,13326151804034601183,18207813765238161665,11815545444630467034,1558045306789688959,1004467603377956593,2283641670819840403,13479592672209473536,626105905910904959,10661497103695420815,12367525158348]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w22,w3,w44,w2,w17,w23],[w22,w3,w4,w2,w17,w180,w23],[w74,w22,w3,w4,w2,w17,w23],[w99,w22,w3,w4,w2,w17,w23],[w99,w22,w3,w2,w17,w23],[w22,w3,w47,w4,w2,w17,w23],[w156,w22,w3,w4,w2,w17,w23],[w22,w3,w4,w48,w17,w23],[w92,w22,w3,w4,w17,w23],[w22,w3,w4,w2,w128,w17,w23],[w51,w22,w3,w4,w2,w17,w23],[w35,w3,w4,w77,w2,w17,w23],[w3,w4,w77,w2,w17,w23],[w125,w35,w3,w4,w2,w17,w23],[w125,w3,w4,w2,w17,w23],[w35,w3,w4,w57,w17,w23],[w101,w35,w3,w4,w17,w23],[w38,w35,w3,w4,w2,w17,w23],[w38,w35,w3,w4,w2,w23],[w38,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 394 [396140847864463887,13383201659819953920,18032159954808971113,4551997653310209895,756510131067023563,13838465988669616351,806389553479749903,2498655706587725455,2749430939964537663,12610090566511539190,17978151976403595272,1529635264544939961,1236839240653077919,105572271716922033,18239036643028891888,18131397477659179473,1774885373577314759,716073693970811928,18050169604724036401,17370520034853626057,7890117021721542539,12712746662311702466,156323228939181051,9831973296954999298,17452383149783060263,14986843077647278827,865218254117739760,3844948282941267986,135072933076756051,15851529558483344895,7832060879861843568,16097604550100008795,13825191043792432,2161091961967350239,69257098897522769,6919458629031209573,14107264008866101206,512851595429347331,100792643253227280,1695736935366008336,1224980198688109328,1]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w35,w3,w4,w2,w17,w58],[w83,w35,w3,w4,w2,w17,w23],[w83,w35,w3,w4,w2,w17],[w83,w3,w4,w2,w17],[w35,w3,w4,w2,w36,w23],[w35,w155,w4,w2,w17,w23],[w66,w35,w3,w4,w2,w17,w23],[w66,w35,w4,w2,w17,w23],[w35,w3,w44,w4,w2,w17,w23],[w35,w3,w44,w4,w2,w23],[w74,w35,w3,w4,w2,w23],[w99,w35,w3,w4,w2,w17,w23],[w35,w3,w47,w4,w2,w17,w23],[w156,w35,w3,w4,w2,w17,w23],[w35,w3,w4,w48,w17,w23],[w92,w35,w3,w4,w17,w23],[w3,w154,w4,w2,w17,w23],[w191,w3,w4,w2,w17,w23],[w35,w3,w4,w2,w17,w23],[w3,w4,w112,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 549 [17820578923159483972,5815855392370921757,798335004572642038,220969999833095947,795823608676014859,16193838012564371414,13695974031054328881,2159137329949777392,14944445961418270128,2158988276701048675,6166805626277191426,17776541525202744665,16077379869429851578,23719979596923425,17298719880360429152,7350775096187834909,1154647597843155729,1228087717842870528,4714413480983857924,792637934915155924,3678052753056067766,832304703491340243,14986274376526336270,13987602244973595394,15140522219781792758,15848500052016295936,1287784431117000482,2440687260729941494,1872424050818686462,35173166525970751,1311074239741178335,12464221043489108235,4647764244626383,8150934929430128112,4899962510432673268,11958925209607979524,3611311559426448882,6027423148308124575,3301029658868254678,16070799630328017375,2089683064576417857,4746652178291162815,1258716355123609009,2520215967551926457,17343556779060868255,854827121758899052,2157365030687870388,2508505765011032628,16083252265414106610,12754200328492653585,1230067299169136816,4746926529236509151,266295137500267571,16146041496607885424,9802080338564891201,13128890874141834680,11957251285696886352,1307849230539292848,8233215503090328544,72787949528968]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w3,w112,w2,w17,w23],[w3,w84,w4,w2,w17,w23],[w3,w84,w2,w17,w23],[w37,w38,w3,w4,w2,w23],[w37,w3,w44,w4,w2,w23],[w38,w3,w4,w162,w2,w17,w23],[w3,w4,w162,w2,w17,w23],[w38,w127,w3,w4,w2,w17,w23],[w127,w3,w4,w2,w17,w23],[w38,w155,w4,w2,w17,w23],[w38,w66,w4,w2,w17,w23],[w38,w3,w44,w4,w2,w17,w23],[w99,w38,w3,w4,w2,w17,w23],[w38,w3,w47,w4,w2,w17,w23],[w156,w38,w3,w4,w2,w17,w23],[w38,w3,w4,w48,w17,w23],[w92,w38,w3,w4,w17,w23],[w3,w4,w165,w2,w17,w23],[w108,w3,w4,w2,w17,w23],[w192,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 393 [17501021437428363814,6774590326708494572,8205723408637761062,3755447339471308928,6876450586808934467,450886826407001609,2157626660717978654,1231525449442529346,17073718216322866944,2157224736890753280,4917942071120368788,2572138270042866192,9832118977212456992,3189075353463162055,1297101636804342034,1248400465849714801,16437575481443611855,3508604298374103519,230530072308717811,1153292998091673777,2674559294609887488,14966620404674806033,1083255576494974463,2157526158320721680,5899462073957347925,2157915942931723542,17365972063058203269,8142780754132321309,1230882450447601841,17460982550503624719,80510674295420189,17380253049231974928,2392029400951427557,2159344569867902450,1374215890049040565,2157225832534775595,16075073161893458373,1369149133001981265,3533944207621349154,19987]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w155,w3,w44,w4,w2,w17,w23],[w99,w155,w3,w4,w2,w17,w23],[w3,w4,w193,w2,w17,w23],[w64,w3,w4,w2,w17,w23],[w3,w4,w2,w78,w23],[w132,w3,w4,w2,w17,w23],[w132,w3,w4,w2,w23],[w66,w3,w44,w4,w2,w17,w23],[w99,w66,w3,w4,w2,w17,w23],[w66,w3,w4,w48,w17],[w126,w3,w44,w4,w2,w17,w23],[w3,w44,w4,w133,w2,w17,w23],[w3,w4,w133,w2,w17,w23],[w105,w3,w44,w4,w2,w17,w23],[w105,w3,w4,w2,w17,w23],[w176,w3,w44,w4,w2,w17,w23],[w3,w44,w4,w102,w17,w23],[w103,w3,w44,w4,w17,w23],[w99,w3,w44,w4,w2,w17,w23],[w99,w3,w44,w4,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 457 [14975909096843056405,16509618243318818229,9832056305871960850,2964274217384025591,16102768975337993595,3112879210154164577,3122425135129288465,5704700864425538859,5179172659368517394,4026295161418810385,17822465501144669955,3678045690322782403,4928659764219170997,12734373507434504671,2158368860548434704,7052538189153689478,797336404894897099,5853576014455591089,12731975985848894177,16076832380631585168,9004492115542651233,16581676404487567963,16102090435016479506,3899546740578271073,1468700185690904721,11065803149917092240,11696374984666475761,12637627516121381529,16076510962085992873,16079853937336643697,2158756800178811761,17473806170985197847,4679447232627435293,2310841517685682928,2310607540745439008,8205382739803640625,16111379173563370488,462870067376159345,6106883811398672934,17533040460478965043,10020455769186490141,9736204013106478479,16075631790959489663,2245037206738039409,8109575554847415281,4043659424431037186,2513224052135550829,10018257394739403611,8205337647921618827,13772553576069406198,2157234400030563826,2160226472872488312,8655337986795197848,13267029160494144411,4548643323583001088,16129675014300442635,835572598836865]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w99,w3,w4,w2,w17,w23],[w3,w194,w44,w4,w2,w17,w23],[w3,w44,w4,w2,w17,w104],[w72,w3,w44,w4,w2,w17,w23],[w72,w3,w44,w4,w2,w17],[w72,w3,w4,w2,w17],[w3,w44,w4,w2,w180,w23],[w3,w44,w47,w4,w2,w17,w23],[w3,w44,w47,w2,w17,w23],[w156,w3,w44,w4,w2,w17,w23],[w156,w3,w44,w2,w17,w23],[w3,w44,w4,w48,w17,w23],[w92,w3,w44,w4,w17,w23],[w119,w3,w4,w2,w17,w23],[w119,w4,w2,w17,w23],[w135,w3,w4,w2,w17,w23],[w135,w4,w2,w17,w23],[w3,w136,w4,w2,w17,w23],[w143,w3,w4,w2,w17,w23],[w3,w44,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 502 [12912385798308913682,338415385411849252,6174627611536830531,17417423005996152091,16115080284255534996,9358229578045309569,5886397453256489640,2169565268672781340,12804214595229784835,12805020028443163065,17767227578801304625,16124889939427940125,16083231631294656897,14119018486069217857,16134178604660678413,16088116938375486337,10761726593981111937,17752910404932344661,5899509706114852233,5023798319226232404,3317342987642593108,13339082280484372959,12696521478522871284,17995960906872279973,332415065110071581,3581697058942944051,11176697990276450739,6026451483037392667,12817319976186542514,3580970514110017977,8205296648559762227,16076526650111250205,2159670230609038689,1987423889764616986,327508888119014195,16797847977365338096,11664050485000936219,2157555290978388130,2306068385474212327,43146064419822480,9831677098326694688,16192677231384075783,17448638241147133509,11033241706522075319,2413371045970067936,3392108949385278386,2378182207444357668,1317267835849818866,72089546413846018,16147525008451440896,18168189400150782739,414159862052714631,6876077534132585502,12693246808718508042,2513098411368198577,3611]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w74,w99,w3,w4,w2,w23],[w99,w3,w157,w4,w2,w17,w23],[w3,w157,w4,w2,w17,w23],[w99,w87,w3,w4,w2,w17,w23],[w87,w3,w4,w2,w17,w23],[w99,w3,w4,w183,w2,w17,w23],[w99,w3,w47,w4,w2,w17,w23],[w99,w3,w47,w2,w17,w23],[w99,w156,w3,w2,w17,w23],[w99,w3,w4,w48,w17,w23],[w92,w99,w3,w4,w17,w23],[w3,w4,w79,w2,w17,w23],[w144,w3,w4,w2,w17,w23],[w158,w3,w4,w2,w17,w23],[w3,w47,w4,w48,w17],[w3,w109,w4,w2,w17,w23],[w164,w3,w4,w2,w17,w23],[w3,w160,w4,w2,w17,w23],[w51,w3,w4,w48,w17],[w3,w81,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 469 [261735590680190752,2157754237694648384,26028219341975971,13891385976411992849,8684934595767640608,7067258756741578758,4187780863252307446,338371791962808799,8799456325003779570,6884347910738050884,11105301328872742408,2536119365274717003,13020504665646342623,333793113136188196,3799098512489950576,13519614738805415731,292592884727029236,5425599629548298719,16078172499673645536,3215333958524863905,2531918084569346048,16102769494941602271,11664064800804047777,466271210841002268,13663753813815336432,9832202643700291511,17636973502528625495,17984197921147722013,8354809961642576413,5899509752766508159,10416994887501755191,5661552261465775770,3002117139323297268,1239399267180863294,1225236513072617591,1232475431368519987,17295643940501041701,16096395218368854557,296658551032691025,2843328875695452932,11033296936394404274,16144030205897612059,17524359405483269621,763832375505600354,1670554634792049182,9831677030107779552,801061296195777287,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w146,w3,w4,w2,w17,w23],[w3,w4,w147,w2,w17,w23],[w3,w63,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 372) (nx := s16_x_5) (decHints s16_P 99 [6379356822657181184,5815610616341278839,651703290913917942,2644703774758400528,6958680771509909639,9835984777635033441,1968972101326145397,2159759373656333829,27]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ (s16_d_6_3 ++ s16_d_6_4))) ++ ((s16_d_6_5 ++ (s16_d_6_6 ++ s16_d_6_7)) ++ (s16_d_6_8 ++ (s16_d_6_9 ++ s16_d_6_10))))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 (LevelN_append s16_l_6_3 s16_l_6_4))) (LevelN_append (LevelN_append s16_l_6_5 (LevelN_append s16_l_6_6 s16_l_6_7)) (LevelN_append s16_l_6_8 (LevelN_append s16_l_6_9 s16_l_6_10))))
def s16_x_6 := toC16 s16_d_6
set_option maxHeartbeats 0 in
theorem s16_n_6 : 203 = s16_d_6.length := by decide +kernel
def s16_d_7 : List (List Nat) := [[w0,w3,w4,w2,w17,w23],[w3,w4,w1,w2,w17,w23],[w13,w3,w4,w2,w17,w23],[w22,w3,w4,w2,w17,w23],[w35,w3,w4,w2,w17,w23],[w3,w4,w2,w17,w36,w23],[w37,w3,w4,w2,w17,w23],[w38,w3,w4,w2,w17,w23],[w155,w3,w4,w2,w17,w23],[w66,w3,w4,w2,w17,w23],[w3,w44,w4,w2,w17,w23],[w3,w4,w2,w17,w180,w23],[w74,w3,w4,w2,w17,w23],[w99,w3,w4,w2,w17,w23],[w3,w47,w4,w2,w17,w23],[w156,w3,w4,w2,w17,w23],[w3,w4,w48,w17,w23],[w92,w3,w4,w17,w23],[w3,w4,w2,w128,w17,w23],[w51,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 203) (nx := s16_x_6) (decHints s16_P 1228 [4283703687438517942,13862199205192041400,2114936090328920000,12948639223186389805,13136223175190536899,14254670947147305650,1093015236204523768,4315559790282781386,4551780098002336555,6637692105012728287,2242540890997071837,13110030321923768878,8223891980131942642,18257356478781489794,17502659499638325816,2245923277047484708,3401609781821775659,18217631099356770579,3445520288568209986,2556727807028691461,3393177349945385715,17735446418615534327,2806273232397121170,15171826368409416434,3450023925248920872,5495233573478184893,9333959803024732140,1171199919444742045,14200715031287379696,15577796017387282116,1823696298762685465,2278202165700729423,18180957972502364659,15909489918020096259,1235100583343510009,7183067664397372751,7417566801269685519,2265864180430766216,3509209484722868728,12751879290310031471,17355498633174127094,13713293874631278643,18280125990476116144,12988360782239522804,12742651136101970096,1229202188325490432,10516996068562965007,17794532360283233808,4647838512431776020,16151581583817591264,4033130825347172337,4625253856362659952,4635319885926691318,16149417745802518558,18433267436465020994,9255273217279717685,1323919713854558080,1814692074899051285,9364988111773301327,4544438096545181696,9151492495232729335,17298077710761952244,5995136648486064215,1704242015241297685,4012443660432382040,4748190477647746613,5444752281887270385,5885700744226785524,9332990713149885173,12634006073151607162,1880867590936713466,6013415192283279125,4579955113482101475,6332916441693178398,1006784173349518255,213305392606523293,39197534218287967,11670584753710387083,8696451880939797391,17834166063102225136,11464848120999460755,7635107650454270771,4539636666577576075,11464787615924855801,121795070656547319,814908042296445343,197927493661933422,17573177631025546175,506662852266967143,13775951621670175752,9255081883658551300,17802518427791814784,16163686110595854272,16149416472662253121,17356692631348174914,3271592787463974,9197468914919964786,2886627724979647786,15767114236770918703,17939161937674235918,9151325710998183426,486147635057368843,323116003426807070,17679372200107659339,18038500078216425360,9621230655316640835,11768939320071968122,9212663109272468053,4512383856160357948,3732346451896128110,5773690756768737059,3032033236608171455,2171266591117893538,16380554957919221663,18401677246251311778,6337775715264831280,9170652592777851619,17501977605559983933,1095778920948164857,17429960731701237502,3674408835503554713,5972992052141751599,3334152465714200580,9257853245994565701,17001616694725980640,17293836794050899968,17510526898524942364,16383547131416563699,17510872783745572946,12398617593]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 20 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 20) (nx := s16_x_7) (decHints s16_P 42 [13500798308130282603,2123596329261993068,8679513114539785005,631407591107874168]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 8603828022931812352
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12249977906276641280,3,[1,4,2],false) := mkSlice (w := 9) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (11574427654092267680,3,[1,4,3],false) := mkSlice (w := 5) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,1,4,3],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (14699973487531969536,3,[0,4,2],false) := mkSlice (w := 10) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(12249977906276641280,3,[1,4,2],false),(11574427654092267680,3,[1,4,3],false),(1085086035472220160,4,[0,1,3],false),(17361641481138401520,6,[0,1,4,3],false),(4222189076152335,4,[0,1,4],false),(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14699973487531969536,3,[0,4,2],false),(17361376567555522560,4,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,1,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(3,[(0,0,1),(1,0,1)]),(7,[]),(2,[(1,0,2)]),(3,[(0,0,2)]),(3,[(3,1,2),(0,1,2)]),(4,[(0,0,2)]),(8,[(1,0,2)]),(4,[(0,1,2)]),(2,[(3,1,2)]),(4,[(3,1,2)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(2,0,3)]),(3,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[12,13,14,15,17,18,21,22,24,25,26,29,30],[1,2,4,5,6,7,8,9,10,11,16,19,20,23,27,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4096,8192,16384,32768,131072,262144,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def s17_QM : List Nat := [2,4,16,32,64,128,256,512,1024,2048,65536,524288,1048576,8388608,134217728,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 22 22 65535 13 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,5,0,9,4,6,10,7,23,22,25,11,13,15,24,1],[26,27,33,32,16,17,29,36,41,2,12,14,18,28,31,34],[37,39,40,68,42,21,8,51,54,57,19,62,65,20,59,70],[44,45,73,35,66,58,47,48,63,60,38,30]]
def s17_d_3 : List (List Nat) := [[w129,w195,w2,w17],[w196,w129,w1,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w129,w1,w2,w17,w23],[w196,w129,w3,w4,w17],[w0,w195,w2,w17,w23],[w196,w0,w1,w17,w23],[w155,w4,w2,w17,w197],[w144,w3,w2,w198,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 8 [1011543611529]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 6 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w129,w3,w4,w2,w17,w23],[w0,w1,w2,w17,w23],[w156,w0,w3,w2,w17,w23],[w0,w3,w4,w39,w17,w23],[w196,w0,w3,w4,w17,w23],[w155,w4,w1,w2,w17,w23],[w3,w4,w195,w2,w17,w23],[w196,w3,w4,w1,w17,w23],[w3,w199,w4,w2,w17,w23],[w13,w66,w4,w2,w17,w23],[w13,w3,w47,w2,w17,w23],[w196,w13,w3,w4,w17,w23],[w155,w4,w2,w17,w36,w23],[w155,w4,w2,w17,w180,w23],[w3,w4,w39,w36,w23],[w3,w4,w2,w17,w200,w23],[w3,w4,w2,w17,w201,w23],[w37,w3,w47,w2,w17,w23],[w3,w4,w2,w202,w23],[w156,w3,w47,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 6) (nx := s17_x_4) (decHints s17_P 109 [4261134393476191232,8827093894868746786,147012478863155259,6560353434231449364,7017192485896131120,18092208894727729666,3460561267794780720,812847024]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w155,w4,w165,w2,w17,w23],[w144,w3,w47,w2,w17,w23],[w155,w4,w2,w17,w202,w23],[w155,w4,w2,w202,w23],[w158,w3,w47,w2,w23],[w156,w3,w109,w2,w17,w23],[w156,w164,w3,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 6) (nx := s17_x_4) (decHints s17_P 35 [7312527137018328757,1021021943972897205,11217190661586596535,811]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ s17_d_5_1)
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 s17_l_5_1)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 27 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w3,w4,w2,w17,w23],[w3,w4,w1,w2,w17,w23],[w13,w3,w4,w2,w17,w23],[w3,w4,w2,w17,w36,w23],[w37,w3,w4,w2,w17,w23],[w155,w3,w4,w2,w17,w23],[w155,w4,w2,w17,w23],[w156,w3,w4,w2,w17,w23],[w156,w3,w2,w17,w23],[w3,w4,w39,w17,w23],[w196,w3,w4,w17,w23],[w51,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 27) (nx := s17_x_5) (decHints s17_P 373 [10378283799581631027,11796936009884776498,3633030682396793884,12404832258309570,1244139356775821858,2577521491604156706,1301860782705948850,14632530347673406481,13916704813460046561,1460328678646947845,5841751671805448721,1671803037037967042,1248196545376961605,13063906642638583042,5764801039429664769,15408221703071126940,10167771198843067222,5918712876861758365,221275688664314112,986339118741795643,774633239459398430,12914831560255070976,4472693076542656010,1233374837330743755,18307235908363240416,2170409271646503936,3666526117346284512,16145703804640436530,18696262189329]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 12 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 12) (nx := s17_x_6) (decHints s17_P 38 [7716278122584947593,18256486663034961964,4883028976966551233,528550759262]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 3783081412232492160
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,5,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,1,2)]),(1,[(3,0,2),(3,1,2)]),(0,[(0,0,2),(0,1,2)]),(1,[(0,0,2),(0,1,2)]),(2,[(1,1,2),(0,3,0)]),(3,[(0,0,1),(1,3,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(4,[(0,1,2),(1,3,0)]),(3,[(0,0,1)]),(3,[(3,0,1)]),(3,[(2,0,2),(3,3,1)]),(4,[(0,1,2),(3,3,0)]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,3,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(3,[(1,0,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[]),(4,[]),(0,[]),(1,[(3,0,2)]),(0,[(3,0,2)]),(4,[(3,0,1),(3,3,2)]),(2,[(1,1,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(1,0,2),(0,3,1)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(3,[(2,0,2)]),(4,[(0,0,2),(3,3,1)]),(4,[(3,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(2,1,2)]),(4,[(2,0,1)]),(4,[(1,0,2)]),(4,[(2,1,2),(3,1,2)]),(2,[]),(3,[]),(4,[(3,0,2)]),(4,[(0,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[7,10,12,13],[0,1,2,3,4,5,6,8,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,1024,4096,8192]
def s18_QM : List Nat := [1,2,4,8,16,32,64,256,512,2048,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 48 48 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[24,22,23,9,13,44,45,33,21,20,14,10,16,32,17,7],[6,8,12,40,4,28,34,11,2,3,29,37,46,47,35,61],[18,19,38,50,63,25,26,41,42,60,65,67,30,51,52,53],[54,56,57,58,59,62,68,48,49,55,64,66,70,71,99,120],[141,5,69,110,138,145,180,0,15,72,73,74,75,76,78,79],[85,87,91,92,95,96,97,98,109,114,115,116,123,125,128,130],[140,143,147,148,150,152,154,162,183,186,187,1,77,31,80,82],[83,86,88,93,101,39,111,112,113,117,124,127,135,136,139,142],[144,146,149,151,159,160,161,168,170,171,172,175,178,179,182,185],[188,193,197,203,205,89,94,102,103,104,105,106,107,108,118,119],[121,126,129,131,132,133,134,153,156,164,165,166,173,174,176,177],[184,189,196,200,204,27,81,84,90,36,137,155,157,158,163,167],[169,181,190,191,192,194,195,198,202,207,338,341,342,396,398,404],[100,122,199,201,211,212,213,214,215,217,220,225,235,246,254,255],[257,260,262,263,266,269,275,278,280,285,288,293,302,307,316,318],[322,325,328,336,347,351,355,356,357,358,359,376,381,384,43,206],[208,209,210,219,221,222,223,224,227,228,230]]
def s18_d_2_0 : List (List Nat) := [[w203,w55,w40],[w203,w204,w17],[w205,w55,w2],[w44,w206,w20],[w44,w206,w207],[w208,w0,w17],[w44,w207,w102],[w103,w44,w207],[w19,w209,w142],[w19,w209,w210],[w211,w22,w2],[w19,w210,w212],[w213,w19,w210],[w214,w4,w39],[w215,w127,w39],[w216,w4,w39],[w216,w39,w217],[w216,w39],[w218,w39,w217],[w21,w154,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2_0 : LevelN true s18_T 2 s18_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 9 [13118875676847635471,10207481]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_d_2_1 : List (List Nat) := [[w216,w21,w39],[w216,w154,w39],[w219,w220,w17],[w221,w222,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2_1 : LevelN true s18_T 2 s18_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_d_2 : List (List Nat) := (s18_d_2_0 ++ s18_d_2_1)
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := (LevelN_append s18_l_2_0 s18_l_2_1)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 24 = s18_d_2.length := rfl
def s18_d_3_0 : List (List Nat) := [[w203,w55,w2,w17],[w22,w203,w17,w40],[w41,w22,w203,w17],[w41,w38,w203,w4],[w41,w203,w3,w44],[w203,w3,w223,w17],[w0,w55,w2,w40],[w42,w0,w55,w2],[w0,w204,w2,w17],[w22,w205,w2,w17],[w224,w0,w2,w17],[w22,w225,w2,w17],[w0,w44,w2,w29],[w0,w154,w39,w2],[w4,w226,w227,w17],[w228,w0,w2,w17],[w3,w44,w2,w207],[w44,w2,w20,w43],[w4,w206,w20,w17],[w41,w0,w44,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_0 : LevelN true s18_T 3 s18_d_3_0 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 21 [14758542541621939661,15824359968456373432,10710353883859]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_1 : List (List Nat) := [[w0,w44,w2,w229],[w0,w230,w20,w17],[w231,w0,w44,w2],[w203,w73,w44,w2],[w41,w203,w73,w4],[w41,w203,w0,w44],[w203,w0,w223,w17],[w203,w0,w230,w17],[w0,w44,w206,w2],[w0,w44,w206],[w4,w206,w207,w17],[w232,w0,w44,w2],[w73,w44,w154,w2],[w73,w0,w230,w2],[w219,w44,w2,w17],[w0,w233,w102,w17],[w234,w44,w2,w17],[w0,w44,w39,w102],[w235,w103,w0,w17],[w103,w0,w44,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_1 : LevelN true s18_T 3 s18_d_3_1 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 21 [12699873832359390171,11186338104686260950,16307241962907]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_2 : List (List Nat) := [[w44,w2,w207,w17],[w0,w44,w2,w207],[w44,w39,w2,w207],[w44,w2,w207],[w236,w44,w39,w2],[w0,w237,w44,w2],[w238,w205,w2,w17],[w42,w14,w55,w4],[w42,w3,w55,w19],[w3,w55,w223,w2],[w22,w239,w2,w17],[w22,w21,w39,w17],[w4,w2,w240,w241],[w22,w19,w32,w17],[w3,w19,w210,w17],[w19,w98,w17,w142],[w4,w2,w209,w142],[w22,w19,w209,w17],[w22,w19,w209],[w4,w2,w209,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_2 : LevelN true s18_T 3 s18_d_3_2 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 26 [7771873671638791695,15342492670614048652,13246404504329836470,2014]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_3 : List (List Nat) := [[w6,w55,w19,w17],[w42,w6,w55,w4],[w22,w242,w19,w17],[w22,w243,w19,w17],[w6,w19,w21,w17],[w22,w6,w244,w17],[w42,w22,w19,w142],[w22,w19,w245,w17],[w22,w244,w2,w142],[w42,w22,w55,w19],[w22,w55,w223,w2],[w22,w55,w244,w2],[w19,w221,w2,w17],[w22,w233,w2,w212],[w246,w19,w2,w17],[w22,w19,w39,w212],[w247,w213,w22,w2],[w213,w22,w19,w39],[w19,w2,w210,w17],[w22,w19,w210,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_3 : LevelN true s18_T 3 s18_d_3_3 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 18 [15059676225254964239,17045466913548581903,11451663]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_4 : List (List Nat) := [[w19,w39,w210,w17],[w19,w210,w17],[w248,w19,w39,w17],[w22,w249,w19,w17],[w250,w204,w2,w17],[w214,w4,w2,w17],[w215,w127,w2,w17],[w215,w38,w4,w39],[w216,w4,w2,w17],[w216,w2,w217,w17],[w216,w2,w17],[w218,w2,w217,w17],[w4,w39,w217],[w127,w14,w4,w39],[w161,w4,w15,w17],[w251,w4,w2,w17],[w252,w84,w2,w17],[w253,w4,w2,w17],[w37,w254,w4,w2],[w21,w154,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_4 : LevelN true s18_T 3 s18_d_3_4 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 33 [5484220495555325085,11176805332723518637,15690557713008032971,12487438725316661199,3355]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_5 : List (List Nat) := [[w21,w4,w39,w36],[w21,w4,w226,w17],[w3,w21,w44,w39],[w3,w21,w255,w17],[w74,w3,w21,w39],[w216,w21,w2,w17],[w21,w39,w36],[w21,w226,w17],[w3,w256,w21,w39],[w257,w3,w21,w39],[w21,w39,w258,w17],[w154,w4,w2,w240],[w154,w2,w240],[w4,w226,w240],[w11,w154,w4,w39],[w216,w154,w2,w17],[w11,w154,w39],[w3,w4,w259,w39],[w125,w260,w2,w17],[w103,w260,w3,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_5 : LevelN true s18_T 3 s18_d_3_5 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 27 [14681099043829648796,14689593387498851324,1084975469622311369,96780231]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_6 : List (List Nat) := [[w213,w125,w3,w2],[w261,w3,w4,w39],[w3,w19,w154,w39],[w3,w154,w2,w262],[w26,w3,w154,w39],[w3,w263,w154,w39],[w264,w3,w154,w39],[w265,w154,w39,w2],[w266,w4,w2,w17],[w8,w4,w2,w267],[w268,w4,w2,w212],[w268,w213,w4,w2],[w269,w213,w3,w2],[w211,w3,w4,w2],[w103,w4,w270,w17],[w269,w103,w3,w17],[w271,w19,w4,w39],[w265,w213,w4,w2],[w19,w44,w39,w258],[w265,w19,w44,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_6 : LevelN true s18_T 3 s18_d_3_6 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 12 [15903257688991833051,8088488]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_7 : List (List Nat) := [[w19,w221,w39,w17],[w219,w2,w262,w17],[w4,w258,w220,w17],[w26,w219,w39,w17],[w4,w133,w272,w17],[w116,w4,w2,w17],[w4,w270,w102,w17],[w208,w3,w4,w17],[w273,w44,w4,w39],[w103,w4,w258,w17],[w219,w44,w39,w2],[w221,w255,w2,w17],[w265,w4,w222,w2],[w74,w221,w39,w2],[w274,w4,w2,w17],[w269,w219,w2,w17],[w269,w221,w2,w17],[w238,w250,w2,w17],[w203,w250,w223,w17],[w238,w55,w223,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3_7 : LevelN true s18_T 3 s18_d_3_7 := levelStep_fast (nl := 24) (nx := s18_x_2) (decHints s18_P 12 [5592093121888353227,2264001001139]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3 : List (List Nat) := (((s18_d_3_0 ++ s18_d_3_1) ++ (s18_d_3_2 ++ s18_d_3_3)) ++ ((s18_d_3_4 ++ s18_d_3_5) ++ (s18_d_3_6 ++ s18_d_3_7)))
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := (LevelN_append (LevelN_append (LevelN_append s18_l_3_0 s18_l_3_1) (LevelN_append s18_l_3_2 s18_l_3_3)) (LevelN_append (LevelN_append s18_l_3_4 s18_l_3_5) (LevelN_append s18_l_3_6 s18_l_3_7)))
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 160 = s18_d_3.length := by decide +kernel
def s18_d_4_0 : List (List Nat) := [[w231,w3,w4,w2,w17],[w275,w3,w4,w2,w17],[w22,w203,w2,w17],[w38,w203,w4,w2,w17],[w203,w3,w44,w2,w17],[w203,w3,w4,w17,w40],[w41,w203,w3,w4,w17],[w232,w3,w4,w2,w17],[w12,w73,w4,w2,w17],[w73,w3,w4,w39,w2],[w41,w73,w3,w4,w2],[w0,w55,w2,w17],[w22,w0,w39,w2,w17],[w22,w0,w2,w17,w40],[w41,w22,w0,w2,w17],[w42,w22,w0,w2,w17],[w0,w44,w2,w15,w17],[w0,w4,w2,w29,w17],[w0,w276,w4,w2,w17],[w12,w0,w44,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 66 [14830367664362364961,15950410315048266824,648574684191524048,17103846462142135330,12794019614821539224,4523234001326561476,176155755]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w0,w154,w2,w17],[w0,w4,w39,w2,w36],[w0,w4,w226,w2,w17],[w0,w4,w226,w17],[w277,w0,w4,w17],[w0,w278,w4,w2,w17],[w38,w0,w44,w2,w17],[w38,w0,w4,w39,w2],[w41,w38,w0,w4,w2],[w0,w44,w133,w2,w17],[w176,w0,w44,w2,w17],[w0,w3,w44,w39,w2],[w41,w0,w3,w44,w2],[w3,w4,w2,w207,w17],[w205,w3,w4,w2,w17],[w0,w3,w223,w2,w17],[w237,w3,w4,w2,w17],[w0,w3,w230,w2,w17],[w225,w3,w4,w2,w17],[w4,w2,w20,w17,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 78 [14498426556446907153,3691151592476339012,13332960683549070427,15820512000642888404,11516031440812028891,12831619643975651873,481902069310015957]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w0,w44,w2,w20,w17],[w41,w0,w4,w20,w17],[w0,w4,w2,w229,w17],[w231,w0,w4,w2,w17],[w0,w275,w4,w2,w17],[w203,w73,w4,w2,w17],[w203,w0,w44,w2,w17],[w203,w0,w4,w17,w40],[w41,w203,w0,w4,w17],[w0,w44,w2,w43],[w0,w4,w39,w2,w43],[w0,w4,w206,w2,w17],[w0,w4,w206,w17],[w279,w0,w4,w17],[w176,w73,w0,w2,w17],[w232,w0,w4,w2,w17],[w73,w0,w44,w2,w17],[w73,w0,w44,w2],[w73,w0,w4,w39,w2],[w41,w73,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 106 [10884922934896106395,1222358676477629967,1144180454479603696,17356129629367151665,2013388376162562049,2448763934843075595,69441085200602099,2590582650439279097,2535726376438404083,12912405207620631491,12916114759918689073,5456093974984978865,3599]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_3 : List (List Nat) := [[w0,w44,w154,w2,w17],[w0,w233,w44,w2,w17],[w0,w44,w2,w102,w17],[w235,w0,w44,w2,w17],[w103,w0,w44,w2,w17],[w0,w44,w39,w2,w17],[w0,w44,w39,w2],[w41,w0,w44,w2],[w42,w0,w44,w2,w17],[w0,w4,w2,w207,w17],[w4,w39,w2,w207,w17],[w4,w2,w207,w17],[w236,w4,w39,w2,w17],[w205,w0,w4,w2,w17],[w205,w4,w2,w17],[w0,w223,w2,w17],[w0,w237,w4,w2,w17],[w0,w230,w2,w17],[w0,w225,w4,w2,w17],[w35,w6,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_3 : LevelN true s18_T 4 s18_d_4_3 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 113 [3106151075119624475,3625948829296211263,13204380342723699703,17807188921990562609,2256851166559276929,15326721204732293942,1141655521814114544,8212102174619691782,7737454706575764331,4841705732016576543,3689611386507956531,9165141286617366290,11706903507499]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_4 : List (List Nat) := [[w3,w242,w4,w2,w17],[w243,w3,w4,w2,w17],[w3,w6,w4,w39,w17],[w42,w3,w6,w4,w17],[w14,w55,w4,w2,w17],[w280,w3,w4,w2,w17],[w3,w55,w19,w2,w17],[w3,w55,w4,w2,w40],[w42,w3,w55,w4,w2],[w22,w28,w4,w2,w17],[w22,w14,w19,w2,w17],[w22,w14,w4,w39,w17],[w42,w22,w14,w4,w17],[w22,w21,w2,w17],[w22,w4,w2,w281],[w22,w4,w2,w240,w17],[w22,w4,w2,w240],[w11,w22,w4,w39,w17],[w22,w101,w4,w2,w17],[w22,w35,w19,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_4 : LevelN true s18_T 4 s18_d_4_4 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 62 [13986245010275795202,17085284018709733195,17408668809717479711,17447996889403251601,9495757010472274480,9273773282746673152,3711]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_5 : List (List Nat) := [[w22,w4,w32,w2,w17],[w37,w22,w19,w2,w17],[w22,w282,w19,w2,w17],[w8,w22,w19,w2,w17],[w22,w3,w19,w39,w17],[w42,w22,w3,w19,w17],[w3,w4,w2,w210,w17],[w3,w204,w4,w2,w17],[w22,w3,w223,w2,w17],[w224,w3,w4,w2,w17],[w249,w3,w4,w2,w17],[w22,w3,w244,w2,w17],[w4,w2,w98,w17,w142],[w22,w19,w98,w17],[w22,w4,w39,w98,w17],[w22,w4,w2,w209,w17],[w22,w4,w2,w209],[w283,w22,w4,w2],[w6,w55,w4,w2,w17],[w22,w282,w6,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_5 : LevelN true s18_T 4 s18_d_4_5 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 92 [882824313943179131,2259486219126425081,2797307964921349562,17311881861597437744,12987110178176355285,18401614377418317731,16570907637038819846,12267666226545227256,840542214009036911,775247700599175868]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_6 : List (List Nat) := [[w22,w242,w4,w2,w17],[w22,w243,w4,w2,w17],[w22,w6,w19,w2,w17],[w22,w6,w19,w17],[w22,w6,w4,w39,w17],[w42,w22,w6,w4,w17],[w22,w19,w2,w17,w142],[w42,w22,w4,w2,w142],[w22,w4,w245,w2,w17],[w280,w22,w4,w2,w17],[w22,w55,w19,w2,w17],[w22,w55,w4,w2,w40],[w42,w22,w55,w4,w2],[w22,w19,w21,w2,w17],[w22,w233,w19,w2,w17],[w22,w19,w2,w17,w212],[w247,w22,w19,w2,w17],[w213,w22,w19,w2,w17],[w22,w19,w39,w2,w17],[w22,w19,w39,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_6 : LevelN true s18_T 4 s18_d_4_6 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 99 [4299446689714409339,2481267047581498144,18248323560118386930,2297385279617194961,9781290423069897135,9291611838354628383,5111927476617864186,4306549808715079661,7634645284005036274,3111775629382710639,3529313261942144831,9292104119104767225,196507953017318379]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_7 : List (List Nat) := [[w41,w22,w19,w2,w17],[w42,w22,w19,w17],[w22,w4,w2,w210,w17],[w4,w39,w2,w210,w17],[w4,w2,w210,w17],[w248,w4,w39,w2,w17],[w22,w204,w4,w2,w17],[w204,w4,w2,w17],[w22,w223,w2,w17],[w22,w224,w4,w2,w17],[w22,w249,w4,w2,w17],[w22,w244,w2,w17],[w284,w3,w4,w2,w17],[w3,w285,w4,w2,w17],[w215,w38,w4,w2,w17],[w215,w3,w19,w2,w17],[w215,w3,w4,w39,w17],[w42,w215,w3,w4,w17],[w239,w3,w4,w2,w17],[w28,w3,w4,w39,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_7 : LevelN true s18_T 4 s18_d_4_7 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 85 [16282125064125187831,15055871070092955199,8863219836872191867,3421470659165622139,840485038904706772,16193293029525880846,15274521665735014608,13547421046617337903,1511276623472573039,46265779]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_8 : List (List Nat) := [[w41,w28,w3,w4,w2],[w4,w2,w217,w17],[w127,w14,w4,w2,w17],[w38,w14,w4,w39,w2],[w38,w14,w4,w39,w17],[w38,w14,w4,w39],[w41,w38,w14,w4,w2],[w42,w38,w14,w4,w17],[w3,w4,w286,w2,w17],[w14,w3,w44,w4,w39],[w287,w3,w4,w2,w17],[w14,w3,w4,w255,w17],[w74,w14,w3,w4,w39],[w14,w4,w39,w258,w17],[w84,w4,w2,w15,w17],[w4,w2,w288,w17],[w37,w252,w4,w2,w17],[w3,w289,w4,w2,w17],[w254,w3,w4,w2,w17],[w3,w252,w44,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_8 : LevelN true s18_T 4 s18_d_4_8 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 63 [1391514398525747791,7998581690529467057,10465381107388608330,9317833920030781336,2141702532005145481,17739490873567410200,5701581658234695584,16678]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_9 : List (List Nat) := [[w103,w3,w4,w15,w17],[w290,w3,w4,w2,w17],[w3,w44,w4,w2,w29],[w3,w4,w2,w291,w17],[w74,w3,w4,w2,w29],[w292,w3,w4,w2,w17],[w21,w4,w2,w17,w36],[w3,w256,w4,w2,w17],[w293,w3,w4,w2,w17],[w3,w21,w44,w2,w17],[w74,w3,w21,w2,w17],[w3,w21,w4,w39,w17],[w21,w2,w17,w36],[w3,w256,w21,w2,w17],[w3,w21,w2,w17,w294],[w257,w3,w21,w2,w17],[w293,w3,w21,w2,w17],[w3,w21,w39,w17],[w4,w2,w240,w36],[w295,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_9 : LevelN true s18_T 4 s18_d_4_9 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 88 [9436087057382445804,3386772598457829199,3529030970386692873,17563035392594098223,13599516051572997008,4251463172977048252,4877482799811457456,17514388725794666575,10364746037356894504,9995891447159544641,503876431]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_10 : List (List Nat) := [[w3,w44,w4,w2,w240],[w74,w3,w4,w2,w240],[w3,w256,w4,w2,w240],[w295,w3,w4,w2,w240],[w11,w154,w4,w2,w17],[w11,w154,w2,w17],[w11,w4,w39,w36],[w11,w4,w226,w17],[w3,w4,w259,w2,w17],[w11,w3,w44,w4,w39],[w296,w3,w4,w2,w17],[w11,w3,w4,w255,w17],[w74,w11,w3,w4,w39],[w3,w4,w39,w297,w17],[w11,w4,w39,w258,w17],[w298,w3,w4,w2,w17],[w299,w3,w4,w2,w17],[w260,w35,w4,w2,w17],[w260,w3,w19,w2,w17],[w260,w3,w44,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_10 : LevelN true s18_T 4 s18_d_4_10 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 93 [2663881037297359624,17357361351411314459,11886055917132255032,3429941614262303899,14048186879657620216,8428936795542578936,17306013114794315919,5693127965341085686,14019588858282783032,1374196568834576517,1167]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_11 : List (List Nat) := [[w300,w3,w4,w2,w17],[w3,w276,w4,w39,w2],[w41,w3,w276,w4,w2],[w125,w12,w4,w2,w17],[w3,w4,w301,w2,w17],[w103,w12,w3,w4,w17],[w302,w3,w4,w2,w17],[w303,w3,w4,w2,w17],[w3,w304,w4,w2,w17],[w125,w3,w19,w2,w17],[w125,w3,w44,w2,w17],[w305,w3,w4,w2,w17],[w101,w3,w4,w39,w17],[w42,w101,w3,w4,w17],[w3,w4,w306,w2,w17],[w213,w35,w3,w4,w2],[w3,w307,w4,w2,w17],[w3,w263,w4,w2,w17],[w261,w3,w4,w2,w17],[w3,w19,w154,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_11 : LevelN true s18_T 4 s18_d_4_11 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 30 [149901922201636641,2039866886590497794,59937793690767931]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_12 : List (List Nat) := [[w3,w19,w4,w39,w36],[w3,w19,w4,w226,w17],[w3,w4,w2,w262,w36],[w3,w4,w2,w308,w17],[w26,w3,w154,w2,w17],[w26,w3,w4,w39,w36],[w26,w3,w4,w226,w17],[w309,w3,w4,w2,w17],[w3,w154,w4,w39,w2],[w3,w263,w154,w2,w17],[w3,w154,w2,w310,w17],[w264,w3,w154,w2,w17],[w309,w3,w154,w2,w17],[w3,w154,w39,w2],[w265,w4,w39,w2,w36],[w311,w3,w4,w39,w2],[w312,w3,w4,w2,w17],[w3,w263,w4,w226,w17],[w312,w3,w4,w226,w17],[w3,w313,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_12 : LevelN true s18_T 4 s18_d_4_12 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 78 [17303877728824000185,5756993478480499940,17891864613381010591,9167951287740069058,18324895171639775665,9801513413262815527,9562030352024140216,10644557983818104927,257]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_13 : List (List Nat) := [[w161,w3,w4,w2,w17],[w3,w19,w84,w2,w17],[w314,w3,w4,w2,w17],[w3,w19,w4,w32,w17],[w26,w3,w4,w32,w17],[w3,w315,w4,w2,w17],[w37,w213,w3,w4,w2],[w316,w3,w4,w2,w17],[w317,w3,w4,w2,w17],[w318,w3,w4,w2,w17],[w127,w3,w44,w2,w17],[w127,w3,w4,w39,w2],[w41,w127,w3,w4,w2],[w228,w3,w4,w2,w17],[w278,w3,w4,w39,w17],[w42,w278,w3,w4,w17],[w3,w4,w319,w2,w17],[w38,w3,w19,w4,w39],[w320,w3,w4,w2,w17],[w38,w3,w4,w2,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_13 : LevelN true s18_T 4 s18_d_4_13 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 27 [1418679233231865074,1341029549034580674,15441588]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_14 : List (List Nat) := [[w26,w38,w3,w4,w39],[w265,w38,w4,w39,w2],[w282,w4,w321,w2,w17],[w8,w322,w4,w2,w17],[w3,w19,w4,w2,w267],[w3,w323,w19,w4,w2],[w19,w4,w270,w2,w17],[w268,w19,w4,w2,w17],[w269,w3,w19,w2,w17],[w3,w233,w4,w2,w212],[w213,w3,w233,w4,w2],[w233,w4,w270,w2,w17],[w268,w233,w4,w2,w17],[w269,w3,w233,w2,w17],[w103,w3,w233,w4,w17],[w324,w19,w4,w2,w17],[w271,w19,w4,w2,w17],[w3,w19,w44,w2,w212],[w3,w19,w4,w39,w212],[w3,w19,w230,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_14 : LevelN true s18_T 4 s18_d_4_14 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 43 [17386132838746157209,12853015999507479367,17467481012215418659,2734025754722111269,14975299301030220530,2690884487172012963]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_15 : List (List Nat) := [[w247,w213,w3,w4,w2],[w213,w3,w19,w44,w2],[w213,w3,w19,w4,w39],[w213,w3,w4,w39,w2],[w41,w213,w3,w4,w2],[w3,w19,w44,w102,w17],[w103,w3,w19,w44,w17],[w3,w19,w44,w39,w2],[w3,w19,w44,w39,w17],[w3,w19,w44,w39],[w41,w3,w19,w44,w2],[w42,w3,w19,w44,w17],[w19,w4,w2,w258,w17],[w265,w19,w4,w2,w17],[w19,w4,w39,w258,w17],[w265,w19,w4,w39,w17],[w269,w3,w19,w39,w17],[w4,w2,w262,w325,w17],[w326,w4,w2,w262,w17],[w3,w4,w39,w220,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_15 : LevelN true s18_T 4 s18_d_4_15 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 57 [17608830654424020623,16995418627482329776,2554178043819995115,17565181193655624818,13069414182047939397,17367708943839852471,1144]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_16 : List (List Nat) := [[w26,w4,w39,w258,w17],[w265,w26,w4,w39,w17],[w3,w44,w4,w272,w17],[w327,w3,w44,w4,w17],[w126,w4,w133,w2,w17],[w105,w176,w4,w2,w17],[w44,w4,w270,w2,w17],[w268,w44,w4,w2,w17],[w269,w3,w44,w2,w17],[w3,w233,w4,w102,w17],[w273,w44,w4,w2,w17],[w328,w44,w4,w2,w17],[w3,w44,w4,w39,w102],[w3,w244,w44,w2,w17],[w235,w103,w3,w4,w17],[w103,w3,w44,w4,w39],[w103,w3,w4,w39,w17],[w42,w103,w3,w4,w17],[w44,w4,w2,w258,w17],[w265,w44,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_16 : LevelN true s18_T 4 s18_d_4_16 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 39 [6853100985851115407,17536921250115066102,6051307185493449539,7457769614080064399,17825007765651699954,7717764028410834]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_17 : List (List Nat) := [[w44,w4,w39,w2,w258],[w265,w44,w4,w39,w2],[w269,w3,w44,w39,w2],[w4,w255,w2,w329,w17],[w330,w4,w255,w2,w17],[w3,w4,w39,w222,w2],[w74,w4,w39,w2,w258],[w74,w265,w4,w39,w2],[w265,w4,w39,w2,w17],[w331,w4,w2,w258,w17],[w265,w4,w2,w258,w17],[w233,w4,w2,w258,w17],[w269,w4,w2,w258,w17],[w219,w4,w39,w2,w17],[w4,w39,w226,w258,w17],[w219,w4,w2,w17],[w4,w39,w2,w258,w17],[w265,w332,w4,w2,w17],[w221,w4,w39,w2,w17],[w265,w4,w39,w2,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_17 : LevelN true s18_T 4 s18_d_4_17 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 51 [17850052071201401707,17548259979095973874,8498459749570355079,17897141120800854139,4898150240015388552,6888246496745549931,9996789]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_18 : List (List Nat) := [[w265,w233,w4,w2,w17],[w265,w269,w4,w2,w17],[w221,w4,w2,w17],[w4,w270,w39,w2,w17],[w268,w4,w39,w2,w17],[w236,w269,w4,w2,w17],[w248,w269,w4,w2,w17],[w333,w4,w2,w17],[w334,w4,w2,w17],[w250,w223,w4,w2,w17],[w238,w223,w4,w2,w17],[w250,w3,w223,w2,w17],[w250,w223,w2,w17],[w3,w223,w335,w2,w17],[w336,w3,w223,w2,w17],[w238,w3,w223,w2,w17],[w238,w223,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_18 : LevelN true s18_T 4 s18_d_4_18 := levelStep_fast (nl := 160) (nx := s18_x_3) (decHints s18_P 62 [12974589704061345643,6848144415360072887,1388007057914503176,4663863986781171723,17523703182994289871,4316964896940580785,14727852]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := ((((s18_d_4_0 ++ s18_d_4_1) ++ (s18_d_4_2 ++ s18_d_4_3)) ++ ((s18_d_4_4 ++ s18_d_4_5) ++ (s18_d_4_6 ++ (s18_d_4_7 ++ s18_d_4_8)))) ++ (((s18_d_4_9 ++ s18_d_4_10) ++ (s18_d_4_11 ++ (s18_d_4_12 ++ s18_d_4_13))) ++ ((s18_d_4_14 ++ s18_d_4_15) ++ (s18_d_4_16 ++ (s18_d_4_17 ++ s18_d_4_18)))))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_4_0 s18_l_4_1) (LevelN_append s18_l_4_2 s18_l_4_3)) (LevelN_append (LevelN_append s18_l_4_4 s18_l_4_5) (LevelN_append s18_l_4_6 (LevelN_append s18_l_4_7 s18_l_4_8)))) (LevelN_append (LevelN_append (LevelN_append s18_l_4_9 s18_l_4_10) (LevelN_append s18_l_4_11 (LevelN_append s18_l_4_12 s18_l_4_13))) (LevelN_append (LevelN_append s18_l_4_14 s18_l_4_15) (LevelN_append s18_l_4_16 (LevelN_append s18_l_4_17 s18_l_4_18)))))
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 377 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w203,w3,w4,w2,w17],[w73,w3,w4,w2,w17],[w22,w0,w2,w17],[w0,w4,w2,w15,w17],[w12,w0,w4,w2,w17],[w0,w4,w2,w17,w36],[w38,w0,w4,w2,w17],[w0,w3,w44,w2,w17],[w0,w3,w4,w39,w2,w17],[w0,w3,w4,w2,w17,w40],[w41,w0,w3,w4,w2,w17],[w42,w0,w3,w4,w2,w17],[w0,w4,w2,w20,w17],[w203,w0,w4,w2,w17],[w0,w4,w2,w17,w43],[w73,w0,w4,w2,w17],[w0,w44,w2,w17],[w0,w4,w39,w2,w17],[w0,w4,w2,w17,w40],[w41,w0,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 505 [4382003683276095554,14988050530129939923,226821349355602114,66785217043571200,15114572931477078464,10101021832743364823,288522617886786016,13837256881279337921,1373598720125375263,1156313966134231055,1350268187459125419,1234251353005552146,13984258553625317140,228840255830037521,1590371135255592991,1216453698953261339,2016797977071431999,17590816061277805325,17040892687277355059,4908661871673413648,4544149943760203853,5904783229730680869,233943036119037397,13386305235232769599,441141940188874165,17582189782678769276,54642447673556901,4651105744189616624,17351066494729187328,224623761814069137,1350303372000837059,3700255960435126834,13984175953350836020,3763922271322657,16569235611119251484,17415823309634916191,13204302401413823782,18329399459523048945,2505122067913711605,13848553406209184754,4679318024206151806,2821231371502580208,3117396381909907319,3472435790050247476,1365640941518673648,17308233538155459122,3616262073240191987,8014753284428059447,57304512673969]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w42,w0,w4,w2,w17],[w3,w6,w4,w2,w17],[w3,w55,w4,w2,w17],[w22,w14,w4,w2,w17],[w11,w22,w4,w2,w17],[w22,w35,w4,w2,w17],[w37,w22,w4,w2,w17],[w22,w3,w19,w2,w17],[w22,w3,w4,w39,w2,w17],[w22,w3,w4,w2,w17,w40],[w41,w22,w3,w4,w2,w17],[w42,w22,w3,w4,w2,w17],[w22,w4,w2,w98,w17],[w22,w6,w4,w2,w17],[w22,w4,w2,w17,w142],[w22,w55,w4,w2,w17],[w22,w19,w2,w17],[w22,w4,w39,w2,w17],[w22,w4,w2,w17,w40],[w41,w22,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 501 [8373083557962475248,12695413339797007260,16225389745889559362,3670732909515698593,607778085135675187,8003351714479145490,4914254172251689241,17388133160569608815,2306008971380523300,10448209301453417504,153685407395172140,19404937138343884,18059782642925368879,2450292788395252384,1132425578766442747,4647569617396225,360888128770871660,17345318968014158596,4292198417809256594,17447990932291122106,3410121136650612642,9948228311594223748,5478894139803411192,1158296953292787728,2950222019306408705,17764154700761993236,1230639864017296420,14603853820080749082,12407154371054604204,12641335464069904634,5255840532404552097,848067692721259008,14037244864585109259,12889764972388676850,2436642913145260816,1876606004613810976,797276883148409617,1477086965880987665,4301204134225974769,18031015631571187343,12862064915481836468,6340275759149618675,9197863020001424479,17408937654693756614,2848796128282210661,795763290774107943,6848625700720321210,13326356421012425490,801836961881635770,8498589412954606498,795853697725804811,831911757473952685,47630]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w42,w22,w4,w2,w17],[w215,w3,w4,w2,w17],[w28,w3,w4,w2,w17],[w38,w14,w4,w2,w17],[w14,w3,w19,w4,w2,w17],[w14,w3,w44,w4,w2,w17],[w74,w14,w3,w4,w2,w17],[w14,w3,w4,w39,w2,w17],[w14,w3,w4,w39,w17],[w41,w14,w3,w4,w2,w17],[w42,w14,w3,w4,w17],[w37,w4,w2,w15,w17],[w3,w252,w4,w2,w17],[w3,w44,w4,w2,w15,w17],[w74,w3,w4,w2,w15,w17],[w3,w4,w2,w29,w17],[w3,w21,w4,w2,w17],[w3,w21,w2,w17],[w3,w4,w2,w281],[w3,w4,w2,w240,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 403 [3144113058660141297,9197117656089540511,12877620521412265457,9618665170930594,2164154664624398864,10949033958078155308,3552480461833767263,14981488109793837355,4857079486279701,12247995484766001392,6854797549745339295,17333525866009915416,1004559941169716103,76455146443309997,11066920955402948449,3817250629686270335,18131397509734046961,4107565504902701033,10742234881368651215,13055754292133039707,13614670573122673141,1331976268817420048,1282665066895229202,8948104847776751618,12676776418629967092,8056708627048558864,4098521393399927568,1250875969046385148,14927709688826893761,4859854406422015,5787403439380939266,3580116589976674527,16000722971032161779,431797993727909836,1084786990303743790,1004849035875733504,1005797013132992303,6188021697943458911,17317524424881300804,3095032736780406882,1005005364730196448,3565232007384022927,283729]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w3,w4,w2,w240],[w11,w4,w2,w17,w36],[w11,w3,w44,w4,w2,w17],[w74,w11,w3,w4,w2,w17],[w11,w3,w4,w39,w17],[w260,w3,w4,w2,w17],[w3,w276,w4,w2,w17],[w12,w35,w4,w2,w17],[w12,w3,w19,w4,w2,w17],[w12,w3,w44,w4,w2,w17],[w74,w12,w3,w4,w2,w17],[w12,w3,w4,w39,w2,w17],[w41,w12,w3,w4,w2,w17],[w125,w3,w4,w2,w17],[w101,w3,w4,w2,w17],[w35,w3,w19,w4,w2,w17],[w26,w35,w3,w4,w2,w17],[w35,w3,w44,w4,w2,w17],[w35,w3,w4,w39,w2,w17],[w42,w35,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 308 [193373664951202528,11816021415678985472,17293969103253139679,4323456745828494861,16076989612201935535,1057003356300582384,17293855485733194481,112323869646123546,4683798596083363611,17356660624446390751,17356870824772594425,11599470968250163093,17911852817389288177,2382723114322014042,9231802235959255057,14532862018379243788,1157161290375896560,3112198577362349870,135014506704662800,1369252745004773406,17438537059818020336,10011784674734178714,1233411309432741362,7566329953086676465,2158069814696876719,12610081360510471136,12817264473532134475,13047454789766602511,16078619167690574591,2163503537568352017,17334669416140897919,1175753906076033309,5481407460124092207,121628728439734288,1157716481487622401,24579792704]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w3,w19,w4,w2,w17,w36],[w26,w3,w4,w2,w17,w36],[w3,w154,w4,w2,w17],[w3,w154,w2,w17],[w3,w4,w39,w2,w36],[w3,w4,w226,w2,w17],[w3,w4,w226,w17],[w277,w3,w4,w17],[w3,w84,w4,w2,w17],[w3,w4,w32,w2,w17],[w37,w3,w19,w4,w2,w17],[w37,w26,w3,w4,w2,w17],[w127,w3,w4,w2,w17],[w278,w3,w4,w2,w17],[w38,w3,w19,w4,w2,w17],[w26,w38,w3,w4,w2,w17],[w38,w3,w44,w4,w2,w17],[w38,w3,w4,w39,w2,w17],[w38,w3,w4,w39,w2],[w41,w38,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 397 [16132208261656951553,3532249402795044625,2158105888391569887,3297274988478591554,17356659778314637601,2819780328803078508,14132823245696397824,2004497803855541101,2157753503717580638,2440865364878417810,7150909026837050220,13296879819796541686,2440682715847604986,2440752229316157320,76843840992217231,16929419448923972011,17455690600534973938,3903213987684114973,1590134563342971235,17451975376500809502,4747191163477505571,16276274402223670597,2162322794904695653,17600840302049546013,3590831112300151581,16171350968507051779,3593633023303794530,230441243300273655,6138933107409629663,11753818286076670431,1189827661450649072,17601121848984150556,9003224640501371677,2161501180483334929,1449580890425462788,17707891084937605137,4268270346726093853,1469332301165080834,2315439269476169217,17654393234072278207,2159625995317870939,581519074882769139,9852180123447582472,5405246873705117375,17632722967704418400,20344425249]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w42,w38,w3,w4,w2,w17],[w282,w3,w19,w4,w2,w17],[w3,w19,w4,w321,w2,w17],[w8,w3,w19,w4,w2,w17],[w322,w3,w19,w4,w2,w17],[w3,w233,w19,w4,w2,w17],[w3,w233,w4,w2,w17],[w3,w19,w4,w2,w17,w212],[w247,w3,w19,w4,w2,w17],[w213,w3,w19,w4,w2,w17],[w213,w3,w4,w2,w17],[w3,w19,w44,w2,w17],[w3,w19,w4,w39,w2,w17],[w3,w19,w4,w39,w17],[w41,w3,w19,w4,w2,w17],[w42,w3,w19,w4,w17],[w3,w4,w2,w262,w17],[w26,w3,w4,w39,w17],[w126,w3,w44,w4,w2,w17],[w3,w44,w4,w133,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 281 [15704968752812593153,17955581517380748785,16070287412755014685,4746561576243624769,16085648534788120060,13312415510740991553,3827480307462118904,17801031066934435585,5899665976916413209,16081001122168643063,13795285030831020369,12836451160247598969,5899650769510942194,3108093976417476093,2157983674689268530,16117242540917383089,4852157679783751777,16128830570973224738,18140255371178295649,16132738014957649867,12391130077685741665,17832448420834937842,13122920187503507362,2157842638641561519,14275838172148478885,2464231472521592690,17321371062171713319,6582984072212755947,3653659489945463595,2117218561652685811,2157824413408828912,4909811411475461492,3816270688308269748,13769507304248407860,18207792384784366576,5124517772748859165,171158712841269680]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_6 : List (List Nat) := [[w105,w3,w44,w4,w2,w17],[w176,w3,w44,w4,w2,w17],[w3,w233,w44,w4,w2,w17],[w3,w44,w4,w2,w102,w17],[w235,w3,w44,w4,w2,w17],[w103,w3,w44,w4,w2,w17],[w103,w3,w4,w2,w17],[w3,w44,w4,w39,w2,w17],[w3,w44,w4,w39,w2],[w41,w3,w44,w4,w2],[w42,w3,w44,w4,w2,w17],[w3,w4,w255,w2,w17],[w74,w3,w4,w39,w2],[w331,w3,w4,w39,w2,w17],[w3,w4,w39,w2,w258,w17],[w4,w39,w2,w258,w17],[w4,w2,w258,w17],[w265,w3,w4,w39,w2,w17],[w265,w4,w39,w2,w17],[w265,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_6 : LevelN true s18_T 5 s18_d_5_6 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 316 [5471903608233533873,7430362276162302459,17487705140192834015,18046450926752864029,7052508689044846365,8200906155705102945,10025641409620429631,2746631112793652287,11496320063633322463,2161393069426160241,4546416752531835665,2500187744775970301,9684565208704625909,17618608923235271160,4788019487039248413,17811580255019146738,13148219511426672669,4560822018410527592,13782197434101921971,213671334945929406,2157513941735448052,16108514986038329720,2482388737052537601,4143838509922792235,18123012288665842740,17377688056649658361,15572867897523867610,9899062042718835615,17775868118006504952,6852541226560759325,17709783768849980918,17478997557203148585,7052505811055848314,2167236233040410296,11474633870565081567,17318760790348909236,4746543291041963833,1485970133227618553,13299656885888204697,2160428058733518327,4340546579690807063,2158033926935547500,8893619248827981993,7794032981662990815,27708]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_7 : List (List Nat) := [[w332,w3,w4,w39,w2,w17],[w3,w233,w4,w39,w2,w17],[w269,w3,w4,w39,w2,w17],[w269,w3,w4,w2,w17],[w33,w4,w2,w17],[w34,w4,w2,w17],[w3,w223,w4,w2,w17],[w3,w223,w2,w17],[w3,w230,w4,w2,w17],[w3,w4,w39,w2,w17],[w3,w244,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_7 : LevelN true s18_T 5 s18_d_5_7 := levelStep_fast (nl := 377) (nx := s18_x_4) (decHints s18_P 236 [6421554360269866143,18411242806551744991,17338712051911133469,17334882131966844736,2160709533526104349,2202786952801017704,8584471608942436097,10511170663123225591,3703475353575317007,4924089201167884628,11664046315336512357,13498397671352762625,3999121526149067055,13023093127042022179,17555558380338885483,16098712758809217565,7148994116143937441,5996074216400335941,10025849177274060884,11237100270123430795,17299626961708397451,3595885878227570729,3110597629662473027,2534157373861443919,383564422015267367]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3)) ++ ((s18_d_5_4 ++ s18_d_5_5) ++ (s18_d_5_6 ++ s18_d_5_7)))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3)) (LevelN_append (LevelN_append s18_l_5_4 s18_l_5_5) (LevelN_append s18_l_5_6 s18_l_5_7)))
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 151 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := [[w0,w3,w4,w2,w17],[w0,w4,w2,w17],[w22,w3,w4,w2,w17],[w22,w4,w2,w17],[w14,w3,w4,w2,w17],[w3,w4,w2,w15,w17],[w11,w3,w4,w2,w17],[w12,w3,w4,w2,w17],[w35,w3,w4,w2,w17],[w3,w4,w2,w17,w36],[w37,w3,w4,w2,w17],[w38,w3,w4,w2,w17],[w3,w19,w4,w2,w17],[w26,w3,w4,w2,w17],[w3,w44,w4,w2,w17],[w74,w3,w4,w2,w17],[w3,w4,w39,w2,w17],[w3,w4,w2,w17,w40],[w41,w3,w4,w2,w17],[w42,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 151) (nx := s18_x_5) (decHints s18_P 911 [57702391700652514,39441948168159328,1354599348830928,10195425107838689885,779206361772245661,14992478891121238684,17370754371739855824,13979754820876177776,1288293449785683496,1293114743029100784,2602854021859505634,1458915036889027212,7202697668382893375,11957092349130307103,3318448138519314688,14420369837002850831,2246370368497331282,1355796748835332601,17298610809102926096,1303122591623172400,2195035321004561,16145792868331636037,1157249070436319780,2806146217475531232,945474807026217696,14645649367600743680,1302171503341354844,16280813236515769663,17316341735488492496,4543094910463574513,6057152859759636686,22518371532678112,3318888140655061488,4610299473604644639,7378866200855642047,2234084555374788687,18285510786938175517,8004074242619923574,7149868350427959832,5698511598870228758,360290508549025281,548519132757760,15226421373609837327,2388000043662390113,16163684119309538033,76586615594554833,2045463006227202320,7378297032347338063,5699638511859332911,14407597897079729928,1095202843619842079,18099904169611773177,2171455307729270280,13040822661965357605,365940577603535605,3345986808726020690,17532362713027855678,17673619652303016546,2402935129854504967,1122513682386899693,17465615722082198520,1726555369112285140,17448737337807610495,6931426064180936453,17749625540238663985,8049054447046156837,12751430136464028515,5904816661632738867,6870238135207265935,17951090141564907268,8027225736504890785,2860619740349075305,6319951394980296591,8867419681269448559,69758886305748582,3914830271643368379,17660024896508724579,10330047217956271461,6135358124594007898,3557902406371329334,7383640744964534369,2273063327260555103,3906381149330432499,5185485234194313974,1514446791362786867,14480518325506147604,17488246847328689748,357284431365881665,17488958066934689638,28522728876550933]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 20 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 20) (nx := s18_x_6) (decHints s18_P 26 [6723097084567936461,2648939692275101165,58564374409364141]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 6305135687054153600
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s13_B s13_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(12297829382473034410,5,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[(2,1,2)]),(1,[(0,1,2),(3,3,0)]),(1,[(0,0,2),(3,3,1)]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[]),(2,[(2,1,2)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[7,9,10,12,14],[1,2,3,4,5,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,512,1024,4096,16384]
def s19_QM : List Nat := [2,4,8,16,32,64,2048,8192,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 511 5 9 512 68853957121 35184372088831 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[7,4,6,2,10,17,11,12,9,3,8,14,16,1,15,13],[0,5,27,18,30,31,32,33]]
def s19_d_3 : List (List Nat) := [[w324,w4,w2,w17],[w337,w39,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [11099]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w3,w233,w4,w2,w17],[w3,w4,w2,w17,w212],[w247,w3,w4,w2,w17],[w213,w3,w4,w2,w17],[w3,w19,w44,w2,w17],[w74,w3,w44,w2,w17],[w3,w44,w4,w102,w17],[w269,w3,w39,w2,w17],[w269,w3,w4,w2,w17],[w269,w3,w2,w17],[w3,w230,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 19 [4296753087607674771,152973466]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 11 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w3,w19,w4,w2,w17],[w3,w44,w4,w2,w17],[w74,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 11) (nx := s19_x_4) (decHints s19_P 73 [13021876856826632216,1452323034894435248,11178541991619462164,1252088657792252843,459472769636151382,90]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 3 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 3) (nx := s19_x_5) (decHints s19_P 14 [2427452313915391457,37]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 8646726018855294848
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[7,9,12,14,19,21,22,25,26,29],[1,3,5,6,13,15,27])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,512,4096,16384,524288,2097152,4194304,33554432,67108864,536870912]
def s20_QM : List Nat := [2,8,32,64,8192,32768,134217728]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_7 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 8502925840827315712
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[9,10,12,13,14],[1,2,4,8,11,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [512,1024,4096,8192,16384]
def s21_QM : List Nat := [2,4,16,256,2048,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 5 6 64 17043521 1073741823 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 6292187640553953106
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,16,64,256,512,1024]
def s22_QM : List Nat := [1,4,8,32,2048,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 6 6 64 1090785345 68719476735 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 8603132461567997796
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,32,256,512,1024,4096]
def s23_QM : List Nat := [1,2,8,16,128,2048]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 6 6 64 1090785345 68719476735 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 8531636726545151590
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,5,6,9,10,12],[0,3,4,8])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,32,64,512,1024,4096]
def s24_QM : List Nat := [1,8,16,256]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 7 4 16 17895697 268435455 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2784]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 8358808453694649344
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[10,12,13],[2,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [1024,4096,8192]
def s25_QM : List Nat := [4,16,256,512,2048,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 63 3 6 64 4161 262143 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 17865854492729164800
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,16,20),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,4,3],false),(18374966859414961920,4,[0,2,1,4],false),(1085102592571150095,4,[0,1,4,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[10,14,20,24,25,26,31],[2,4,6,8,11,12,15,16,17,27])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1024,16384,1048576,16777216,33554432,67108864,2147483648]
def s26_QM : List Nat := [4,16,64,256,2048,4096,32768,65536,131072,134217728]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 1023 7 10 1024 1154048505100108801 (ofL [1152921504606846975,1023]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,0,3,2,4]]
def s26_d_4 : List (List Nat) := [[w22,w4,w2,w17,w23],[w92,w3,w4,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 2 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 2) (nx := s26_x_4) (decHints s26_P 8 [1124073761]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def stop_T : Nat := 4552061895137315904
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10),(4,8,24),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (67555025218437360,5,[0,5,1],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361376567555522560,6,[5,1,0,3],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1431655765,4,[2,4,3,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,5,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (264913582878960,5,[0,5,1],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,5,1,3],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,0,5,4,3],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (723401728380766730,4,[4,5,1,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914689804861440,4,[2,3,4,1],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,1,0,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17294086455919964160,6,[5,1,0,4],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,3,4,5],false) := mkSlice (w := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,9,[2,1,4,5,3],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,5,4,3,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71776119077928960,8,[0,2,5,1],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1095216660735,8,[0,2,5,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,5,0,1,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (280375465148160,7,[2,0,5,1],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,3,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12297641735351828480,6,[1,2,5,3],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (225176545447116,5,[2,0,5,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,5,[2,1,0,4],false) := mkSlice (w := 40) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12249977906276641280,6,[2,5,1,4],false) := mkSlice (w := 9) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (187647121205930,6,[2,3,1,5],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361700864190383365,4,[4,5,1,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294967295,6,[0,2,4,1,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (71777214277877760,4,[2,0,1],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,1,0,3],false) := mkSlice (w := 48) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3435973836,4,[0,4,2,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,3,4,1],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
def stop_Z : List SliceD := [(67555025218437360,5,[0,5,1],false),(17361376567555522560,6,[5,1,0,3],false),(1431655765,4,[2,4,3,1],false),(4919131752989213764,4,[2,5,3],false),(264913582878960,5,[0,5,1],false),(6148820867675914240,6,[2,5,1,3],false),(14757395258967641292,7,[2,0,5,4,3],false),(723401728380766730,4,[4,5,1,3],false),(6148914689804861440,4,[2,3,4,1],false),(17361641481138401520,7,[5,1,0,3,4],false),(17294086455919964160,6,[5,1,0,4],false),(11574427654092267680,4,[1,3,4,5],false),(12297829382473034410,9,[2,1,4,5,3],false),(6148914691236517205,8,[2,5,4,3,1],false),(71776119077928960,8,[0,2,5,1],false),(1095216660735,8,[0,2,5,1],false),(18374966859414961920,8,[2,5,0,1,4],false),(280375465148160,7,[2,0,5,1],false),(93823560602965,5,[2,5,3,1],false),(12297641735351828480,6,[1,2,5,3],false),(225176545447116,5,[2,0,5,3],false),(18374966855136706560,5,[2,1,0,4],false),(12249977906276641280,6,[2,5,1,4],false),(187647121205930,6,[2,3,1,5],false),(361700864190383365,4,[4,5,1,3],false),(12297829379609722880,5,[1,2,3,4],false),(4294967295,6,[0,2,4,1,3],false),(65535,4,[0,2,3,1],false),(71777214277877760,4,[2,0,1],false),(18446462598732840960,5,[2,1,0,3],false),(3435973836,4,[0,4,2,3],false),(5787213827046133840,4,[5,3,4,1],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,3,0)]),(1,[(0,0,1),(1,4,2)]),(0,[(0,1,2)]),(2,[]),(3,[]),(4,[(0,1,2),(3,3,0)]),(5,[(0,0,2)]),(6,[(0,0,1)]),(7,[]),(8,[]),(9,[]),(10,[(1,0,1)]),(10,[(0,0,1)]),(11,[]),(12,[(0,0,1)]),(10,[(3,0,1)]),(6,[(2,0,1),(2,5,2)]),(13,[(0,0,4)]),(14,[(0,0,1),(0,1,3)]),(15,[(0,0,1),(0,1,3)]),(1,[(0,0,1)]),(12,[(0,0,1),(1,5,3)]),(12,[(0,0,1),(0,2,4)]),(13,[(0,0,4),(0,2,3)]),(16,[(0,0,2),(0,0,3)]),(17,[(0,0,1),(0,0,3)]),(12,[(3,2,4),(0,0,1)]),(13,[(3,2,3),(0,0,4)]),(12,[(0,0,1),(3,0,3)]),(10,[(2,0,1)]),(6,[(0,0,1),(1,5,2)]),(13,[(0,1,4),(0,0,4)]),(18,[(0,0,3)]),(13,[(3,0,4)]),(10,[(0,0,1),(1,4,2)]),(14,[(3,1,3),(0,0,1)]),(15,[(3,1,3),(0,0,1)]),(18,[(3,0,3)]),(17,[(3,0,3),(0,0,1)]),(13,[]),(12,[]),(19,[(0,0,2),(3,4,3)]),(20,[(0,0,1),(1,4,2)]),(19,[(0,0,2)]),(13,[(0,2,3),(0,1,4)]),(13,[(3,2,3),(0,1,4)]),(21,[(0,0,2)]),(6,[(2,0,1)]),(17,[(2,0,2),(0,0,1)]),(22,[(1,1,2),(2,4,0)]),(20,[(0,0,1)]),(0,[(1,1,2),(2,3,0)]),(10,[(1,0,1),(2,4,2)]),(1,[(1,0,1),(2,4,2)]),(6,[(3,3,4),(0,0,1)]),(22,[(1,1,2),(0,4,0)]),(9,[(1,0,1)]),(0,[(1,1,2)]),(6,[(0,3,4),(2,0,1)]),(1,[(1,0,1)]),(6,[(3,3,4),(2,0,1)]),(9,[(2,0,1)]),(0,[(2,1,2)]),(5,[(2,1,2),(3,4,0)]),(23,[(1,0,2)]),(12,[(2,0,3),(3,5,1)]),(14,[(0,0,1)]),(14,[]),(24,[]),(17,[(0,0,2),(0,4,3)]),(6,[(2,1,2)]),(25,[(3,0,2)]),(6,[(3,2,4)]),(23,[(0,0,2),(1,4,3)]),(26,[(0,1,3)]),(17,[(0,0,3),(0,0,2)]),(10,[(0,0,1),(3,4,2)]),(17,[(3,0,3),(1,4,2)]),(1,[(0,0,1),(3,4,2)]),(5,[(0,1,2),(3,4,3)]),(27,[]),(13,[(0,1,4),(3,0,4)]),(18,[]),(0,[(0,1,2),(3,3,0)]),(25,[]),(14,[(0,2,3),(3,4,0)]),(26,[(3,0,1)]),(13,[(0,1,4),(1,5,3)]),(21,[(3,1,2)]),(28,[(0,0,1)]),(21,[(2,0,2)]),(29,[]),(12,[(0,0,1),(3,5,3)]),(9,[(0,0,1)]),(13,[(0,0,4),(1,5,1)]),(12,[(0,0,1),(1,0,3)]),(10,[]),(13,[(0,0,4),(3,1,4)]),(13,[(3,1,4),(3,0,4)]),(12,[(0,1,3)]),(13,[(0,1,4)]),(14,[(3,2,3),(0,0,1)]),(17,[(3,2,3),(0,0,1)]),(12,[(2,1,3),(0,1,3)]),(14,[(0,0,1),(0,2,3)]),(6,[(0,0,1),(1,2,4)]),(14,[(2,1,2),(0,0,1)]),(13,[(2,0,1),(0,1,4)]),(12,[(1,1,3),(2,5,0)]),(13,[(1,1,4),(0,5,0)]),(13,[(3,1,4),(0,0,1)]),(13,[(2,1,4),(3,5,0)]),(1,[(2,0,1)]),(12,[(0,0,3),(3,0,1)]),(13,[(0,0,1),(3,5,4)]),(12,[(2,0,3),(1,0,1)]),(12,[(1,0,1)]),(13,[(2,0,1),(3,5,4)]),(26,[]),(14,[(0,1,3),(1,4,2)]),(17,[(0,0,3),(1,4,2)]),(26,[(0,2,4)]),(26,[(3,2,4)]),(13,[(3,0,1),(0,0,4)]),(6,[(3,0,2)]),(13,[(0,0,4),(0,0,1)]),(21,[]),(6,[(2,0,2)]),(14,[(2,1,2),(0,4,3)]),(6,[(0,0,2)]),(13,[(1,0,1),(0,5,4)]),(14,[(1,1,2),(0,4,3)]),(17,[(1,0,2),(0,4,3)]),(22,[(0,0,2)]),(14,[(0,1,3),(0,2,3)]),(30,[]),(6,[(1,0,2)]),(14,[(2,1,2),(3,4,3)]),(17,[(2,0,2),(3,4,3)]),(15,[(0,0,1),(0,2,3)]),(5,[(0,1,2)]),(13,[(3,1,4)]),(31,[]),(5,[]),(13,[(2,1,4)]),(6,[(2,1,2),(3,5,0)]),(13,[(2,0,4)]),(16,[(0,1,3),(3,5,2)]),(6,[(2,0,2),(1,2,4)]),(13,[(1,0,4),(2,5,1)]),(17,[(0,2,3),(3,4,0)]),(22,[(0,1,2)]),(12,[(0,1,3),(3,5,4)]),(17,[(2,0,1),(0,2,3)]),(14,[(3,0,1),(0,2,3)]),(6,[(2,0,1),(1,2,4)]),(22,[(2,0,1)]),(17,[(2,0,2),(0,2,3)]),(14,[(2,1,2),(0,2,3)]),(5,[(1,1,2),(0,4,0)]),(17,[(0,0,1),(0,0,2)]),(13,[(2,0,1),(1,5,4)]),(5,[(2,0,1)]),(17,[(2,0,3),(0,0,1)]),(13,[(1,1,4)]),(17,[(0,0,1),(1,2,3)]),(14,[(0,0,1),(1,2,3)]),(14,[(2,2,3),(0,0,1)]),(13,[(0,0,1)]),(13,[(2,0,1)]),(14,[(0,1,2),(0,4,3)]),(12,[(0,0,1),(0,5,3)]),(12,[(0,0,3),(3,5,1)]),(12,[(0,1,3),(3,5,0)]),(6,[]),(17,[(2,0,2),(0,4,3)]),(12,[(2,1,3),(3,5,0)]),(14,[(0,1,3),(3,4,2)]),(12,[(0,0,1),(0,1,3)]),(15,[(0,1,3),(0,2,3)]),(12,[(2,1,3),(0,0,1)]),(14,[(3,2,3),(0,1,3)]),(12,[(0,0,1),(0,0,3)]),(14,[(0,1,2),(0,1,3)]),(17,[(3,0,2),(0,0,3)]),(12,[(1,0,1),(0,5,3)]),(17,[(1,0,3),(0,4,2)]),(12,[(3,0,1),(3,5,3)]),(17,[(3,0,3),(3,4,2)]),(12,[(3,0,1),(0,1,3)]),(14,[(3,1,3),(0,2,3)]),(15,[(3,1,3),(0,2,3)]),(17,[(3,2,3)]),(17,[(3,0,3),(0,0,2)]),(12,[(2,0,1),(3,5,3)]),(14,[(2,1,3),(3,4,2)]),(15,[(0,2,3),(3,4,0)]),(12,[(0,1,3),(1,5,0)]),(14,[(0,2,3),(1,4,1)]),(15,[(0,2,3),(1,4,1)]),(14,[(0,2,3),(3,4,1)]),(15,[(0,2,3),(3,4,1)]),(22,[]),(16,[(0,1,3)]),(14,[(0,2,3)]),(17,[(1,0,3)]),(6,[(1,2,4)]),(12,[(0,1,3),(0,0,3)]),(12,[(0,0,3),(2,1,3)]),(14,[(0,2,3),(0,1,2)]),(13,[(1,0,1)]),(17,[(1,0,2)]),(15,[(2,1,2),(0,2,3)]),(12,[(2,0,3),(0,1,3)]),(13,[(3,0,1)]),(12,[(1,1,3),(0,5,0)]),(14,[(1,2,3),(0,4,1)]),(14,[(3,2,3),(3,4,1)]),(14,[(3,2,3),(0,1,2)]),(12,[(3,1,3),(3,5,0)]),(14,[(2,2,3),(3,4,1)]),(12,[(3,1,3)]),(12,[(0,0,3),(1,5,1)]),(14,[(0,1,2),(1,4,3)]),(14,[(0,1,2),(3,4,3)]),(15,[(2,1,2),(3,4,3)]),(13,[(3,0,1),(3,5,4)]),(12,[(3,0,3),(3,5,1)]),(1,[]),(14,[(0,1,3)]),(17,[]),(12,[(2,0,1)]),(17,[(2,0,3)]),(14,[(2,1,3)]),(12,[(2,1,3)]),(15,[(0,2,3)]),(12,[(1,1,3)]),(17,[(1,2,3)]),(14,[(1,2,3)]),(14,[(3,2,3)]),(16,[(2,1,3)]),(17,[(2,2,3)]),(14,[(2,2,3)]),(12,[(0,0,3)]),(17,[(0,0,2)]),(12,[(2,0,3)]),(14,[(0,1,2)]),(14,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,10,11,14,22,25,26,28,29,31,35,42,43,45,50,51,53,56,57,58,60,61],[2,3,7,8,9,12,13,15,16,17,18,20,21,23,32,40,41,44,46,47,48,49,52,54,55,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,1024,2048,16384,4194304,33554432,67108864,268435456,536870912,2147483648,34359738368,4398046511104,8796093022208,35184372088832,1125899906842624,2251799813685248,9007199254740992,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [4,8,128,256,512,4096,8192,32768,65536,131072,262144,1048576,2097152,8388608,4294967296,1099511627776,2199023255552,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,4503599627370496,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 248 248 134217727 22 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,134217729]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,8,7,12,3,9,126,118,15,20,96,93,174,18,39,67],[19,40,17,84,24,56,66,135,46,13,91,61,31,129,29,11],[76,104,101,50,21,97,103,92,100,99,14,74,28,65,1,33],[141,86,59,113,106,112,0,124,127,34,170,139,117,6,68,167],[183,32,48,166,107,108,109,224,95,144,168,171,80,164,172,173],[228,248,87,160,216,22,26,146,158,169,200,256,257,136,25,270],[70,81,85,110,114,249,252,253,254,255,30,271,102,137,250,251],[259,262,263,269,285,286,295,297,300,301,83,177,258,288,176,264],[274,275,276,38,280,47,287,111,341,116,203,208,2,23,27,265],[266,267,36,54,307,308,98,316,317,147,218,260,261,268,272,278],[279,281,282,283,284,49,289,290,294,296,89,339,347,125,130,165],[185,217,220,221,231,277,53,291,292,293,298,299,82,302,309,311],[94,312,318,324,330,331,345,349,361,134,140,273,52,62,303,305],[306,310,314,315,323,340,119,352,354,367,373,374,131,380,157,192],[204,212,232,16,37,43,55,304,313,319,320,321,325,328,334,335],[336,337,338,343,346,120,348,350,351,358,363,364,365,379,382,133],[387,389,390,151,159,456,163,184,194,207,214]]
def stop_d_4 : List (List Nat) := [[w338,w339,w340,w23,w341],[w338,w4,w340,w342,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [189]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w343,w14,w4,w17,w23,w344],[w19,w4,w340,w345,w17,w23],[w346,w19,w4,w340,w17,w23],[w19,w347,w348,w17,w23,w341],[w349,w14,w19,w347,w17,w341],[w350,w14,w4,w17,w23,w341],[w351,w352,w4,w17,w23,w344],[w350,w14,w4,w17,w23,w344],[w14,w352,w4,w128,w17,w344],[w149,w14,w352,w4,w17,w344],[w14,w19,w4,w17,w353,w341],[w351,w19,w4,w128,w17,w341],[w149,w351,w19,w4,w17,w341],[w354,w215,w355,w17,w23,w341],[w356,w19,w340,w17,w23,w341],[w19,w4,w340,w357,w23,w341],[w338,w19,w4,w340,w23,w341],[w19,w4,w340,w17,w358,w341],[w359,w19,w4,w340,w17,w341],[w19,w44,w340,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 2 [48445]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w19,w4,w340,w128,w17,w341],[w149,w19,w4,w340,w17,w341],[w360,w19,w4,w357,w23,w341],[w14,w19,w4,w357,w358,w341],[w360,w338,w19,w4,w23,w341],[w14,w19,w4,w17,w361,w341],[w26,w338,w4,w340,w23,w341],[w26,w359,w4,w340,w17,w341],[w26,w360,w338,w4,w23,w341],[w362,w4,w340,w17,w23,w341],[w338,w4,w340,w363,w23,w341],[w338,w362,w4,w340,w23,w341],[w338,w4,w340,w2,w23,w364],[w346,w338,w4,w340,w2,w23],[w346,w359,w4,w340,w2,w17],[w4,w340,w2,w17,w361,w341],[w4,w365,w340,w2,w17,w341],[w4,w340,w366,w17,w23,w341],[w367,w368,w2,w17,w23,w341],[w215,w14,w369,w128,w17,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 7 [16114711118358863805,1024]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w343,w14,w347,w17,w23,w341],[w350,w3,w4,w2,w128,w17],[w149,w350,w3,w4,w2,w17],[w338,w370,w19,w4,w23,w341],[w19,w4,w371,w345,w17,w23],[w3,w19,w4,w345,w17,w361],[w372,w338,w4,w2,w23,w341],[w372,w359,w4,w2,w17,w341],[w373,w374,w4,w2,w17,w341],[w375,w374,w3,w4,w17,w341],[w376,w375,w4,w17,w23,w341],[w377,w375,w4,w17,w23,w341],[w375,w4,w378,w128,w17,w341],[w149,w375,w4,w378,w17,w341],[w4,w378,w2,w17,w361,w341],[w4,w365,w378,w2,w17,w341],[w346,w373,w4,w2,w17,w361],[w346,w373,w4,w365,w2,w17],[w375,w3,w4,w379,w357,w23],[w368,w380,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 2 [1343091039]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w381,w4,w342,w382,w17,w23],[w383,w347,w4,w2,w384,w341],[w383,w4,w2,w17,w385,w341],[w383,w4,w386,w2,w17,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 2 [134973]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 64 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w14,w387,w4,w2,w17,w23,w344],[w14,w4,w345,w17,w23,w344],[w356,w354,w14,w4,w2,w17,w23],[w19,w4,w340,w2,w17,w23,w341],[w14,w19,w387,w4,w345,w17,w23],[w346,w14,w19,w387,w4,w17,w23],[w356,w14,w19,w4,w345,w17,w23],[w356,w346,w14,w19,w4,w17,w23],[w343,w14,w19,w4,w17,w23,w341],[w343,w14,w19,w17,w23,w341],[w14,w19,w347,w4,w17,w23,w341],[w14,w19,w347,w17,w23,w341],[w354,w14,w19,w4,w17,w23,w341],[w14,w352,w4,w17,w23,w341,w344],[w14,w352,w4,w17,w23,w344],[w14,w352,w19,w4,w128,w17,w341],[w149,w14,w352,w19,w4,w17,w341],[w14,w19,w7,w17,w23,w341,w344],[w215,w14,w19,w17,w23,w341,w344],[w381,w19,w4,w17,w23,w341,w344]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 97 [14199856355666366994,3745358803435205828,2314906554731727407,13308005030500065776,4859777261447943,1232912745921444113,215661707146501423,12876160230997750063,18095229325575926457,2155952167938799669,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w351,w19,w4,w17,w23,w341,w344],[w354,w14,w4,w17,w23,w341,w344],[w14,w19,w387,w4,w17,w23,w344],[w356,w14,w19,w4,w17,w23,w344],[w14,w19,w4,w128,w17,w341,w344],[w149,w14,w19,w4,w17,w341,w344],[w388,w354,w14,w4,w17,w23,w341],[w388,w14,w19,w4,w128,w17,w341],[w388,w149,w14,w19,w4,w17,w341],[w354,w14,w19,w7,w17,w23,w341],[w354,w215,w14,w19,w17,w23,w341],[w354,w14,w19,w387,w4,w17,w23],[w356,w354,w14,w19,w4,w17,w23],[w354,w14,w19,w4,w128,w17,w341],[w149,w354,w14,w19,w4,w17,w341],[w19,w387,w4,w340,w17,w23,w341],[w19,w4,w340,w17,w23,w341],[w356,w14,w19,w387,w17,w23,w341],[w14,w19,w387,w4,w357,w23,w341],[w338,w14,w19,w387,w4,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 61 [17464713137891389307,17325125608131276627,13240216954385215250,7202314331874590391,16957728661949595515,18387983139855556382,7201400881434860643,11183264978813777727,391567045711]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w14,w19,w387,w4,w17,w358,w341],[w359,w14,w19,w387,w4,w17,w341],[w14,w19,w44,w387,w17,w23,w341],[w14,w19,w387,w4,w128,w17,w341],[w149,w14,w19,w387,w4,w17,w341],[w356,w14,w19,w4,w128,w17,w341],[w356,w149,w14,w19,w4,w17,w341],[w26,w387,w4,w340,w17,w23,w341],[w26,w4,w340,w17,w23,w341],[w356,w26,w14,w387,w17,w23,w341],[w26,w338,w14,w387,w4,w23,w341],[w26,w359,w14,w387,w4,w17,w341],[w356,w4,w340,w2,w17,w23,w341],[w375,w4,w340,w2,w17,w23,w341],[w4,w340,w2,w357,w23,w341],[w338,w4,w340,w2,w17,w23,w341],[w338,w4,w340,w2,w23,w341],[w4,w340,w2,w17,w358,w341],[w359,w4,w340,w2,w17,w23,w341],[w359,w4,w340,w2,w17,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 104 [17489081198006301791,17993674206507044693,13380951640454098709,12925194533988144626,4419437324496188089,278051023175464527,10907491858079765747,13132344747783550543,4904118126525724339,15840246045887635181,5711967149009880827,8017613642159920373,13636122609253697014,2368722934056205629,130791496152138]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w346,w387,w4,w340,w2,w17,w23],[w387,w4,w340,w2,w128,w17,w341],[w149,w387,w4,w340,w2,w17,w341],[w44,w4,w340,w2,w17,w23,w341],[w47,w4,w340,w2,w17,w23,w341],[w4,w340,w345,w2,w17,w23],[w346,w4,w340,w2,w17,w23,w341],[w346,w4,w340,w2,w17,w23],[w4,w340,w2,w128,w17,w23,w341],[w4,w340,w2,w128,w17,w341],[w149,w4,w340,w2,w17,w341],[w389,w4,w340,w2,w17,w23,w341],[w390,w4,w340,w2,w17,w23,w341],[w375,w338,w14,w4,w2,w23,w341],[w375,w359,w14,w4,w2,w17,w341],[w391,w387,w2,w17,w23,w341],[w368,w14,w2,w17,w23,w341],[w14,w387,w4,w392,w2,w17,w23],[w346,w338,w14,w387,w4,w2,w23],[w346,w359,w14,w387,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 100 [6865578466461277876,17571198282690823922,16979410443288046901,4678875060270707726,5671118046193991659,2279383106665475901,16123464991366699994,15263785299286940704,18095249464872917982,4412914167416151985,6987652440264359915,15842293627563039407,17520370186789954549,30324224870]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w391,w4,w345,w2,w17,w23,w341],[w391,w4,w2,w128,w17,w341],[w149,w391,w4,w2,w17,w341],[w393,w14,w4,w342,w17,w23,w341],[w14,w4,w342,w128,w17,w341],[w149,w14,w4,w342,w17,w341],[w356,w14,w4,w394,w2,w17,w23],[w395,w14,w369,w4,w17,w23,w341],[w14,w369,w4,w128,w17,w341],[w149,w14,w369,w4,w17,w341],[w389,w14,w369,w4,w17,w23,w341],[w346,w343,w14,w4,w17,w23,w341],[w388,w343,w14,w4,w17,w23,w341],[w14,w347,w4,w345,w17,w23,w341],[w347,w4,w348,w2,w17,w23,w341],[w14,w352,w347,w4,w17,w23,w341],[w349,w14,w347,w4,w2,w17,w341],[w343,w3,w4,w2,w17,w23,w344],[w375,w3,w19,w4,w128,w17,w341],[w149,w375,w3,w19,w4,w17,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 130 [14468411781056983019,13313097400805690872,13254355092898443757,9654345254643068891,16117066654549914015,11749322016648182064,10102340533701348492,14400595019119168588,2283885438942688452,2511748496646934011,5732134521372537868,17564930430858741963,4340360136344112169,9654345075358483103,902400388114624735,7057790445261171185,4674523018755723008,16121519905071514608,2735408677222674496,78864203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w350,w3,w4,w2,w17,w23,w341],[w350,w3,w4,w2,w17,w23,w344],[w350,w3,w4,w2,w17,w23],[w3,w352,w4,w2,w128,w17,w344],[w149,w3,w352,w4,w2,w17,w344],[w3,w19,w4,w2,w17,w353,w341],[w396,w3,w19,w4,w17,w23,w341],[w396,w3,w19,w4,w17,w23,w344],[w3,w19,w4,w345,w128,w17,w344],[w149,w3,w19,w4,w345,w17,w344],[w373,w387,w4,w2,w17,w23,w344],[w338,w3,w387,w4,w2,w23,w344],[w359,w3,w387,w4,w2,w17,w344],[w354,w3,w347,w4,w2,w17,w23],[w349,w3,w19,w347,w2,w17,w341],[w3,w19,w4,w397,w128,w17,w341],[w149,w3,w19,w4,w397,w17,w341],[w354,w350,w3,w4,w2,w17,w23],[w388,w354,w3,w4,w2,w128,w17],[w388,w149,w354,w3,w4,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 36 [17371245655266126651,7999233444904243504,17672370219029304059,8362609665782255381,3426193959498812916,3500531300742587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w354,w3,w19,w4,w345,w128,w17],[w149,w354,w3,w19,w4,w345,w17],[w356,w354,w12,w4,w2,w17,w23],[w356,w354,w3,w4,w2,w128,w17],[w356,w149,w354,w3,w4,w2,w17],[w373,w19,w4,w398,w17,w23,w341],[w373,w19,w4,w2,w357,w23,w341],[w373,w338,w19,w4,w2,w23,w341],[w373,w359,w19,w4,w2,w17,w341],[w19,w4,w399,w398,w17,w23,w341],[w338,w3,w19,w4,w398,w23,w341],[w359,w3,w19,w4,w398,w17,w341],[w375,w3,w19,w4,w357,w23,w341],[w375,w338,w3,w19,w4,w23,w341],[w375,w3,w19,w4,w17,w358,w341],[w375,w359,w3,w19,w4,w17,w341],[w12,w19,w387,w4,w345,w17,w23],[w3,w19,w44,w387,w345,w17,w23],[w3,w19,w387,w4,w345,w128,w17],[w149,w3,w19,w387,w4,w345,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 37 [1096328353428993971,6987406151741657542,2374605603020746636,3677382437823188811,1004688913907368287,54026164]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w356,w12,w19,w4,w345,w17,w23],[w356,w3,w19,w4,w345,w128,w17],[w356,w149,w3,w19,w4,w345,w17],[w3,w19,w345,w400,w128,w17,w341],[w149,w3,w19,w345,w400,w17,w341],[w343,w3,w19,w345,w128,w17,w341],[w149,w343,w3,w19,w345,w17,w341],[w373,w387,w4,w2,w17,w23,w401],[w338,w3,w387,w4,w2,w23,w401],[w359,w3,w387,w4,w2,w17,w401],[w372,w387,w4,w2,w17,w23,w341],[w26,w373,w375,w4,w17,w23,w341],[w26,w373,w338,w4,w2,w23,w341],[w26,w373,w359,w4,w2,w17,w341],[w26,w375,w4,w399,w17,w23,w341],[w26,w375,w338,w3,w4,w23,w341],[w26,w375,w359,w3,w4,w17,w341],[w26,w360,w375,w4,w17,w23,w341],[w26,w402,w375,w4,w17,w23,w341],[w26,w22,w3,w387,w345,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 39 [6666679563059919023,8024312573729181171,5579763242766700029,1131519850376544479,8427594564735330038,3408390386439879743,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w3,w347,w2,w403,w17,w23,w341],[w16,w349,w3,w347,w2,w17,w341],[w4,w378,w398,w17,w23,w341],[w375,w4,w378,w17,w23,w341],[w4,w378,w2,w357,w23,w341],[w338,w4,w378,w2,w17,w23,w341],[w338,w4,w378,w2,w23,w341],[w359,w4,w378,w2,w17,w341],[w387,w4,w378,w2,w17,w23,w404],[w346,w387,w4,w378,w2,w17,w23],[w387,w4,w378,w2,w128,w17,w341],[w149,w387,w4,w378,w2,w17,w341],[w373,w375,w4,w2,w128,w17,w341],[w149,w373,w375,w4,w2,w17,w341],[w346,w373,w4,w2,w357,w23],[w346,w373,w4,w392,w2,w17,w23],[w346,w373,w387,w4,w2,w128,w17],[w346,w149,w373,w387,w4,w2,w17],[w360,w375,w4,w2,w357,w23,w341],[w360,w375,w338,w4,w2,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 67 [18248323161221127236,4548901220636181731,1108166154799825391,17711002631130519222,4179128644011200467,6693463723961152015,3412835688857861951,2187699264956610039,14330126104803461876,29412613957]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w360,w375,w4,w2,w17,w358,w341],[w360,w375,w359,w4,w2,w17,w341],[w375,w3,w4,w392,w2,w17,w23],[w402,w375,w4,w2,w357,w23,w341],[w405,w375,w3,w4,w2,w357,w23],[w360,w4,w406,w2,w17,w23,w341],[w360,w375,w4,w2,w128,w17,w341],[w149,w360,w375,w4,w2,w17,w341],[w4,w371,w2,w357,w23,w341],[w346,w373,w3,w4,w2,w357,w23],[w407,w368,w2,w17,w23,w341],[w408,w368,w3,w2,w17,w23,w341],[w409,w368,w3,w2,w17,w23,w341],[w410,w411,w4,w2,w17,w23,w341],[w346,w338,w3,w4,w392,w2,w23],[w346,w359,w3,w4,w392,w2,w17],[w3,w347,w4,w392,w2,w17,w23],[w12,w387,w4,w392,w2,w17,w23],[w3,w387,w4,w392,w2,w128,w17],[w149,w3,w387,w4,w392,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 34 [17788888978941766973,4585226543279271769,5125065568683292109,9587593369647128156,1888460803166431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w412,w381,w4,w342,w17,w23,w341],[w393,w381,w4,w2,w17,w23,w341],[w42,w381,w4,w342,w17,w23,w341],[w381,w4,w342,w2,w128,w17,w341],[w149,w381,w4,w342,w2,w17,w341],[w393,w381,w4,w342,w17,w23,w341],[w381,w4,w342,w128,w17,w341],[w149,w381,w4,w342,w17,w341],[w343,w3,w347,w2,w17,w23,w341],[w383,w347,w4,w345,w17,w23,w341],[w349,w3,w347,w4,w345,w17,w341],[w413,w414,w3,w4,w17,w23,w341],[w414,w3,w415,w4,w17,w23,w341],[w346,w383,w349,w4,w2,w17,w341],[w347,w4,w378,w2,w17,w23,w341],[w383,w416,w4,w2,w17,w23,w341],[w383,w417,w4,w2,w17,w23,w341],[w383,w347,w4,w2,w17,w418,w341],[w383,w349,w347,w4,w2,w17,w341],[w412,w383,w347,w4,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 74 [11893443044321632139,13416469176804943349,3521729144278480637,16121478671116909308,17464949449553398320,14947407424273484954,3521739032516160952,5709398321066358268,7722848698643756370,6985663482881319153,17730457469757420533,141469736760]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w383,w347,w4,w2,w128,w17,w341],[w149,w383,w347,w4,w2,w17,w341],[w412,w349,w3,w347,w4,w17,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 64) (nx := stop_x_5) (decHints stop_P 8 [10330399883427183135,186589428]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 223 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w14,w352,w4,w2,w17,w23,w341],[w14,w19,w4,w2,w17,w23,w341,w344],[w14,w4,w2,w17,w23,w341,w344],[w388,w14,w4,w2,w17,w23,w341],[w354,w14,w19,w4,w2,w17,w23,w341],[w354,w14,w4,w2,w17,w23,w341],[w14,w19,w387,w4,w2,w17,w23,w341],[w356,w14,w19,w4,w2,w17,w23,w341],[w14,w19,w4,w345,w17,w23,w341],[w346,w14,w19,w4,w17,w23,w341],[w14,w352,w19,w4,w17,w23,w341],[w14,w19,w4,w17,w23,w341,w344],[w388,w14,w19,w4,w17,w23,w341],[w354,w14,w19,w4,w17,w23,w341],[w14,w19,w387,w4,w17,w23,w341],[w356,w14,w19,w4,w17,w23,w341],[w26,w14,w387,w4,w17,w23,w341],[w356,w26,w14,w4,w17,w23,w341],[w14,w4,w2,w17,w23,w341,w419],[w14,w4,w420,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 656 [16243141436897323835,13524619441311781250,2072037750251172123,1233277332222970635,4295479677043190732,13967101962105369999,11742311403327978169,13025758880064678577,1996708398988245435,13479567338994316209,1855865383309521307,13912182378358904849,153187386576318736,13518569934518485186,1066302053124127579,14128004494708175884,5052758412807631811,3389903385499734017,3743916261977998075,8934151130081907448,1239071681465553404,1364875396735148789,12766325824180695794,14972132550590706354,5697653729401051071,3110600521651278833,14047871898157645915,8934050703362141743,3103807179176527793,16334857882134231473,1238684540904102672,11260396818579845487,17849559156457234332,1926047308019760080,9507221425860374895,717038949448807471,3124138438956915499,1509006574368881425,12876549083278521663,5716458884552563733,9509264701221729526,6569515572193796252,18050371008360819499,17403018626097482822,14012658249710792532,12810411553735165873,17441035085965697479,11215074345883103042,3108879790644088590,2505956486454931214,14392800480890974761,12876516947903625930,2460569252050155961,17964581778684035756,7129406498457920147,13029442252253626544,16955316975963190270,17866592450908152562,9581699521594920435,13029063269300826594,9581464843957100222,2198472810432057241,9621978177319861087,2318828051436092177,13527049356880908560,17560698418152322489,811162178954523856,13524591232776536593,1307657681703254457,817]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w387,w4,w340,w2,w17,w23,w341],[w4,w340,w2,w17,w23,w341],[w356,w14,w387,w4,w2,w17,w23,w341],[w356,w14,w387,w2,w17,w23,w341],[w375,w14,w387,w4,w2,w17,w23,w341],[w375,w14,w4,w2,w17,w23,w341],[w14,w387,w4,w2,w357,w23,w341],[w14,w387,w2,w17,w23,w341,w364],[w14,w387,w4,w345,w2,w17,w23],[w346,w14,w387,w4,w2,w17,w23,w341],[w346,w14,w387,w4,w2,w17,w23],[w391,w4,w2,w17,w23,w341],[w14,w4,w345,w2,w17,w23,w341,w364],[w14,w4,w342,w2,w17,w23,w341],[w14,w4,w342,w17,w23,w341],[w356,w14,w4,w397,w2,w17,w23,w341],[w14,w4,w397,w2,w17,w23,w341],[w356,w421,w14,w2,w17,w23,w341],[w356,w14,w4,w345,w2,w17,w23,w341],[w356,w14,w4,w345,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 566 [18356307297176441844,17554836538778272995,17698939641073059018,12968237468938612629,17590020852398968623,17424073690423988133,18388169785372929859,15264546260839771976,17001929994377949939,5674217447005023083,12808746129666293227,12960994546885246686,18354595627662159694,15343052494148034501,17455383655914269438,10660605222869052627,6143512089724070975,14825204844014622140,17513111246653755073,7726834543375546635,13479567254655252145,2306506821023281563,2951058641854182113,2177565474895109956,3405966430438406964,10812566165881369331,2675882502196704324,12837668123173603743,4966148429441031613,801640906556185628,3396912901349654528,8786737496995872955,2020785209332281361,6911630431792073756,796733607792052730,10827180299923424389,12817863615058493919,16960194121848037630,14854537737963003573,18356037326320052639,13108619513459370935,11023545093978978510,1981396424529927131,7726808858893189823,2315031563843234619,6610082605714619246,12802355716112259520,7732158037874551578,15109842058989234962,14852908964417473559,1520177617298199745,2159428520091028651,9031278887247236308,1255162252895619088,1995547337656698881,9806614586011139003,13425042670898155301,13036772310619176381,14610574427133000688,209515045701845754]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w356,w346,w14,w4,w2,w17,w23],[w14,w369,w4,w2,w17,w23,w341],[w14,w369,w4,w17,w23,w341],[w346,w421,w14,w4,w2,w17,w23,w341],[w14,w4,w345,w2,w400,w17,w23,w341],[w343,w14,w4,w345,w2,w17,w23,w341],[w343,w14,w4,w2,w17,w23,w341],[w346,w14,w4,w345,w17,w23,w341],[w346,w14,w4,w422,w2,w17,w23,w341],[w346,w14,w347,w4,w2,w17,w23,w341],[w14,w347,w4,w2,w17,w23,w341],[w343,w3,w19,w4,w2,w17,w23,w341],[w343,w3,w19,w2,w17,w23,w341],[w375,w3,w19,w4,w17,w23,w341],[w3,w352,w4,w2,w17,w23,w341,w344],[w3,w352,w4,w2,w17,w23,w344],[w3,w352,w19,w4,w2,w128,w17,w341],[w149,w3,w352,w19,w4,w2,w17,w341],[w423,w19,w4,w2,w17,w23,w341,w344],[w354,w3,w4,w2,w17,w23,w341,w344]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 409 [5766871824402087938,3424289679551015987,1230163551171872910,13482565191881327136,1207314537032801211,4326851763313361164,14191654325296243260,1448120229448061889,15081413017451241508,13802616020092947482,8931698249794507717,15063151019322692668,5208021533987352,13744620715770122520,11221580523097420051,153223249190960027,9530040325627676975,12685882660216668040,23652637782049075,2308940681548215210,1121415235370831633,17749213807849308343,1013589963881528292,13479274441049313547,2157483402850966427,4544500497890630533,1158323118802276533,265854797938175760,9314817400779112577,1169530156423295368,11237625733585178625,17636449562249511295,17501284727955357113,17645588160560697699,2290640882495176648,7052527033208743418,16130751881532781233,5707744214049290608,1007855426258598020,17514293552619032487,14160425650987523888,1888476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w19,w387,w4,w2,w17,w23,w344],[w356,w3,w19,w4,w2,w17,w23,w344],[w3,w19,w4,w345,w17,w23,w341,w344],[w3,w19,w4,w345,w17,w23,w344],[w412,w3,w19,w4,w17,w23,w341,w344],[w3,w19,w4,w342,w17,w23,w341,w344],[w3,w387,w4,w2,w17,w23,w344],[w3,w4,w345,w2,w17,w23,w344],[w3,w19,w347,w4,w2,w17,w23,w341],[w3,w19,w347,w2,w17,w23,w341],[w3,w19,w4,w397,w17,w23,w341],[w388,w354,w3,w4,w2,w17,w23,w341],[w388,w354,w3,w4,w2,w17,w23],[w388,w412,w3,w19,w4,w17,w23,w341],[w388,w3,w19,w4,w2,w128,w17,w341],[w388,w149,w3,w19,w4,w2,w17,w341],[w354,w3,w19,w387,w4,w2,w17,w23],[w356,w354,w3,w19,w4,w2,w17,w23],[w354,w3,w19,w4,w345,w17,w23],[w356,w354,w3,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 240 [4539928733889446959,15704282047133678272,1228657079679651601,2158457732730843392,2141195481232913238,129778737823151373,13962879079678918539,16139623560666764641,1614015321338665057,770600356853949169,3696413691488899344,1213990584022170620,4544467314414410539,1247797268741554453,3678062528343113739,1247779924949957499,10069781584384360720,2129952755919426895,17347197167045041950,9678002073189430576,14930530206147969247,1544488856711820528,1383132923549394238,13939167543348551948,3743021996570657906,320282476338639327]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w346,w354,w3,w4,w2,w17,w23],[w373,w19,w387,w4,w2,w17,w23,w341],[w3,w387,w424,w4,w2,w17,w23,w341],[w356,w3,w19,w387,w2,w17,w23,w341],[w3,w19,w387,w4,w398,w17,w23,w341],[w375,w3,w19,w387,w4,w17,w23,w341],[w3,w19,w387,w4,w2,w357,w23,w341],[w3,w19,w387,w4,w345,w2,w17,w23],[w3,w19,w387,w4,w345,w17,w23],[w346,w3,w19,w387,w4,w2,w17,w23],[w356,w3,w19,w4,w345,w2,w17,w23],[w356,w3,w19,w4,w345,w17,w23],[w356,w346,w3,w19,w4,w2,w17,w23],[w3,w4,w345,w342,w17,w23,w341],[w3,w19,w345,w400,w17,w23,w341],[w343,w3,w19,w345,w17,w23,w341],[w3,w19,w4,w425,w17,w23,w341],[w3,w387,w4,w2,w17,w23,w401],[w356,w3,w4,w2,w426,w17,w23],[w3,w387,w347,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 316 [13912518512319459697,17002306299260552131,17830277637857081844,9311184193041063712,796334800028375795,11499693093705782256,17989380166404583887,4661560901489508908,17806656575685653167,3775005198855632079,12894037935886873263,802485167728919007,12731782593517456653,2305881220772408352,17441645451598340877,6697558393200842781,17428983337752642082,15024105260572598226,2921370248189629120,9004612295858464038,14001161479494181344,15087423862938009634,14179127220092636183,3175339832982552852,9358330620721416881,5628576024976737480,13238483395062275576,10063893700927102471,599473258759946719,18267127426878217776,4841563895340600354,12442469626024886283,5772748379919607842,792908034601460723,3250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w26,w373,w387,w4,w2,w17,w23,w341],[w356,w26,w3,w387,w2,w17,w23,w341],[w26,w375,w3,w387,w4,w17,w23,w341],[w26,w375,w3,w4,w17,w23,w341],[w26,w3,w387,w4,w345,w17,w23],[w26,w3,w4,w397,w17,w23,w341],[w356,w26,w3,w4,w345,w17,w23],[w3,w4,w345,w427,w17,w23,w341],[w3,w4,w345,w2,w17,w23,w419],[w346,w3,w4,w420,w2,w17,w23],[w343,w16,w3,w2,w17,w23,w341],[w16,w3,w347,w2,w17,w23,w341],[w387,w4,w378,w2,w17,w23,w341],[w373,w4,w2,w398,w17,w23,w341],[w373,w375,w4,w2,w17,w23,w341],[w373,w4,w2,w357,w23,w341],[w346,w373,w387,w4,w2,w17,w23],[w356,w375,w3,w4,w2,w17,w23,w341],[w360,w375,w387,w4,w2,w17,w23,w341],[w346,w375,w3,w387,w4,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 462 [17939052341693940191,6657163251343552799,4674464962516582879,18110588205313629694,3405015763062640927,16086719189458219526,12735248135884870545,15336324494132293904,807026142923529716,14630836240384831499,17839284982481881867,2175801580924055394,1766311327060244939,9358565021024045953,9456077972322668680,13501710286997433480,13596768307813466668,13263701103677693452,1239483862487208320,3461028483173544226,1765714592421497630,1373335451373526801,1573677364026511361,7718824303378096108,17396662817023968977,14740808643426236701,15482972959552698069,10334953001636012278,1805378367868444145,15479049898893774445,4187770005571116534,12186166434008620124,17031747632918912059,5485196532451233695,1108151477477340276,14147430908441862386,12820688125006427589,17706216331729374998,17709014944768073554,1090137257688903472,17604432264013567302,2253804522451192349,10511245350004006727,2253804528850116428,16572320619558805063,14660057574717217995,8283739429015406452,17374683548471489628,5148842416876248293,3420380421632575348,2159774508922458869,8548359155958437146,9458127747538718,16428787853393838347,18059961453430201453,2655467901173086749,854015848915423]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w375,w3,w4,w2,w357,w23,w341],[w360,w375,w4,w2,w17,w23,w341],[w375,w3,w347,w4,w2,w17,w23,w341],[w12,w387,w4,w2,w357,w23,w341],[w346,w3,w387,w4,w2,w357,w23],[w368,w3,w2,w17,w23,w341],[w411,w3,w4,w2,w17,w23,w341],[w3,w4,w392,w2,w17,w23,w341],[w346,w3,w387,w4,w392,w2,w17,w23],[w346,w3,w4,w392,w2,w17,w23],[w3,w387,w4,w392,w2,w17,w23],[w346,w3,w387,w347,w4,w2,w17,w23],[w428,w3,w4,w2,w17,w23,w341],[w3,w4,w394,w2,w17,w23,w341],[w412,w3,w4,w342,w17,w23,w341],[w381,w4,w342,w2,w17,w23,w341],[w381,w4,w342,w17,w23,w341],[w356,w3,w4,w394,w2,w17,w23],[w3,w4,w345,w394,w2,w17,w23],[w346,w343,w3,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 591 [11664225140224991711,12913002348343699199,14353806295921801657,16083109681575710259,7714980859361850512,17390946767911907809,1085844556873797904,1554268623765638930,3247363276613033460,7569980374639382800,8019536507499947761,15481351543165089498,15481283007457911686,17786644094107848182,1005365779574528269,16101428880040947129,14487507381548611936,11664170966737030647,8579136418106520438,3706734139132736431,8871516283807145461,13176366394804133835,10040978294957023727,2186697229142439307,7369388857305710006,16088357900604106459,13165913655502682545,11212638229378039827,801643324800457547,12949735360748082443,10526114472575174,13021232210449642674,13889316807166919285,16085828321812366275,14636125647546276529,14106173296232658699,9057265636731897715,16293599735576576182,14636135503455002097,12947729427952352434,576831289931773619,5425530556389214992,9620894060067823707,13310023346020987832,7240306961114905270,13382926444484633188,171711511330600372,10023529206224588459,6538331840003922609,9055469650437688491,12784822177941806865,11885305841420912666,17373794387088695931,2139563148240285984,17388833678730379743,16306441283568602141,1949809812489047825,18313802472055642895,1859729093543440640,13970038552796418444,6754757059433790902,6537106375143116213,13802315341158468438,7360327016963516595,13596381258030238667,5490744125142300298,9187372716934693196,112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w388,w343,w3,w4,w2,w17,w23,w341],[w3,w347,w4,w345,w2,w17,w23,w341],[w3,w347,w4,w345,w17,w23,w341],[w3,w424,w4,w345,w17,w23,w341],[w414,w3,w4,w17,w23,w341],[w346,w383,w347,w4,w2,w17,w23,w341],[w383,w347,w4,w2,w17,w23,w341],[w3,w352,w347,w4,w2,w17,w23,w341],[w412,w3,w347,w4,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 208 [15344919101022645488,14991218691350200715,13970037448678419709,917258641856273945,6967269105383288843,15088481575578940214,11530998801176895696,14685037846831270746,1133112403340083679,13372774140387833118,6123657424394657368,10778303829969709637,1004755844364083423,15064353359798591274,4998645800185689778,14970492037715300575,2098103545929528773,1798641787631362575,2158722921104954652,15122890864773423004,4237615391902331605,16109895912496534079,12957383392707523904,3841577980616267960,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 149 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w14,w19,w4,w2,w17,w23,w341],[w14,w19,w4,w17,w23,w341],[w26,w14,w4,w17,w23,w341],[w16,w14,w4,w2,w17,w23,w341],[w14,w387,w4,w2,w17,w23,w341],[w14,w4,w2,w17,w23,w341,w364],[w356,w14,w4,w2,w17,w23,w341],[w421,w14,w4,w2,w17,w23,w341],[w14,w4,w345,w2,w17,w23,w341],[w346,w14,w4,w2,w17,w23,w341],[w3,w352,w19,w4,w2,w17,w23,w341],[w3,w352,w4,w2,w17,w23,w341],[w3,w19,w4,w2,w17,w23,w341,w344],[w3,w4,w2,w17,w23,w341,w344],[w388,w3,w19,w4,w2,w17,w23,w341],[w388,w3,w4,w2,w17,w23,w341],[w354,w3,w19,w4,w2,w17,w23,w341],[w354,w3,w4,w2,w17,w23,w341],[w3,w19,w387,w4,w2,w17,w23,w341],[w356,w3,w19,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 149) (nx := stop_x_7) (decHints stop_P 1645 [7744849385463954299,2441125249281965691,12745956272394449584,11742607243583664827,6776843984934212415,3099289026133615282,193654968660701184,16334557149847891712,16696734668195084219,6048703040402227215,4550394147186864239,16175522817356213031,10724428836538295515,17479179279544804569,11791454318681780804,2788356168806401267,3148714338509107819,3148784844921774747,16313711454504231515,1808779163036860914,3315225603453426719,4195730408746125794,18285805381090253775,15871738159982722854,3683078212569383452,13962315655041064156,820205287493611329,5709354907454079152,5457156338393262517,1111469485597313371,12854396140323714480,2491172442119226608,3509185935028741362,9154539259075541259,4858420191904351994,17446696644720735939,2446899309977423649,2460005788515901941,7277221435957965371,12342108958234035426,7418179942377040765,17617802475480446706,6186622629865016448,5186372962695754316,3148617276672081237,13458397658280018525,9260596405670462195,11207692262487066352,8987878326202121179,14681987476051075675,14611325109387253898,17881331089514736730,3397898282379756101,9782355587741385716,14421921885432576124,8972733656107616199,4261018840004197461,3201979011121022178,3148617276612784827,17153980279743165115,16209828296379376880,4365096552299907268,14126856400555228172,18074005300621133808,14615372940389399616,7715706235025158472,1878864096555373489,2238080042970058521,152401004402832927,17985159897819250735,5426736367179986049,13446369372173022192,412114254388878107,12194234911229348430,4258577830230242211,16641995876854339249,12757359705257669138,13516905276186401595,2170471139136043953,17406871266826063391,1364839129981866352,17802616562531934688,7929852840604102567,11761777782721219391,13817602739470274355,7052941529139936023,12766548193429096689,12758182147125875113,18235938079553361333,1413893824980054417,5331328529773807425,13203171678263907249,17370772925796608787,8580505287991170049,12229301249068438303,5438478169515981233,2073702800196677963,15681498525929114379,12757308722038208335,4600778724847192848,18027679083480233780,13819213678187945043,3396552748979310535,9055608137356982770,17749031320389599101,12370019270608800917,11462226215929508399,2313683563967498486,13380963737564899568,16843764652939000242,13385742885997786098,13386591205576653254,15762428017120574138,461149994160945111,15759443873780247333,7326064252747766455,12332274913004709547,14221721962904577632,7616929154064498100,13246693214145379669,2238706816277767764,12877918966256525072,16256892612146965273,1004726104060135155,1608101317746602248,16072205647595896495,1635205872040407617,13279729157885748795,12775416580122843929,4895717452490824548,5859554000690000145,6152462133215987729,7386332301905893398,8891608170921223814,2452713338807516412,13380952056647527632,17059940720702763705,15042247935208174322,355871490685861084,12617220783149657517,17910759694713879294,356014598491525403,14320539429171413071,874832079471297468,4367150557588553920,8409429612140214171,14754622427868656731,15259251411436440814,16102467419417412860,913399751468926785,5695975968782683309,4342525914156631280,17013733098504668103,2159405389259471995,2045757034547936148,17294372401181798623,2453066519620751512,17582327342383772524,13443091544323782309,2108211291884740369,16787654261888695871,1004552024980400939,10313437425805515579,15330018450716856766,13731449909968591856,576684371247878087,57158913233121648,12878528786677570736,14612996351138640565,5408254461219109579,4574681388238285996,17682602145783203777,3066714412021577499,14675525292428882354,391076229343]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w3,w19,w4,w345,w2,w17,w23,w341],[w3,w19,w4,w345,w17,w23,w341],[w346,w3,w19,w4,w2,w17,w23,w341],[w412,w3,w19,w4,w17,w23,w341],[w3,w4,w2,w429,w17,w23,w341],[w3,w4,w2,w429,w17,w23],[w430,w3,w4,w2,w17,w23,w341],[w430,w3,w4,w2,w17,w23],[w3,w4,w2,w17,w23,w341,w401],[w3,w4,w2,w426,w17,w23,w341],[w26,w3,w387,w4,w2,w17,w23,w341],[w356,w26,w3,w4,w2,w17,w23,w341],[w26,w3,w4,w345,w17,w23,w341],[w3,w4,w2,w17,w23,w341,w419],[w3,w4,w420,w2,w17,w23,w341],[w16,w3,w4,w345,w2,w17,w23,w341],[w346,w16,w3,w4,w2,w17,w23,w341],[w373,w387,w4,w2,w17,w23,w341],[w356,w3,w387,w4,w2,w17,w23,w341],[w356,w3,w387,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 149) (nx := stop_x_7) (decHints stop_P 1708 [211704125262901729,139910684348449024,11615066155849423633,8363617672952410513,3315445307888742689,3105709887431068657,1157442765235335857,9159779834631557600,2878216951875841042,17377122841084293537,1278264846911013159,1086791468201939478,2157459612712214293,10087137728155271524,1093337813256310561,13871028768705925829,364533249362303506,11893814176939052800,12818669138557445391,2385519536330756039,14263218543532306706,1347028373904301407,85290083340200747,1256769903813263646,17779947446805664101,13237451717248811433,1129842757773160455,4179348021180817877,7390140687550566307,15680636302557798591,11793021613358502108,122200395808297891,4209532718880633918,17606810048757601443,12839133745859556439,12981944450109547985,13404680626023543329,5446457561437150004,11793021558121526457,12745039161056731962,6338603177551706522,6339262325932586367,2533874789192171952,17985023109081764379,7733724248315439885,15860303660555392693,6105362916977649120,2666137259913558363,6393305674318479794,2533870763101218187,2457648326329405979,4225285349996932576,10045479738800733027,11054705005676929563,18028933916217449467,12840503473373534477,10039554063695096097,6393305674318481589,2163615937460517678,6176958449419264826,463310450156820070,11761777782724363870,10852325703151827507,21275229143021205,4270503965674974272,11045697827160934068,8079248687362715871,14631625864069193586,5755681410471177369,6576586531718515616,10640317094166238393,795896421938313786,49781608903601388,2251993375023660811,12732532875281412272,795730828793179280,16135075250781796598,2011787128213134768,12732888956807262431,49742769164346096,1005116200633286400,18090382361598227435,17415994949838730745,3678046482833912520,14990346065923584008,38293554562252468,9581464838016568496,14450867891385946009,9784004117257749978,13796925173190824952,13113179778913449465,11514439474554569256,7052355889207975565,10181845516183580163,10203342162986093965,11761751639389424430,3227388452803821791,17986455742748401611,3721003786395720717,12836826570460803898,6235331234487426897,6031822201342702987,2428146203382494571,12836703812814248744,10354312115154595265,5721934945826334971,10212024882393665667,7617921618413345669,2645402250504791637,7743574775908410402,12733469753712800692,11046713280265444592,206115398734004511,2427636028639698203,2428042908183704091,4908765311415623490,13356344675271291723,806341292542348180,6205387490150027449,13897988861229866763,2306372525333361715,1161666062908854561,1261554978417365232,1153450868205821430,3170535437954630162,16194083967894356268,1449896443085758481,16131069378590548321,850926454375978849,17406871266605932048,24239794983080304,3722788049992351745,14826357680427158980,2055363255656631745,2079568859640896732,17830979591452345372,6879095212647871704,8391040838984334334,3420238676283756407,10672966034267049463,17667466260591146287,3456782296520404965,16570765531199909749,18415211115839684191,8282435552930133009,5148760027350761359,12733396800335791988,1123930641842752688,14256052324759511584,9731922840672123995,17854458628346223864,2471052600345610003,15842363576688552178,4763491311004941083,13674577469404243739,6221262970909251155,13852883843461487387,6612898730208967771,13003145961627436476,1953233428938191997,5068084632091475382,4995694117421243238]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w387,w4,w2,w398,w17,w23,w341],[w375,w3,w387,w4,w2,w17,w23,w341],[w375,w3,w4,w2,w17,w23,w341],[w3,w387,w4,w2,w357,w23,w341],[w3,w387,w2,w17,w23,w341,w364],[w3,w387,w4,w345,w2,w17,w23],[w3,w387,w4,w2,w17,w23,w341,w431],[w346,w3,w387,w4,w2,w17,w23,w341],[w346,w3,w387,w4,w2,w17,w23],[w3,w4,w345,w2,w17,w23,w341,w364],[w412,w3,w4,w2,w17,w23,w341,w364],[w3,w4,w342,w2,w17,w23,w341],[w3,w4,w342,w17,w23,w341],[w432,w3,w4,w17,w23,w341],[w356,w3,w4,w2,w433,w17,w23,w341],[w356,w3,w4,w397,w2,w17,w23,w341],[w3,w4,w397,w2,w17,w23,w341],[w356,w421,w3,w2,w17,w23,w341],[w356,w3,w4,w345,w2,w17,w23,w341],[w356,w3,w4,w345,w2,w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 149) (nx := stop_x_7) (decHints stop_P 1706 [17863543271119093431,854570244365872088,9753686251445939211,4751498864749146292,17974685713088869091,10307547805040213005,4674938135525853993,13333910220421771447,3661979598831960240,14132274585833709043,1725483391642619598,70245665115171908,8175390086296285735,3959128195067933727,824512566047765535,2266162862717628596,18383546284129120767,15982146162018196493,2242777173653406183,4751696814215885279,16069125727449082731,11183758396666073713,12775469356682443185,1977097876406006260,17370676168774063135,1664383660986736449,2143444093348418591,15554757952632209183,12757308722038381821,4548620192012351248,17436094915350360569,5386550847121858377,10156966566768375583,3762508968156681460,5124885335326913779,16100900231917629940,8557735689006268529,17523347886665215852,5749745681916288013,8074791868027028287,68085558747775199,1095625813886514883,3946072417897805040,5716322969526007492,10040315453580728502,5134584208268613813,2483532285061094215,13176366407259746738,12804333737686155759,3293351019776161377,13569823010073169330,5678831065914360859,17343563716076782620,2276937738438496236,4614782360276563825,11777835997050899266,8607069894851458867,14744515848449605412,14524424547943124466,12932531027499415410,1004618326413478704,17857042116830532381,795959500465993168,859073774485183591,17542333134946403820,8126531182842276122,2356113743124934411,3508501141850387467,17013704324100960441,9160998330803035372,1123930641842750529,2170582383450960048,1537857186438888063,1125228601901961472,7455339132883687799,8530955737973089637,17765324564078359395,16111379144840780944,7455477127687531121,1006757995014088243,1120148323080671069,17920017206319577273,11065617733089451277,9124012126182467211,15131284629677874675,13168361430310526871,10641967659135914160,17345908155901230553,6489497749358976826,1449894529549531663,5064064874074765526,9187612365843027268,12639259631373768660,6922266780743588530,9364106500827825760,1129184173684785657,2498127757337927930,9055415774357662669,15500816708837605291,15428560327954181035,1057009749792046289,5479386145199450805,1110304268511134478,12771072876353753643,17396135484575529750,1949804314158854064,1949914662620422027,1088480329916805452,2457577953180123419,15139734988433529771,12762675441095613223,6563074102382933188,14267785776920087421,13120863207693137433,13813098246428529146,18065651882511143418,14492439893721554748,1116162493166013540,17919965715053523499,12751573973353860016,7714538278912462731,1955039542855121679,1953191910476292530,18157266821833986546,2274867358907824415,18115442727895169897,3722804683378544608,12840504613754478842,4220904337475053857,10082411028781152826,9461929226583691446,10000395491086002227,13315851878986975325,16745841945953577004,6350180445871150065,616067957451687963,13185245070078871061,10054000066572240495,3199468658782008971,8970066512757376342,14664325463313002815,12759629113625830757,1267465787345562387,18091891092899181809,2290933639880775857,17372105565891661843,12884727849468856423,12797968663559980652,5410159839463303161,9297717832166258303,17762062886592676225,8050299131555461223,6210006073154322358,2602559787047967574,1955040367488408357,13081712226259911090,16540411592569477304,7229757274634050401,4923916900766215606,438493062443058193,17985160284263485445,13420652864673183361,14640272715042685688,8973558963247728587,7374794009162006847,9437124211512862821,1737822896149165707,9712864170434789855,17922127474078409603,12430771402602154882,3388387766161081079,8698754956510410888,17906452288751055404,18155684416026782937,18122308465268763899,6885925721737852407,9852650321407]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w356,w346,w3,w4,w2,w17,w23],[w356,w412,w3,w4,w2,w17,w23,w341],[w3,w369,w4,w2,w17,w23,w341],[w421,w3,w4,w2,w17,w23,w341,w431],[w346,w421,w3,w4,w2,w17,w23,w341],[w3,w4,w345,w2,w400,w17,w23,w341],[w343,w3,w4,w345,w2,w17,w23,w341],[w343,w3,w4,w2,w17,w23,w341],[w346,w3,w4,w345,w2,w17,w23,w341],[w346,w3,w4,w345,w17,w23,w341],[w3,w4,w345,w17,w23,w341,w431],[w3,w424,w4,w2,w17,w23,w341],[w346,w3,w4,w422,w2,w17,w23,w341],[w346,w3,w347,w4,w2,w17,w23,w341],[w3,w347,w4,w2,w17,w23,w341],[w346,w412,w3,w4,w17,w23,w341],[w3,w434,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 149) (nx := stop_x_7) (decHints stop_P 1374 [17753723153281981269,12935329228006000081,7375424311526839901,7339609896504943186,10054326805128066405,9988855711647958411,18095043219380792792,4805207239262900152,9225631005157891357,13585296772306469688,5660094718137895100,13148400259632986236,1419065271423296652,17370995432331915627,16076811707577233348,12473932014183316432,873170638447166705,9194971324096782880,8643728523419915447,2435444712723837275,12475448414126088386,13910513256669229490,17801621874254351376,14356481631328894839,17702937629499881459,13889102121436778448,14342692513315537715,16208670614934199792,17682671999006739468,16411645649736483362,8849785236293206208,15142868360979510796,15619626159011066957,1537153886346332890,1124053800298598656,5000535712258455415,15050875764379749388,5679285248784666110,14346090358467661612,1237475176894701858,3599158806173217905,9042538645318583495,13839795794005961612,2305055748880050946,429861149111089560,4955313986032438768,14629411992314647569,2276994022373314816,17955570649463718024,14345990107142106929,8390711382685479282,1115783886447539403,1135180298373042044,3600261898854135948,9358200713009246059,5458630272407308388,13095358634699491768,3172886866189939900,10588841864838110386,2247850975380566815,17518882648398271219,17839588390902898578,10092544717939883784,14371773726440092360,10092439286525164722,13905076038331125639,1135179287025388559,1878870548172431740,810369623341408025,1153226962095353872,1153045687439536487,3320061830110384144,12799576487280730470,1526180503664072221,11968158870122337562,8187902930370624362,12270732999485583729,6077807307156441765,6221007702715937700,13375614149279040480,2163840940826253135,2157349430436864826,4746858029013772936,13309178681972623705,2518496716504381430,10628393116161847855,3799505403711633593,5446454690821288859,11271887059924219065,18060343406200237926,3395267232571451674,10640367679394774530,13153723040573045306,7124082035725002264,10136949154761655852,1782984638823730188,3719146465460083998,15129804950467973021,14107075084718375008,1359349380346089715,3926284345796582758,15191011738158470755,14119085969034567506,1125112231583879469,17802480897390124983,1657336813862440810,7377090487064538353,17776506742728888115,17776503477181037328,1221270244315442448,3679707882819993471,1093548919739191085,793191544611300049,12844057171832275120,12844067280169179956,17455753782770155413,12713030075874483725,15037727374830656768,2593461173201804797,3509391657206275481,827807800642025739,3620652192846777133,6959925866963084281,2159008054128418288,8097437399122131656,6393305674323548341,4995894525431069214,16110946219793748906,1005354634869715680,1007923214898129726,2276941221662548030,10234199315683794805,13051233437377836218,14996834737513384853,11761781601436814124,539513689076241695,2276352158424345278,149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 77 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w14,w4,w2,w17,w23,w341],[w3,w19,w4,w2,w17,w23,w341],[w3,w4,w2,w25,w17,w23,w341],[w26,w3,w4,w2,w17,w23,w341],[w16,w3,w4,w2,w17,w23,w341],[w3,w387,w4,w2,w17,w23,w341],[w3,w4,w2,w17,w23,w341,w364],[w356,w3,w4,w2,w17,w23,w341],[w421,w3,w4,w2,w17,w23,w341],[w3,w4,w345,w2,w17,w23,w341],[w3,w4,w2,w17,w23,w341,w431],[w346,w3,w4,w2,w17,w23,w341],[w412,w3,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 77) (nx := stop_x_8) (decHints stop_P 1260 [11742607842877324859,18099789585817222912,13478060630849957826,13743579989229374384,7781159657468083067,17735029630055480443,8934152087294116002,8934152085124643627,2208086190088782076,5416505626431540011,1652943469566450523,121674105546339903,3124138776379202304,3106188456806538027,594236488791994528,3124950527431869487,13414994803492445995,1031081206411014837,7711200960658291534,17172113112916272816,1955452850010069762,21354723879793298,16162016843236946080,7274807763364951793,13897890996853910016,13164025767899750301,16211833013019896582,13020434610432640177,1936099769338628,15337242565908891471,11760256387357101320,636371856024115533,6888666822508288814,5723514055199246071,6861861005512285705,7721053996526821271,12897213235660569631,5412019590374501028,2769462099266614450,2241423456022240027,12402798996635010044,10951663131488655354,1953321972512848927,1955040122563047424,17328427088966525362,16103447948687765585,1007291249497975264,17662971480382503582,13746884660506730362,15883048251481636294,14830014029408034028,14901794125372051150,18360557543959154381,5716184678994235299,5713780154127288066,12640662345244919807,13091801779903182005,13538065675074323636,17416931648119639541,69470782940257094,4600411289847557228,17653916390045496570,16714829601905315692,14244723436691914095,8561148743747565254,17447542455119822863,1090427530402471840,17446840443232718330,2279087628570730368,12948446654760984818,1975849830062957489,12833895608577301355,12807532669708013345,1109716133750119201,16203811787208789496,1948072643616228349,16425102946462608703,16105145014778984463,1110154247757954784,9295352782303929528,1106518481900896502,4277605655444042936,18032196705440263100,11458849117039946932,5439405683117968115,13096384942789084598,15201297760101191905,15836304324079410620,14255541838353390533,13073698368109532635,13242769487291332545,8955955285815436273,11478259037677517926,16103809015563589109,8970323893760282592,1962205796103841734,2427917644376486507,13020585959444454171,12974689264675562145,1147321809379216164,1119142514015711790,16210847462938609662,17906277982291424271,17445574655186862048,12804368099149197888,17356662908293880609,1089604976722775536,7562827393797144820,17586346482072502519,17361622033578798861,17586309214694766400,10176992734658661872,3454532187880099691,15757830384684421120,10227948390680752376,11464998023268458255,17296143805413034487,5696490418411696020,14122865621714599421,1008067195467855263,15399861001329620831,1606321514968255,8714466365674555914,12029360882440338527,8840525007146770429,15056326162411216893,1095399320354738399,15057993228870439421,4253280665609490678,5907090631597688496,12611362528400056217,11880628823015501326,12682219029677713722,21116879252732420,15257666697954264240,8355932000325129906,2602500863278825391,11869751324412607583,13390531919616908574,16281319827623493556,17356640967251074861,3286956896935389653,17295000343120371231,18003657035143093654,7564463419688697706,6901186561201605130,15744318189059644941,13450522185168784889,483767539883403743,474990016921707,337770660507814031,17356591879829867264,4196793963520064755,14924209917489443283,2279729736907162079,16173428981986621845,10897086271636281851,38175]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 13 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w23,w341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 13) (nx := stop_x_9) (decHints stop_P 40 [13165744900726811451,12949735375830955699,11742770675695662006,14048386105255129919,1366249507345595695,3347671176966479]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13894682178572235711
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 6) (p2 := 7) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127681__k13

theorem PEqualNP.Outside.V_meta_127681__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13894682178572235711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13894682178572235711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127681__k13.upper, PEqualNP.Outside.V_meta_127681__k13.lower⟩
