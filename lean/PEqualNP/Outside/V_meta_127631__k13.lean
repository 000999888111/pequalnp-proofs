import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127631__k13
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
def w1 : Nat := 15914838024376868060
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18085043209519168250
def w4 : Nat := 3472328296227680304
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18374966859414961920
def w7 : Nat := 17506321826814554866
def w8 : Nat := 12153149036796881064
def w9 : Nat := 9838263505978427528
def w10 : Nat := 2459565876494606882
def w11 : Nat := 18229723555195321596
def w12 : Nat := 868082074056920076
def w13 : Nat := 17216961135462248174
def w14 : Nat := 4919131752989213764
def w15 : Nat := 5787213827046133840
def w16 : Nat := 17197820544983690922
def w17 : Nat := 3526372316402430192
def w18 : Nat := 6144129543616877892
def w19 : Nat := 17348130476094714048
def w20 : Nat := 57421771435671756
def w21 : Nat := 3674993371882992384
def w22 : Nat := 14699973487531969536
def w23 : Nat := 18432388630850633676
def w24 : Nat := 10127624197330734220
def w25 : Nat := 11574427654092267680
def w26 : Nat := 13889313184910721216
def w27 : Nat := 17940362863843014904
def w28 : Nat := 14178673876263027908
def w29 : Nat := 723401728380766730
def w30 : Nat := 12731870419501494448
def w31 : Nat := 17072280789786094828
def w32 : Nat := 3038287259199220266
def w33 : Nat := 3617008641903833650
def w34 : Nat := 16366330776253424416
def w35 : Nat := 17231035099049422624
def w36 : Nat := 17510262536618963712
def w37 : Nat := 16204198715729174752
def w38 : Nat := 18158790778715962368
def w39 : Nat := 2314885530818453536
def w40 : Nat := 18216212550151634124
def w41 : Nat := 2296870857426870240
def w42 : Nat := 18438018216285503456
def w43 : Nat := 2233819500556328704
def w44 : Nat := 14767528512750406896
def w45 : Nat := 15046755950319947984
def w46 : Nat := 17014859018350423072
def w47 : Nat := 17294086455919964160
def w48 : Nat := 3395765934313451296
def w49 : Nat := 67555025218437360
def w50 : Nat := 17159539364026576418
def w51 : Nat := 3386758597617659648
def w52 : Nat := 17303093792615755808
def w53 : Nat := 3445306286140305360
def w54 : Nat := 13902824189954408688
def w55 : Nat := 14119000270653408240
def w56 : Nat := 17351508227355635916
def w57 : Nat := 3684000708578784032
def w58 : Nat := 17005851681654631424
def w59 : Nat := 1435544285891793900
def w60 : Nat := 5497853135693827148
def w61 : Nat := 12655308057587265440
def w62 : Nat := 4539697694678990592
def w63 : Nat := 4380943385415662796
def w64 : Nat := 15852912584593300480
def w65 : Nat := 61925439783567580
def w66 : Nat := 2583979714605229020
def w67 : Nat := 14051445245434970880
def w68 : Nat := 14916149568230969088
def w69 : Nat := 1157442765409226768
def w70 : Nat := 17523773541662651184
def w71 : Nat := 18388477864458649392
def w72 : Nat := 4323521613979991040
def w73 : Nat := 4340410370284600380
def w74 : Nat := 16888756304609340
def w75 : Nat := 9982943851654580874
def w76 : Nat := 2893606913523066920
def w77 : Nat := 1446803456761533460
def w78 : Nat := 4326899365240912908
def w79 : Nat := 2025524839466146844
def w80 : Nat := 13511005043687472
def w81 : Nat := 3219559910202027182
def w82 : Nat := 15857416252941196304
def w83 : Nat := 18172301783759649840
def w84 : Nat := 2238323168904224528
def w85 : Nat := 4553208699722678064
def w86 : Nat := 1080880403494997760
def w87 : Nat := 8102099357864587376
def w88 : Nat := 3458817291183992832
def w89 : Nat := 2372870260797612270
def w90 : Nat := 16208139425533583598
def w91 : Nat := 17213020425657839328
def w92 : Nat := 17063273453090303180
def w93 : Nat := 16141147358858633216
def w94 : Nat := 63051356870541536
def w95 : Nat := 922126094231669964
def w96 : Nat := 14973571339666640844
def w97 : Nat := 2459002917951119904
def w98 : Nat := 70932776479359228
def w99 : Nat := 18442521884633399280
def w100 : Nat := 3688504376926679856
def w101 : Nat := 15983518966682279376
def w102 : Nat := 14770906264011328764
def w103 : Nat := 17438203843052630528
def w104 : Nat := 18384537154654240546
def w105 : Nat := 15924971278159633664
def w106 : Nat := 2373433219341099248
def w107 : Nat := 3182967604875373612
def w108 : Nat := 17577817561837401072
def w109 : Nat := 18433514547937607632
def w110 : Nat := 14988208261797302272
def w111 : Nat := 3679497040230888208
def w112 : Nat := 58547688522645712
def w113 : Nat := 1081443362038484738
def w114 : Nat := 14709543782771248162
def w115 : Nat := 3684563667122271010
def w116 : Nat := 3396328892856938274
def w117 : Nat := 15118814643886281168
def w118 : Nat := 216176080698999552
def w119 : Nat := 18429010879589711808
def w120 : Nat := 17307597460963651632
def w121 : Nat := 11595820078744772844
def w122 : Nat := 18420003542893920160
def w123 : Nat := 16126510436727971788
def w124 : Nat := 6845575888801652480
def w125 : Nat := 18441395967546425324
def w126 : Nat := 17298590124267859984
def w127 : Nat := 66429108131463404
def w128 : Nat := 1369115177760330496
def w129 : Nat := 12898506148373639936
def w130 : Nat := 14736002834315136128
def w131 : Nat := 1125917086973956000
def w132 : Nat := 17339123139398922400
def w133 : Nat := 17050888365133589664
def w134 : Nat := 13835269164735971328
def w135 : Nat := 12460524401540771052
def w136 : Nat := 14902075604643794638
def w137 : Nat := 18436892299198529500
def w138 : Nat := 2522054274821661440
def w139 : Nat := 15055763287015739632
def w140 : Nat := 16091607007031779152
def w141 : Nat := 15875430926332779600
def w142 : Nat := 5826620925090222300
def w143 : Nat := 11538398307309101088
def w144 : Nat := 17207390840222969548
def w145 : Nat := 1166450102105018416
def w146 : Nat := 5832250510525092080
def w147 : Nat := 13416428008381659696
def w148 : Nat := 913681716079365294
def w149 : Nat := 12258985242972432928
def w150 : Nat := 881593079100607548
def w151 : Nat := 2353729670319055018
def w152 : Nat := 16073592333640195856
def w153 : Nat := 14929660573274656560
def w154 : Nat := 14713484492575657008
def w155 : Nat := 1094391408538685232
def w156 : Nat := 2531624570060940066
def w157 : Nat := 16186184042337591456
def w158 : Nat := 3434610073814052778
def w159 : Nat := 17053703157851024554
def w160 : Nat := 8070573679429316608
def w161 : Nat := 10304393179985645312
def w162 : Nat := 9291067801709084912
def w163 : Nat := 8574984534393648896
def w164 : Nat := 13513256877861419912
def w165 : Nat := 17908837185407744136
def w166 : Nat := 8606510212828919664
def w167 : Nat := 9869789184413698296
def w168 : Nat := 10342674360942759816
def w169 : Nat := 17447774138291909154
def w170 : Nat := 2518113565017252594
def w171 : Nat := 6866968313454157644
def w172 : Nat := 12943542831852598176
def w173 : Nat := 14844090874664635904
def w174 : Nat := 3530875984750326016
def w175 : Nat := 18288271243717967308
def w176 : Nat := 17654379923751630080
def w177 : Nat := 14846905667382070794
def w178 : Nat := 17709549861013353924
def w179 : Nat := 778571665642490574
def w180 : Nat := 4254277713131092746
def w181 : Nat := 18017488184300730890
def w182 : Nat := 16195191379033383104
def w183 : Nat := 15923845361072659708
def w184 : Nat := 16915778314696714944
def w185 : Nat := 12249977906276641280
def w186 : Nat := 6123863036051346684
def w187 : Nat := 12541590431802895884
def w188 : Nat := 14766965554206919918
def w189 : Nat := 13898320521606512864
def w190 : Nat := 3463320959531888656
def w191 : Nat := 18220716218499529948
def w192 : Nat := 17316604797659443280
def w193 : Nat := 13901135314323947754
def w194 : Nat := 47851476196393130
def w195 : Nat := 18182435037542415444
def w196 : Nat := 3511172435728281786
def w197 : Nat := 3026465129785993728
def w198 : Nat := 9271364252687040682
def w199 : Nat := 17564306556793713600
def w200 : Nat := 935637099275357436
def w201 : Nat := 12105860519143974912
def w202 : Nat := 191968863329059498
def w203 : Nat := 17269879238550024106
def w204 : Nat := 15010726603536781392
def w205 : Nat := 2497847057451721386
def w206 : Nat := 2350914877601620128
def w207 : Nat := 1175457438800810064
def w208 : Nat := 11577242446809702570
def w209 : Nat := 5823243173829300432
def w210 : Nat := 5769199153654550544
def w211 : Nat := 759431075163933322
def w212 : Nat := 17505758868271067888
def w213 : Nat := 11718545041224934048
def w214 : Nat := 12153711995340368042
def w215 : Nat := 5533882482476993740
def w216 : Nat := 3074316605982386858
def w217 : Nat := 11683078652985254434
def w218 : Nat := 17216398176918761196
def w219 : Nat := 1229501458975559952
def w220 : Nat := 9838826464521914506
def w221 : Nat := 17072843748329581806
def w222 : Nat := 17289019829028581358
def w223 : Nat := 2315448489361940514
def w224 : Nat := 11719107999768421026
def w225 : Nat := 12259548201515919906
def w226 : Nat := 17365019232399323388
def w227 : Nat := 2449995581255328256
def w228 : Nat := 9847833801217706154
def w229 : Nat := 11529390970613309440
def w230 : Nat := 768438411859724970
def w231 : Nat := 12295014589755599520
def w232 : Nat := 14754017507706719424
def w233 : Nat := 18446462603027742720
def w234 : Nat := 14974187289516638208
def w235 : Nat := 18422818335611355050
def w236 : Nat := 18225219886847425772
def w237 : Nat := 1107604033614315520
def w238 : Nat := 17289037498524041216
def w239 : Nat := 1083695196212432650
def w240 : Nat := 6076574518398440532
def w241 : Nat := 217017207094444032
def w242 : Nat := 18374403900871474942
def w243 : Nat := 1012762419733073422
def w244 : Nat := 13455272147882261178
def w245 : Nat := 18062524867779689130
def w246 : Nat := 14703351238792891404
def w247 : Nat := 12297641735351828480
def w248 : Nat := 15925008661554986752
def w249 : Nat := 17072245467975044300
def w250 : Nat := 6845751810662137600
def w251 : Nat := 3617006434290642992
def w252 : Nat := 18014662396467015680
def w253 : Nat := 12152963597288865792
def w254 : Nat := 6076759957906455804
def w255 : Nat := 14700029562624999168
def w256 : Nat := 18229670572478745804
def w257 : Nat := 1081144286285725440
def w258 : Nat := 3689345503322124336
def w259 : Nat := 18374950366740541440
def w260 : Nat := 6293499005738876928
def w261 : Nat := 18446687779573189836
def w262 : Nat := 17361376567555522560
def w263 : Nat := 12297643942965019138
def w264 : Nat := 14916202344789114624
def w265 : Nat := 12297794060661983882
def w266 : Nat := 1080933180053143296
def w267 : Nat := 56075093029632
def w268 : Nat := 12153113714985830536
def w269 : Nat := 868294004923223244
def w270 : Nat := 864915429028580352
def w271 : Nat := 216228857257145088
def w272 : Nat := 1085350949055099120
def w273 : Nat := 14700026264090115072
def w274 : Nat := 17216923606038006988
def w275 : Nat := 2459528347070365696
def w276 : Nat := 11574251045037015040
def w277 : Nat := 18085032171453214960
def w278 : Nat := 723390690314813440
def w279 : Nat := 5787390436101386480
def w280 : Nat := 3689292520605548544
def w281 : Nat := 18446727516610621680
def w282 : Nat := 264913582878960
def w283 : Nat := 1085086035472220160
def w284 : Nat := 18229445395933298688
def w285 : Nat := 278159262022908
def w286 : Nat := 3472275313511104512
def w287 : Nat := 52982716575792
def w288 : Nat := 12297791853048793224
def w289 : Nat := 17361588498421825728
def w290 : Nat := 13889366167627297008
def w291 : Nat := 12297818344407081120
def w292 : Nat := 12297652773417781770
def w293 : Nat := 14757448241684217084
def w294 : Nat := 225176545447116
def w295 : Nat := 6158391016886304768
def w296 : Nat := 17207353456827616460
def w297 : Nat := 5835252220219292410
def w298 : Nat := 3684563521093382912
def w299 : Nat := 18037192463467215610
def w300 : Nat := 12288071586141437952
def w301 : Nat := 6144317044709195724
def w302 : Nat := 14482108531202509050
def w303 : Nat := 18432332555757604044
def w304 : Nat := 70644695842880250
def w305 : Nat := 12288259087233755784
def w306 : Nat := 18432163454305186560
def w307 : Nat := 14757170082422194176
def w308 : Nat := 70589720261478650
def w309 : Nat := 57646071807790284
def w310 : Nat := 56515756674304200
def w311 : Nat := 14128939168576050
def w312 : Nat := 18397292786619535440
def w313 : Nat := 6173026616167038720
def w314 : Nat := 12249790989299875840
def w315 : Nat := 18422817605466914560
def w316 : Nat := 47850746051952640
def w317 : Nat := 6125175870115086080
def w318 : Nat := 18374686483949813760
def w319 : Nat := 71776119077928960
def w320 : Nat := 18432107379212156928
def w321 : Nat := 14771525306237779968
def w322 : Nat := 3675217672255110912
def w323 : Nat := 18084988019189401800
def w324 : Nat := 18374910784321932288
def w325 : Nat := 71776995251257548
def w326 : Nat := 12297679264776069666
def w327 : Nat := 18374742559042843392
def w328 : Nat := 12297828652328593920
def w329 : Nat := 14757394382794312704
def w330 : Nat := 3689348595698578176
def w331 : Nat := 18085042135777344000
def w332 : Nat := 12297642465496268970
def w333 : Nat := 6196671613727866880
def w334 : Nat := 17207315197258934784
def w335 : Nat := 38505773387009228
def w336 : Nat := 18398611856975790080
def w337 : Nat := 48038393173158570
def w338 : Nat := 13522676909374845696
def w339 : Nat := 9847683537491853312
def w340 : Nat := 9757796331596458
def w341 : Nat := 8598779065535889408
def w342 : Nat := 2459715994191571626
def w343 : Nat := 9847684267636293802
def w344 : Nat := 18085041001905977592
def w345 : Nat := 48001009777805482
def w346 : Nat := 18442505391958978800
def w347 : Nat := 18085043166569495280
def w348 : Nat := 15986934255957377024
def w349 : Nat := 18446742978492890880
def w350 : Nat := 280375465148160
def w351 : Nat := 4957412933946328268
def w352 : Nat := 18374779942438196480
def w353 : Nat := 67818908009165040
def w354 : Nat := 12249978636421081770
def w355 : Nat := 187647121205930
def w356 : Nat := 17289108142146142272
def w357 : Nat := 17365598692207165440
def w358 : Nat := 4629771061636907072
def w359 : Nat := 6868005926013505280
def w360 : Nat := 12659337080509235200
def w361 : Nat := 18446550907555369040
def w362 : Nat := 88304527626320
def w363 : Nat := 17361553176610775200
def w364 : Nat := 5787125522518507520
def w365 : Nat := 5710651465131904832
def w366 : Nat := 14757240726044295232
def w367 : Nat := 1080968708022624080
def w368 : Nat := 4629925594560253132
def w369 : Nat := 15914683491453522000
def w370 : Nat := 1157513409031327824
def w371 : Nat := 1081092385900908492
def w372 : Nat := 18446650250148948650
def w373 : Nat := 18084954904991541930
def w374 : Nat := 17361429550272098352
def w375 : Nat := 16927600444109941482
def w376 : Nat := 16204128072107073696
def w377 : Nat := 17216886076613765802
def w378 : Nat := 3472540227093983472
def w379 : Nat := 6148820867675914240
def w380 : Nat := 18442240478376099840
def w381 : Nat := 1080880404837236480
def w382 : Nat := 12297642465496268800
def w383 : Nat := 17361641479790919680
def w384 : Nat := 18446726485818470400
def w385 : Nat := 18446744069414584320
def w386 : Nat := 6076584036045970684
def w387 : Nat := 1152640029898506240
def w388 : Nat := 18446744072277852160
def w389 : Nat := 4042322160
def w390 : Nat := 4244438268
def w391 : Nat := 12249978636421081600
def w392 : Nat := 6072256152119606476
def w393 : Nat := 15914873208748965116
def w394 : Nat := 12297817657212313600
def w395 : Nat := 18229709278724026368
def w396 : Nat := 18229723550950883328
def w397 : Nat := 17294104039784448000
def w398 : Nat := 71777214277877760
def w399 : Nat := 1080880407521591040
def w400 : Nat := 18158791861047720960
def w401 : Nat := 18374967950353367040
def w402 : Nat := 768427373793771680
def w403 : Nat := 1152641060690657520
def w404 : Nat := 12252792696309680650
def w405 : Nat := 67555029245030640
def w406 : Nat := 768427419427842730
def w407 : Nat := 17294102948594384640
def w408 : Nat := 18085032214402887920
def w409 : Nat := 5787389748906619120
def w410 : Nat := 18374966855136706560
def w411 : Nat := 18446462598732840960
def w412 : Nat := 281470681743360
def w413 : Nat := 18446463633819894000
def w414 : Nat := 18442521884617670400
def w415 : Nat := 18446727516610560000
def w416 : Nat := 17361641477096079360
def w417 : Nat := 72057589742960640
def w418 : Nat := 17361640450346250240
def w419 : Nat := 1085102528146640640
def w420 : Nat := 18446742974197923840
def w421 : Nat := 1095216660480
def w422 : Nat := 17365863670213570800
def w423 : Nat := 17294086455935693040
def w424 : Nat := 18446463698244403200
def w425 : Nat := 280379743338240
def w426 : Nat := 18374967954631622400
def w427 : Nat := 768438414544120490
def w428 : Nat := 1152656522572926720
def w429 : Nat := 18446726485550100480
def w430 : Nat := 17365863666171248640
def w431 : Nat := 18446479091658919680
def w432 : Nat := 264917625139440
def w433 : Nat := 1081144286034001920
def w434 : Nat := 17365599783380582400
def w435 : Nat := 18442520853589524480
def w436 : Nat := 17365599787422842880
def w437 : Nat := 17294102944567787520
def w438 : Nat := 1152641124846796800
def w439 : Nat := 18379188980040007680
def w440 : Nat := 1152641125099438080
def w441 : Nat := 18229723349036891340
def w442 : Nat := 18374702972597702400
def w443 : Nat := 17294087486712115200
def w444 : Nat := 17294086451893370880
def w445 : Nat := 1152657617521213440
def w446 : Nat := 1085102592318504960
def w447 : Nat := 281406257299440
def w448 : Nat := 18442521880339415040
def w449 : Nat := 1030792151280
def w450 : Nat := 67555025202708480
def w451 : Nat := 18379189044211875840
def w452 : Nat := 1085367505901322240
def w453 : Nat := 71777149870080240
def w454 : Nat := 18446727512315658240
def w455 : Nat := 18374967890207113200
def w456 : Nat := 264913582817280
def w457 : Nat := 18446479155831767040
def w458 : Nat := 17361658034195005440
def w459 : Nat := 18229723554386857164
def w460 : Nat := 18379189048490131200
def w461 : Nat := 17294086456171626240
def w462 : Nat := 18446479160126668800
def w463 : Nat := 18442521884381737200
def w464 : Nat := 17361376567555584240

def s0_T : Nat := 8536140394893047414
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16,32,64]
def s0_QM : List Nat := [1,8,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 9185231595533533048
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,5,6,9,10,11,13,14],[1,2,7,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,512,1024,2048,8192,16384]
def s1_QM : List Nat := [2,4,128,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 8 4 16 286331153 4294967295 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [1248]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 8502925840827315712
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[9,10,12,13,14],[1,2,4,8,11,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [512,1024,4096,8192,16384]
def s2_QM : List Nat := [2,4,16,256,2048,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 5 6 64 17043521 1073741823 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [2016]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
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
def s3_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 17618350576968463488
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[7,10,12,13,14],[2,3,5,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [128,1024,4096,8192,16384]
def s4_QM : List Nat := [4,8,32,64,256,512,2048]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 127 5 7 128 270549121 34359738367 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 6292187640553953106
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,16,64,256,512,1024]
def s5_QM : List Nat := [1,4,8,32,2048,8192]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 6 6 64 1090785345 68719476735 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 6365935209750747224
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,64]
def s6_QM : List Nat := [1,2,4,32,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w7],[w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w9,w0,w5],[w10,w0,w5],[w0,w5,w11],[w12,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1446803456761533460
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16]
def s7_QM : List Nat := [1,8,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 2 4 16 17 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w13,w3],[w14,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w0,w2,w3],[w14,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12306]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1387129851151913792
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,9,12],[1,2,3,4,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,512,4096]
def s8_QM : List Nat := [2,4,8,16,128,2048,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 255 3 8 256 65793 16777215 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s8_d_3 : List (List Nat) := [[w2,w16,w5,w6],[w17,w0,w2,w6],[w18,w2,w5,w6],[w0,w2,w19,w6],[w20,w21,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w22,w2,w5,w6],[w0,w2,w5,w6,w23],[w20,w0,w2,w5,w6],[w21,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 10 [438443192578]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 13 [16236657661307786976,1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 8970181431921507452
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,64]
def s9_QM : List Nat := [1,2,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1]]
def s9_d_1 : List (List Nat) := [[w24,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w9,w2,w5],[w14,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6944656592455360608
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [32,64]
def s10_QM : List Nat := [2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2]]
def s10_d_1 : List (List Nat) := [[w25,w26],[w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w25,w2,w5],[w4,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8391460049216894068
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32,64]
def s11_QM : List Nat := [1,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 4 2 4 85 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 8946537173095054376
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[1,2,0],false),(17361641481138401520,3,[1,0,3],false),(14757395258967641292,3,[2,0,3],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[3,5,10,12,14],[1,2,4,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,1024,4096,16384]
def s12_QM : List Nat := [2,4,16,64,128,256,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 7 7 127 5 7 128 270549121 34359738367 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,6,4,2,8,0,3,5,7,10,11,9]]
def s12_d_3 : List (List Nat) := [[w24,w0,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [5]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w9,w0,w2,w5,w6],[w14,w0,w2,w5,w6],[w0,w26,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 7 [24389168]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 23 [2381052768370114840,8623554817]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3761688987579986996
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32]
def s13_QM : List Nat := [1,2,8,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w2,w27],[w28,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w9,w2,w5],[w14,w2,w5],[w2,w5,w3],[w29,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1736164148113840152
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,16]
def s14_QM : List Nat := [1,2,4,32,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s14_d_2 : List (List Nat) := [[w9,w13,w5],[w0,w2,w7],[w0,w30,w2],[w0,w31,w5],[w32,w2,w5],[w8,w2,w5],[w33,w0,w5],[w29,w15,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 8 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w9,w0,w2,w5],[w0,w2,w13,w5],[w10,w0,w2,w5],[w25,w0,w2,w5],[w0,w2,w5,w3],[w29,w0,w2,w5],[w4,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 8) (nx := s14_x_2) (decHints s14_P 10 [581519483136]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 7 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 7) (nx := s14_x_3) (decHints s14_P 12 [451118976617130256]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 2026650756553120800
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,3,2],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,2,1],false),(12297829382473034410,5,[1,3,2],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2)]),(1,[(0,1,2),(0,0,2)]),(1,[(3,0,2),(3,1,2)]),(2,[(3,0,1),(3,0,2)]),(2,[(1,0,1),(1,0,2)]),(3,[(0,0,1),(1,3,2)]),(3,[(2,0,2),(3,3,1)]),(4,[(0,1,2),(1,3,0)]),(4,[]),(4,[(3,0,2),(2,0,2)]),(2,[(1,0,1)]),(1,[]),(4,[(0,0,2),(3,3,1)]),(3,[(2,0,2)]),(2,[(3,0,1)]),(0,[(3,0,2),(3,1,2)]),(4,[(3,0,1),(3,3,2)]),(0,[]),(4,[(1,0,2),(0,3,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(4,[(2,0,2)]),(3,[(1,0,2)]),(4,[(1,0,2),(2,3,1)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(1,[(0,0,2)]),(4,[(0,0,1),(1,0,1)]),(4,[(0,1,2),(3,3,0)]),(4,[(1,1,2),(0,3,0)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(4,[(2,0,1)]),(4,[(3,1,2),(2,1,2)]),(4,[(0,0,2),(1,3,1)]),(4,[(2,0,1),(1,3,2)]),(4,[(3,0,1),(1,3,2)]),(3,[(0,0,1)]),(2,[(3,0,2)]),(4,[(1,1,2),(2,3,0)]),(4,[(2,1,2)]),(2,[]),(2,[(1,0,2)]),(4,[(1,0,1)]),(3,[(3,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(3,0,2)]),(3,[]),(4,[(0,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,10,11,12],[0,1,2,3,4,6,7,8,9,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,1024,2048,4096]
def s15_QM : List Nat := [1,2,4,8,16,64,128,256,512,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 56 56 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[17,11,8,14,13,48,19,20,10,54,21,45,24,44,23,0],[3,31,5,6,37,22,53,25,49,33,27,30,7,16,50,47],[51,56,440,38,29,1,2,4,55,63,83,57,9,58,12,18],[65,68,69,84,32,15,78,92,107,59,74,76,77,98,104,105],[106,108,109,62,64,67,70,72,75,79,85,93,94,95,99,100],[103,61,66,86,87,89,96,97,101,102,112,116,144,39,201,46],[60,71,81,82,88,91,111,119,134,143,145,147,148,149,157,159],[160,184,197,204,255,319,73,80,90,110,113,114,115,28,118,121],[122,126,129,131,132,133,135,139,150,162,168,169,171,172,188,190],[196,205,207,208,210,218,221,233,347,52,120,123,124,125,127,130],[136,146,151,153,154,156,158,164,166,167,178,179,180,181,182,189],[191,192,193,194,198,199,200,202,203,209,214,215,219,220,222,228],[230,231,259,273,274,277,283,288,291,313,314,323,324,326,333,339],[441,442,443,444,459,26,36,117,128,137,138,140,141,142,152,161],[165,170,173,41,183,186,187,195,206,211,212,213,217,223,224,226],[229,232,234,236,238,239,242,247,249,250,253,256,257,258,261,296],[299,311,321,322,327,332,336,338,340,155,163]]
def s15_d_1 : List (List Nat) := [[w34,w6],[w35,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2_0 : List (List Nat) := [[w37,w38,w23],[w39,w37,w38],[w37,w38,w40],[w41,w2,w5],[w37,w40,w42],[w43,w37,w40],[w0,w44,w45],[w46,w47,w5],[w46,w47],[w48,w21,w2],[w48,w21],[w49,w50,w7],[w51,w2,w52],[w10,w44,w45],[w44,w45],[w21,w44,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2_0 : LevelN true s15_T 2 s15_d_2_0 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 2 [44107]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_d_2_1 : List (List Nat) := [[w48,w21,w45],[w53,w2,w5],[w10,w54,w38],[w10,w55,w6],[w0,w31,w56],[w57,w58,w5],[w25,w31,w56],[w31,w56],[w46,w31,w47],[w31,w47,w56],[w59,w2,w5],[w60,w61,w23],[w62,w25,w40],[w63,w25,w6],[w49,w62,w1],[w62,w54,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2_1 : LevelN true s15_T 2 s15_d_2_1 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 1 [188]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_d_2_2 : List (List Nat) := [[w39,w62,w1],[w54,w64,w1],[w65,w54,w1],[w66,w2,w5],[w39,w67,w6],[w39,w68,w36],[w69,w70,w6],[w69,w36,w71],[w39,w4,w72],[w39,w72,w0],[w39,w72,w73],[w39,w72,w6],[w39,w72],[w74,w39,w73],[w69,w4,w72],[w72,w75,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2_2 : LevelN true s15_T 2 s15_d_2_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 11 [6614676710432140379,5987276]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_d_2_3 : List (List Nat) := [[w76,w4,w72],[w77,w4,w72],[w39,w78,w6],[w12,w35,w6],[w79,w6,w71],[w80,w79,w6],[w81,w4,w6],[w4,w46,w47],[w48,w4,w21],[w4,w82,w47],[w69,w47,w83],[w84,w4,w21],[w69,w21,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2_3 : LevelN true s15_T 2 s15_d_2_3 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 9 [10073562170532826715,204]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_d_2 : List (List Nat) := ((s15_d_2_0 ++ s15_d_2_1) ++ (s15_d_2_2 ++ s15_d_2_3))
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := (LevelN_append (LevelN_append s15_l_2_0 s15_l_2_1) (LevelN_append s15_l_2_2 s15_l_2_3))
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 61 = s15_d_2.length := rfl
def s15_d_3_0 : List (List Nat) := [[w21,w45,w5,w6],[w86,w21,w87,w0],[w37,w11,w6,w23],[w13,w5,w38,w23],[w39,w37,w11,w6],[w2,w37,w38,w6],[w2,w37,w38],[w2,w31,w47,w6],[w13,w5,w38,w40],[w88,w2,w37,w6],[w89,w2,w5,w6],[w2,w68,w37,w6],[w4,w21,w37,w6],[w86,w4,w21,w13],[w4,w37,w31,w6],[w4,w2,w90,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_0 : LevelN true s15_T 3 s15_d_3_0 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 19 [13894117687189855115,3277295810714580673,23324]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_1 : List (List Nat) := [[w86,w2,w37,w23],[w2,w37,w19,w6],[w2,w90,w5,w23],[w86,w21,w2,w37],[w21,w2,w91,w5],[w21,w2,w90,w5],[w37,w92,w5,w6],[w2,w93,w5,w42],[w57,w37,w5,w6],[w2,w37,w47,w42],[w94,w43,w2,w5],[w43,w2,w37,w47],[w37,w5,w40,w6],[w2,w37,w40,w6],[w37,w47,w40,w6],[w37,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_1 : LevelN true s15_T 3 s15_d_3_1 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 20 [8897806421792160587,9564737549059305453,322883941679]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_2 : List (List Nat) := [[w95,w37,w47,w6],[w2,w96,w37,w6],[w97,w91,w5,w6],[w98,w0,w2,w45],[w49,w0,w22,w45],[w21,w0,w45,w99],[w100,w0,w45,w6],[w10,w0,w44,w5],[w21,w0,w101,w5],[w46,w5,w6],[w39,w22,w47,w5],[w39,w22,w47,w6],[w39,w22,w47],[w49,w39,w22,w5],[w86,w39,w22,w6],[w86,w39,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_2 : LevelN true s15_T 3 s15_d_3_2 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 27 [13747255164840447772,5452869504453021943,13022361421692123407,6286569158071]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_3 : List (List Nat) := [[w39,w2,w19,w6],[w86,w39,w21,w2],[w39,w21,w47,w6],[w86,w39,w21,w6],[w86,w39,w21],[w39,w102,w5,w6],[w48,w2,w6],[w50,w5,w7,w6],[w49,w10,w22,w7],[w10,w22,w5,w103],[w10,w102,w7,w6],[w51,w2,w5,w104],[w2,w45,w52,w6],[w21,w45,w105,w5],[w106,w2,w45,w6],[w49,w2,w45,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_3 : LevelN true s15_T 3 s15_d_3_3 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 24 [13195472534584904541,14247717353318373560,6577180511063220474,139]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_4 : List (List Nat) := [[w98,w10,w2,w45],[w49,w10,w22,w45],[w10,w51,w21,w5],[w10,w21,w45,w99],[w10,w100,w45,w6],[w10,w102,w45,w6],[w4,w45,w1,w6],[w107,w2,w45,w6],[w98,w2,w45],[w4,w21,w45,w6],[w22,w45,w47,w5],[w49,w22,w45,w5],[w49,w22,w45],[w54,w2,w45,w6],[w21,w2,w45,w99],[w21,w45,w108,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_4 : LevelN true s15_T 3 s15_d_3_4 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 19 [13309134965489548669,12478543258960902324,9133485]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_5 : List (List Nat) := [[w21,w54,w45,w6],[w21,w45,w5,w109],[w51,w21,w45,w5],[w21,w45,w99],[w2,w110,w5,w109],[w111,w45,w5,w6],[w112,w51,w2,w5],[w49,w51,w2,w45],[w100,w2,w45,w6],[w100,w45,w6],[w48,w2,w45,w6],[w102,w45,w5,w6],[w2,w102,w45,w6],[w113,w10,w21,w2],[w10,w21,w114,w5],[w113,w10,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_5 : LevelN true s15_T 3 s15_d_3_5 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 18 [12752142661034347437,4446173507058449423,243617501037]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_6 : List (List Nat) := [[w2,w110,w52,w6],[w105,w50,w5,w6],[w21,w115,w105,w5],[w10,w102,w105,w5],[w10,w54,w11,w6],[w10,w21,w5,w38],[w10,w88,w5,w38],[w10,w21,w68,w5],[w86,w10,w4,w21],[w116,w4,w2,w6],[w10,w50,w47,w5],[w49,w10,w50,w5],[w10,w44,w5],[w116,w22,w5,w6],[w116,w2,w5,w23],[w21,w2,w101,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_6 : LevelN true s15_T 3 s15_d_3_6 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 13 [11599801153974447213,12160587357019]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_7 : List (List Nat) := [[w116,w21,w2,w5],[w10,w88,w108,w6],[w21,w117,w5,w6],[w118,w10,w54,w6],[w86,w10,w21,w54],[w10,w21,w101,w5],[w21,w101,w5],[w10,w21,w44,w5],[w116,w21,w5,w6],[w10,w116,w21,w5],[w0,w31,w5,w119],[w86,w0,w31,w23],[w0,w31,w120,w6],[w20,w0,w31,w47],[w25,w0,w2,w56],[w121,w0,w2,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_7 : LevelN true s15_T 3 s15_d_3_7 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 13 [13127990512676835163,4223201614710200]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_8 : List (List Nat) := [[w57,w31,w5,w6],[w2,w58,w5,w122],[w123,w31,w5,w6],[w124,w31,w5,w23],[w124,w2,w31,w47],[w25,w31,w5,w119],[w86,w25,w31,w23],[w25,w31,w19,w6],[w25,w31,w120,w6],[w20,w25,w31,w47],[w25,w2,w58,w47],[w107,w31,w5,w6],[w31,w5,w119],[w4,w31,w47,w6],[w86,w2,w31,w23],[w2,w31,w19,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_8 : LevelN true s15_T 3 s15_d_3_8 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 17 [15327077419078062351,5439051865865766843,123]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_9 : List (List Nat) := [[w58,w31,w5,w23],[w86,w31,w23],[w31,w19,w5,w6],[w46,w31,w5,w6],[w31,w120,w5,w6],[w31,w120,w6],[w20,w31,w47,w5],[w20,w31,w47],[w86,w21,w2,w31],[w2,w58,w5,w125],[w2,w58,w31,w47],[w2,w31,w126,w6],[w127,w128,w2,w5],[w127,w2,w31,w47],[w31,w5,w40,w6],[w31,w47,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_9 : LevelN true s15_T 3 s15_d_3_9 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 27 [14901355066422164428,1113224432119445436,14390364406015178686,34846599158661882]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_10 : List (List Nat) := [[w95,w31,w47,w6],[w86,w25,w129,w2],[w86,w60,w25,w23],[w60,w25,w19,w6],[w60,w61,w2,w6],[w25,w130,w47,w5],[w25,w130,w47],[w128,w57,w5,w6],[w131,w25,w2,w47],[w124,w61,w2,w6],[w124,w25,w2,w19],[w124,w2,w47,w132],[w62,w25,w2,w47],[w88,w62,w25,w2],[w25,w26,w40,w6],[w25,w2,w68,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_10 : LevelN true s15_T 3 s15_d_3_10 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 12 [15064537165030227067,953272536]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_11 : List (List Nat) := [[w4,w133,w5,w6],[w4,w25,w22,w47],[w25,w2,w133,w47],[w2,w133,w47,w5],[w2,w133,w47,w6],[w49,w2,w133,w5],[w86,w2,w133,w6],[w25,w22,w47,w40],[w25,w61,w2,w23],[w25,w2,w56],[w25,w121,w2,w47],[w121,w2,w47,w5],[w121,w2,w47],[w25,w2,w47,w56],[w21,w25,w61,w2],[w25,w134,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_11 : LevelN true s15_T 3 s15_d_3_11 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 14 [13695248271213796939,639246288205051060]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_12 : List (List Nat) := [[w135,w2,w47,w6],[w95,w88,w25,w6],[w0,w22,w136,w47],[w62,w1,w5,w6],[w62,w1,w5],[w39,w26,w1,w6],[w49,w26,w1,w6],[w88,w1,w5,w6],[w68,w1,w5,w6],[w4,w1,w47,w6],[w17,w1,w5,w6],[w22,w1,w47,w5],[w49,w22,w1,w5],[w54,w2,w1,w6],[w21,w1,w108,w6],[w21,w54,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_12 : LevelN true s15_T 3 s15_d_3_12 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 20 [2259542530322644751,9363767779446566777,49123878980396]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_13 : List (List Nat) := [[w54,w1,w5,w6],[w54,w1,w6],[w21,w64,w1,w5],[w65,w21,w1,w5],[w2,w64,w5,w137],[w2,w1,w52,w6],[w65,w138,w2,w5],[w2,w139,w1,w6],[w102,w1,w5,w6],[w49,w62,w15,w2],[w62,w15,w54,w2],[w2,w140,w5,w6],[w4,w141,w5,w6],[w4,w15,w22,w47],[w2,w141,w47,w5],[w49,w2,w141,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_13 : LevelN true s15_T 3 s15_d_3_13 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 19 [2293451648761443767,14463514917061083002,3048641329755570]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_14 : List (List Nat) := [[w142,w143,w2,w6],[w142,w2,w47,w5],[w0,w144,w5,w38],[w12,w145,w0,w6],[w62,w146,w0,w2],[w12,w0,w147,w6],[w148,w4,w0,w6],[w32,w102,w5,w6],[w62,w0,w5,w40],[w62,w0,w2,w139],[w8,w2,w19,w6],[w0,w54,w2,w38],[w0,w92,w5,w38],[w39,w4,w36,w6],[w69,w4,w36,w6],[w4,w0,w70,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_14 : LevelN true s15_T 3 s15_d_3_14 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 7 [17446683204480007565,17]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_15 : List (List Nat) := [[w4,w0,w67,w6],[w4,w0,w36,w71],[w4,w0,w68,w36],[w39,w4,w73,w6],[w39,w73,w0,w6],[w39,w73,w6],[w69,w4,w73,w6],[w73,w75,w0,w6],[w76,w4,w73,w6],[w77,w4,w73,w6],[w4,w72,w73,w0],[w4,w72,w0,w6],[w4,w72,w0],[w74,w4,w73,w0],[w107,w4,w0,w6],[w39,w107,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_15 : LevelN true s15_T 3 s15_d_3_15 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 36 [18095305109115370189,2252348603684560321,3527221344212303069,3599518705069801715,11898477179157216031,15647]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_16 : List (List Nat) := [[w107,w4,w6],[w12,w39,w88,w6],[w12,w39,w68,w6],[w79,w4,w6],[w12,w69,w6,w71],[w80,w12,w69,w6],[w4,w78,w0,w6],[w12,w4,w149,w6],[w150,w4,w0,w6],[w12,w151,w4,w6],[w4,w45,w31,w6],[w39,w88,w22,w5],[w86,w39,w88,w2],[w2,w152,w5,w6],[w39,w21,w5,w71],[w39,w2,w47,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_16 : LevelN true s15_T 3 s15_d_3_16 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 25 [17426640283739993359,15929779573570867040,13093059205936236303,20262009013]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_17 : List (List Nat) := [[w2,w35,w5,w6],[w39,w21,w68,w5],[w39,w2,w68,w47],[w4,w46,w5,w6],[w39,w4,w22,w47],[w86,w39,w4,w21],[w48,w4,w2,w6],[w80,w69,w22,w5],[w80,w86,w69,w2],[w4,w82,w5,w6],[w69,w5,w83,w6],[w69,w4,w22,w47],[w86,w69,w4,w21],[w84,w4,w2,w6],[w69,w85,w2,w6],[w0,w2,w153,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_17 : LevelN true s15_T 3 s15_d_3_17 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 23 [18383608995849657309,5405716410423626993,5718167387313078079,193329]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_d_3_18 : List (List Nat) := [[w4,w0,w154,w5],[w155,w4,w0,w2],[w156,w68,w5,w6],[w2,w68,w157,w6],[w4,w0,w47,w83],[w4,w21,w85,w0],[w158,w2,w5,w6],[w2,w159,w5,w6],[w143,w31,w120,w6],[w0,w55,w2,w6],[w63,w0,w5,w6],[w97,w100,w45,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3_18 : LevelN true s15_T 3 s15_d_3_18 := levelStep_fast (nl := 61) (nx := s15_x_2) (decHints s15_P 6 [17365052965374308431]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := ((((s15_d_3_0 ++ s15_d_3_1) ++ (s15_d_3_2 ++ s15_d_3_3)) ++ ((s15_d_3_4 ++ s15_d_3_5) ++ (s15_d_3_6 ++ (s15_d_3_7 ++ s15_d_3_8)))) ++ (((s15_d_3_9 ++ s15_d_3_10) ++ (s15_d_3_11 ++ (s15_d_3_12 ++ s15_d_3_13))) ++ ((s15_d_3_14 ++ s15_d_3_15) ++ (s15_d_3_16 ++ (s15_d_3_17 ++ s15_d_3_18)))))
set_option maxRecDepth 16384 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_3_0 s15_l_3_1) (LevelN_append s15_l_3_2 s15_l_3_3)) (LevelN_append (LevelN_append s15_l_3_4 s15_l_3_5) (LevelN_append s15_l_3_6 (LevelN_append s15_l_3_7 s15_l_3_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_3_9 s15_l_3_10) (LevelN_append s15_l_3_11 (LevelN_append s15_l_3_12 s15_l_3_13))) (LevelN_append (LevelN_append s15_l_3_14 s15_l_3_15) (LevelN_append s15_l_3_16 (LevelN_append s15_l_3_17 s15_l_3_18)))))
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 300 = s15_d_3.length := by decide +kernel
def s15_d_4_0 : List (List Nat) := [[w2,w45,w5,w6],[w10,w21,w5,w6],[w10,w2,w47,w5,w6],[w160,w0,w2,w5,w6],[w161,w0,w2,w5,w6],[w21,w87,w0,w5,w6],[w87,w0,w2,w47,w6],[w86,w87,w0,w2,w6],[w162,w0,w2,w5,w6],[w163,w0,w2,w5,w99],[w86,w163,w0,w2,w5],[w21,w0,w164,w5,w6],[w21,w9,w0,w5,w99],[w86,w21,w9,w0,w5],[w0,w2,w5,w165,w6],[w166,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 51 [4261121240397738786,2430285027649762412,15211472550374915249,15399121096867392512,52538304]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w100,w9,w0,w5,w6],[w167,w0,w2,w5,w6],[w9,w0,w102,w5,w6],[w168,w0,w2,w5,w6],[w13,w5,w11,w6,w23],[w2,w37,w11,w6],[w2,w31,w5,w6],[w2,w13,w47,w11,w6],[w2,w13,w5,w38,w6],[w2,w13,w5,w38],[w98,w2,w13,w5],[w39,w4,w2,w5,w6],[w88,w2,w13,w5,w6],[w2,w68,w13,w5,w6],[w4,w21,w13,w5,w6],[w4,w2,w37,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 77 [2084547031963734595,2271971411822531318,13990005108223017206,7060216074598129806,9804200988078810323,2033237278028200840,15481189183236731485,6849047]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w4,w2,w37,w6],[w4,w2,w13,w47,w6],[w86,w4,w2,w13,w6],[w2,w37,w5,w6,w23],[w86,w2,w13,w5,w23],[w2,w13,w19,w5,w6],[w54,w2,w13,w5,w6],[w21,w2,w37,w5,w6],[w21,w2,w13,w5,w99],[w86,w21,w2,w13,w5],[w2,w37,w31,w5,w6],[w39,w2,w37,w5,w6],[w2,w93,w37,w5,w6],[w2,w37,w5,w6,w42],[w94,w2,w37,w5,w6],[w43,w2,w37,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 73 [7883182785804706408,3277350825513058331,1138478116042162422,4289065942404538828,1220476531063459693,11251875269995101531,14120721006397838065,17881594459271134735,64642]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_3 : List (List Nat) := [[w2,w37,w47,w5,w6],[w2,w37,w47,w6],[w49,w2,w37,w5,w6],[w86,w2,w37,w6],[w2,w13,w5,w40,w6],[w13,w47,w5,w40,w6],[w13,w5,w40,w6],[w95,w13,w47,w5,w6],[w100,w2,w13,w5,w6],[w100,w13,w5,w6],[w2,w91,w5,w6],[w2,w102,w13,w5,w6],[w2,w96,w13,w5,w6],[w2,w90,w5,w6],[w0,w2,w45,w11,w6],[w4,w0,w2,w45,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 95 [17879273966762755725,8282723023251386257,7748962721611876604,2283060762425167672,1279524906498575368,17422897523877593537,1769836044937798034,9870626082531300337,18434974356223234692,36983720649232]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_4 : List (List Nat) := [[w0,w22,w45,w5,w6],[w21,w0,w45,w5,w6],[w0,w2,w110,w5,w6],[w51,w0,w2,w5,w6],[w0,w2,w45,w6,w99],[w49,w0,w2,w45,w6],[w0,w2,w105,w5,w23],[w21,w0,w2,w105,w5],[w106,w0,w2,w5,w6],[w0,w2,w105,w47,w5],[w49,w0,w2,w105,w5],[w10,w0,w2,w5,w38],[w98,w10,w0,w2,w5],[w10,w0,w22,w47,w5],[w49,w10,w0,w22,w5],[w10,w21,w0,w5,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_4 : LevelN true s15_T 4 s15_d_4_4 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 41 [2427442347627044528,1282138241928256689,1950405126852239309,17359901360945057041,597799051709729]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_5 : List (List Nat) := [[w86,w10,w21,w0,w5],[w0,w2,w5,w169,w6],[w0,w2,w101,w5,w6],[w10,w100,w0,w5,w6],[w170,w0,w2,w5,w6],[w10,w0,w102,w5,w6],[w116,w0,w2,w5,w6],[w39,w22,w5,w6],[w39,w2,w5,w6,w23],[w39,w21,w2,w5,w6],[w39,w21,w5,w6],[w39,w2,w47,w5,w6],[w39,w2,w47,w6],[w49,w39,w2,w5,w6],[w86,w39,w2,w6],[w10,w4,w2,w7,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_5 : LevelN true s15_T 4 s15_d_4_5 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 87 [13399338231055236284,153158805208821792,13150154805155711794,16284206195753820403,12974698113399733115,6580029963665588451,13745464491860024667,5833485463426740705,14644896245599375155,17663084722246073919,32313957696]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_6 : List (List Nat) := [[w10,w22,w5,w7,w6],[w10,w21,w5,w7,w6],[w49,w10,w2,w7,w6],[w10,w2,w5,w103,w6],[w2,w45,w5,w6,w104],[w2,w45,w105,w5,w6],[w10,w2,w45,w11,w6],[w10,w4,w2,w45,w6],[w10,w22,w45,w5,w6],[w10,w21,w45,w5,w6],[w10,w2,w110,w5,w6],[w10,w51,w2,w5,w6],[w10,w2,w45,w6,w99],[w49,w10,w2,w45,w6],[w2,w45,w1,w5,w6],[w2,w45,w11,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_6 : LevelN true s15_T 4 s15_d_4_6 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 70 [5023418986614717231,2251784389143842651,14553103988050688455,2447125976387482435,5714117105599970992,6120696444142421749,10021194289879385841,17541861737106832431,936180310838]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_7 : List (List Nat) := [[w4,w2,w45,w5,w6],[w4,w2,w45,w6],[w22,w45,w5,w6],[w2,w45,w5,w6,w23],[w21,w2,w45,w5,w6],[w21,w45,w5,w6],[w2,w110,w45,w5,w6],[w2,w45,w5,w6,w109],[w112,w2,w45,w5,w6],[w51,w2,w45,w5,w6],[w2,w45,w47,w5,w6],[w2,w45,w6,w99],[w49,w2,w45,w5,w6],[w49,w2,w45,w6],[w10,w21,w2,w5,w104],[w10,w21,w5,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_7 : LevelN true s15_T 4 s15_d_4_7 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 113 [8315044284161254162,10035980310634461007,4085762585427228751,18108924586941332047,6627608286499403606,12617737010979557259,13923072514133846512,18212450322783154041,3390800518728003370,18387969882378795197,9581131076812927846,15217971797388397363,17302318557921867962,8018012919326587683,7]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_8 : List (List Nat) := [[w10,w2,w47,w5,w104],[w10,w2,w52,w5,w6],[w10,w2,w52,w6],[w113,w10,w2,w6],[w10,w22,w105,w5,w6],[w10,w2,w105,w5,w23],[w10,w21,w2,w105,w5],[w10,w21,w105,w5,w6],[w10,w21,w105,w5],[w106,w10,w2,w5,w6],[w10,w2,w105,w47,w5],[w49,w10,w2,w105,w5],[w10,w21,w5,w11,w6],[w10,w2,w47,w11,w6],[w10,w2,w5,w38,w6],[w10,w2,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_8 : LevelN true s15_T 4 s15_d_4_8 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 78 [13813015248486244785,17602542474124081905,1005343166011208739,10876232974610968866,13932829931147080772,3453400108712021768,12916142631580023628,11665348687032240641,2927]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_9 : List (List Nat) := [[w98,w10,w2,w5],[w10,w88,w2,w5,w6],[w10,w2,w68,w5,w6],[w10,w4,w21,w5,w6],[w10,w4,w2,w47,w6],[w86,w10,w4,w2,w6],[w10,w50,w5,w6],[w10,w22,w47,w5,w6],[w10,w22,w47,w5],[w49,w10,w22,w5],[w86,w10,w22,w5,w6],[w86,w10,w2,w5,w23],[w10,w2,w19,w5,w6],[w10,w54,w2,w5,w6],[w10,w21,w2,w5,w99],[w86,w10,w21,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_9 : LevelN true s15_T 4 s15_d_4_9 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 92 [11474995050397516612,3985469358222749613,5402630820356899828,8064798711500586800,16497866309739278888,16881455973487672010,18157663003848950849,17964723623452343583,2282603026570734426,13433961319920367029,17298131601316631290,88038208]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_10 : List (List Nat) := [[w10,w21,w115,w5,w6],[w10,w88,w21,w5,w6],[w10,w21,w5,w108,w6],[w118,w10,w21,w5,w6],[w10,w21,w54,w5,w6],[w10,w21,w47,w5,w6],[w10,w21,w5,w99],[w86,w10,w21,w5,w6],[w86,w10,w21,w5],[w10,w2,w5,w169,w6],[w10,w2,w5,w40,w6],[w10,w2,w101,w5,w6],[w2,w101,w5,w6],[w10,w100,w2,w5,w6],[w10,w100,w5,w6],[w10,w170,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_10 : LevelN true s15_T 4 s15_d_4_10 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 101 [5737690670668803876,4295031458616487755,336386741044114239,6559194776775750239,16134723958694235215,12731921637183541152,6582885027102870995,17358480515849274368,2358183182616026917,17647060795527411631,2527355162382690829,2540046885204210562,0]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_11 : List (List Nat) := [[w10,w2,w102,w5,w6],[w10,w102,w5,w6],[w10,w116,w2,w5,w6],[w116,w2,w5,w6],[w10,w2,w96,w5,w6],[w0,w26,w31,w5,w6],[w4,w0,w31,w5,w6],[w0,w31,w5,w6,w23],[w20,w0,w31,w5,w6],[w0,w2,w58,w5,w6],[w128,w0,w2,w5,w6],[w0,w2,w31,w47,w6],[w86,w0,w2,w31,w6],[w0,w2,w123,w5,w6],[w124,w0,w2,w5,w23],[w21,w124,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_11 : LevelN true s15_T 4 s15_d_4_11 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 72 [17316183277539340607,4901054109123100454,14637291485636899931,17653388550805074225,17794023991786123487,9158068403577098273,9158944207695326898,16624688959834946]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_12 : List (List Nat) := [[w124,w0,w2,w47,w5],[w49,w124,w0,w2,w5],[w25,w0,w2,w5,w119],[w62,w25,w0,w2,w5],[w0,w2,w133,w5,w6],[w25,w0,w22,w2,w47],[w171,w0,w2,w5,w6],[w86,w25,w0,w2,w23],[w25,w0,w2,w19,w6],[w121,w0,w2,w5,w6],[w25,w0,w2,w120,w6],[w20,w25,w0,w2,w47],[w0,w172,w2,w5,w6],[w86,w21,w25,w0,w2],[w2,w31,w5,w6,w122],[w124,w2,w31,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_12 : LevelN true s15_T 4 s15_d_4_12 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 52 [12614423685658385170,1928871874786976728,11677253433937097599,17545913037969947055,17848024553302651175,7397998619861770083,14481603320]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_13 : List (List Nat) := [[w25,w26,w31,w5,w6],[w4,w25,w31,w5,w6],[w25,w31,w5,w6,w23],[w20,w25,w31,w5,w6],[w25,w2,w58,w5,w6],[w128,w25,w2,w5,w6],[w25,w2,w31,w47,w6],[w86,w25,w2,w31,w6],[w26,w31,w5,w6],[w4,w2,w31,w5,w6],[w4,w31,w5,w6],[w2,w31,w5,w6,w23],[w31,w5,w6,w23],[w20,w31,w5,w6],[w21,w2,w31,w5,w6],[w2,w58,w31,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_13 : LevelN true s15_T 4 s15_d_4_13 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 96 [17373672931167782897,16967301150406967109,10095728444741193206,5043102188230407007,2406705573283678963,17775980097642239590,13510669687749765235,9165660581828997399,7404477985994106812,17851617442499888118,18353884128686799733,2516484023]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_14 : List (List Nat) := [[w2,w31,w5,w6,w125],[w127,w2,w31,w5,w6],[w128,w2,w31,w5,w6],[w2,w31,w47,w5,w6],[w2,w31,w47,w6],[w49,w2,w31,w5,w6],[w86,w2,w31,w6],[w25,w129,w2,w5,w6],[w4,w60,w25,w5,w6],[w60,w25,w5,w6,w23],[w60,w25,w2,w47,w6],[w86,w60,w25,w2,w6],[w21,w25,w2,w5,w122],[w25,w130,w5,w6],[w57,w25,w2,w5,w6],[w57,w25,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_14 : LevelN true s15_T 4 s15_d_4_14 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 89 [13740308089799177791,18424010205965581047,1953303012645795575,8884330254337699983,17040328517265782623,17850439108967721083,8895596346734508850,10308260074501070651,820694883395120002,12938608314981804902,4263769425418588850,3803427887]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_15 : List (List Nat) := [[w25,w2,w47,w5,w122],[w25,w2,w47,w122],[w25,w2,w123,w5,w6],[w86,w124,w25,w2,w6],[w124,w25,w2,w5,w23],[w21,w124,w25,w2,w5],[w124,w25,w2,w47,w5],[w124,w25,w2,w47,w6],[w124,w25,w2,w47],[w49,w124,w25,w2,w5],[w25,w2,w5,w119],[w62,w25,w2,w5,w6],[w62,w25,w2,w5],[w21,w25,w26,w5,w6],[w25,w26,w2,w47,w6],[w88,w25,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_15 : LevelN true s15_T 4 s15_d_4_15 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 81 [4103540890066466289,4161795532991179595,1994861311281729010,5490471939727234239,17517677961538116395,16076462759098653493,8696281924865882144,818512415585002166,7713306320117906790,3179070176045851]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_16 : List (List Nat) := [[w25,w2,w68,w5,w6],[w4,w25,w22,w5,w6],[w4,w21,w25,w5,w6],[w4,w25,w2,w47,w6],[w25,w2,w133,w5,w6],[w2,w133,w5,w6],[w17,w25,w2,w5,w6],[w21,w25,w2,w5,w6],[w25,w22,w2,w47,w5],[w25,w22,w2,w47,w6],[w25,w22,w2,w47],[w49,w25,w22,w2,w5],[w86,w25,w22,w2,w6],[w171,w25,w2,w5,w6],[w86,w25,w2,w23],[w25,w2,w19,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_16 : LevelN true s15_T 4 s15_d_4_16 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 93 [4350255960750502301,8356023575117869883,16938433745411032566,13694868288666233846,12948440190498502847,14264222947383053808,13240384078386149567,3840245853914317540,2296288204593347263,12907525575813100733,17433679537002974717,839346419922468677,941326368555]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_17 : List (List Nat) := [[w25,w2,w19,w6],[w25,w121,w2,w5,w6],[w121,w2,w5,w6],[w25,w2,w120,w5,w6],[w25,w2,w120,w6],[w20,w25,w2,w47,w5],[w20,w25,w2,w47],[w25,w172,w2,w5,w6],[w25,w54,w2,w5,w6],[w21,w25,w2,w47,w6],[w86,w21,w25,w2,w6],[w86,w21,w25,w2],[w25,w2,w5,w40,w6],[w25,w2,w47,w132,w6],[w25,w134,w2,w47,w6],[w25,w2,w47,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_17 : LevelN true s15_T 4 s15_d_4_17 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 107 [3108074125057848703,12876269298791003327,7066635939352731453,17488586620292178143,9183429249748127501,1957771860467146598,13784351825387785715,17721909923627863547,5425559870008925965,13046729533078315231,823892585045212624,4682556551086156555,1962921505477621263,5256183120490532338,13104256642789735615,4]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_18 : List (List Nat) := [[w95,w25,w2,w47,w6],[w88,w25,w2,w47,w6],[w25,w2,w102,w5,w6],[w25,w2,w47,w6],[w25,w61,w2,w6],[w0,w22,w136,w5,w6],[w21,w0,w136,w5,w6],[w0,w2,w173,w5,w6],[w174,w0,w2,w5,w6],[w0,w2,w136,w47,w6],[w0,w2,w5,w175,w6],[w0,w22,w2,w5,w176],[w20,w0,w2,w5,w176],[w0,w2,w177,w5,w6],[w29,w0,w22,w2,w47],[w0,w2,w5,w178,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_18 : LevelN true s15_T 4 s15_d_4_18 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 55 [17929075630611689695,3967402836099025883,16378267049654361068,17447473683200801969,12820611342631112461,17001565453630222515,13784131885848244508,2766]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_19 : List (List Nat) := [[w29,w0,w2,w19,w6],[w179,w0,w2,w5,w6],[w29,w0,w2,w120,w6],[w20,w29,w0,w2,w47],[w180,w0,w2,w5,w6],[w0,w2,w47,w181,w6],[w26,w1,w5,w6],[w4,w2,w1,w5,w6],[w4,w1,w5,w6],[w22,w1,w5,w6],[w2,w1,w5,w6,w23],[w21,w2,w1,w5,w6],[w21,w1,w5,w6],[w39,w2,w1,w5,w6],[w2,w64,w1,w5,w6],[w2,w1,w5,w6,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_19 : LevelN true s15_T 4 s15_d_4_19 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 76 [11489539494783226411,14919858152508191610,2825748109138852851,2086122037840180082,10333398787433836403,2483520736497507831,2159196605249354047,2158269614285512576,18156479282061369248,17995260271041311345,49181]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_20 : List (List Nat) := [[w65,w2,w1,w5,w6],[w138,w2,w1,w5,w6],[w2,w1,w47,w5,w6],[w49,w2,w1,w5,w6],[w15,w2,w5,w119],[w62,w15,w2,w5,w6],[w62,w15,w2,w5],[w21,w15,w26,w5,w6],[w49,w15,w26,w2,w6],[w88,w15,w2,w5,w6],[w15,w2,w68,w5,w6],[w4,w15,w22,w5,w6],[w4,w21,w15,w5,w6],[w4,w15,w2,w47,w6],[w2,w141,w5,w6],[w17,w15,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_20 : LevelN true s15_T 4 s15_d_4_20 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 82 [2160322507035243378,9079784546143255776,80486139044886847,8590814209354173943,846410591320369327,14919852984479299727,3173731982269365623,4552204127269085067,4692177017274043641,2087166687235516659,1258546217829443831,202400785298231775]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_21 : List (List Nat) := [[w15,w22,w2,w47,w5],[w49,w15,w22,w2,w5],[w15,w2,w19,w5,w6],[w142,w2,w5,w6],[w15,w2,w120,w5,w6],[w15,w2,w120,w6],[w20,w15,w2,w47,w5],[w21,w15,w2,w108,w6],[w21,w15,w54,w2,w6],[w15,w54,w2,w5,w6],[w15,w54,w2,w6],[w15,w2,w5,w40,w6],[w15,w2,w102,w5,w6],[w0,w144,w5,w11,w6],[w12,w0,w144,w5,w6],[w0,w22,w144,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_21 : LevelN true s15_T 4 s15_d_4_21 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 71 [840188835982086623,8267152338326065631,17710255004920541474,8507712520077480221,16081311097903243100,9231806398599083521,134893527163252919,2066498676417749705,1287766380174712307,4212887322]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_22 : List (List Nat) := [[w21,w0,w144,w5,w6],[w0,w2,w182,w5,w6],[w145,w0,w2,w5,w6],[w0,w2,w183,w5,w6],[w146,w0,w26,w2,w6],[w12,w146,w0,w2,w6],[w146,w0,w2,w47,w6],[w86,w146,w0,w2,w6],[w0,w2,w184,w5,w6],[w62,w185,w0,w2,w5],[w186,w0,w2,w5,w6],[w185,w0,w2,w5,w38],[w0,w187,w2,w5,w6],[w12,w4,w185,w0,w6],[w0,w147,w2,w5,w6],[w0,w26,w188,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_22 : LevelN true s15_T 4 s15_d_4_22 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 34 [1287768989584458018,12826957685096943388,2497828593657257456,2094700637634499039,4]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_23 : List (List Nat) := [[w4,w0,w188,w5,w6],[w0,w189,w2,w5,w6],[w190,w0,w2,w5,w6],[w0,w2,w5,w191,w6],[w0,w2,w192,w11,w6],[w4,w0,w2,w192,w6],[w0,w193,w2,w5,w6],[w194,w62,w0,w2,w5],[w0,w2,w5,w195,w6],[w194,w0,w2,w5,w38],[w148,w0,w2,w5,w6],[w194,w12,w4,w0,w6],[w196,w0,w2,w5,w6],[w32,w21,w5,w6],[w32,w2,w47,w5,w6],[w49,w32,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_23 : LevelN true s15_T 4 s15_d_4_23 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 37 [90408563904357137,16221400785569914912,11652419378523386384,736772428255]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_24 : List (List Nat) := [[w88,w0,w2,w5,w6],[w0,w2,w68,w5,w6],[w4,w21,w0,w5,w6],[w4,w0,w2,w47,w6],[w0,w54,w2,w5,w6],[w62,w0,w2,w47,w5],[w49,w62,w0,w2,w5],[w197,w62,w0,w2,w5],[w62,w198,w0,w2,w5],[w88,w62,w0,w2,w5],[w62,w0,w54,w2,w5],[w21,w0,w5,w199,w6],[w0,w26,w5,w40,w6],[w0,w26,w102,w5,w6],[w8,w2,w5,w6,w23],[w21,w8,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_24 : LevelN true s15_T 4 s15_d_4_24 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 34 [200973249523462930,2440682206038804722,6409115507915475185,16130622069890038927,188428833]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_25 : List (List Nat) := [[w8,w2,w47,w6],[w0,w2,w19,w11,w6],[w0,w2,w5,w38,w23],[w0,w2,w5,w40,w6],[w0,w54,w2,w11,w6],[w21,w0,w2,w5,w38],[w200,w0,w2,w47,w6],[w201,w0,w2,w5,w38],[w202,w0,w2,w5,w38],[w0,w2,w5,w38,w40],[w88,w0,w2,w5,w38],[w4,w0,w36,w6],[w4,w73,w0,w6],[w12,w39,w4,w0,w6],[w12,w39,w4,w6],[w12,w69,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_25 : LevelN true s15_T 4 s15_d_4_25 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 70 [4765335292134235116,10365298616963374317,17946743505481318189,17735702351345053656,2440830180417040925,2440882956991929866,224616077393534461,17524032966994506207,3593675643652358941,3593710819097058806,5917153569206030136,3593623461377406749,3591094996652121979,906741166559]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_26 : List (List Nat) := [[w12,w4,w75,w0,w6],[w12,w88,w4,w0,w6],[w12,w4,w0,w6,w71],[w80,w12,w4,w0,w6],[w12,w4,w0,w68,w6],[w39,w4,w31,w5,w6],[w39,w4,w2,w45,w6],[w39,w88,w2,w5,w6],[w39,w2,w5,w6,w71],[w80,w39,w2,w5,w6],[w39,w2,w68,w5,w6],[w39,w4,w22,w5,w6],[w39,w4,w21,w5,w6],[w39,w4,w2,w47,w6],[w86,w39,w4,w2,w6],[w69,w88,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_26 : LevelN true s15_T 4 s15_d_4_26 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 74 [18343071336525406687,18172551652638233117,15212590751253732771,14924358493369486576,11522726934508309751,3023395153222769136,13236940707566571318,4125824994028822008,17512800978975998431,17551686575660158892,17772362988274532153,17554778426500571052,740056467]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_27 : List (List Nat) := [[w69,w2,w5,w6,w71],[w80,w69,w2,w5,w6],[w69,w2,w68,w5,w6],[w69,w4,w22,w5,w6],[w69,w4,w21,w5,w6],[w69,w4,w2,w47,w6],[w86,w69,w4,w2,w6],[w4,w0,w5,w40,w6],[w4,w0,w54,w2,w6],[w88,w0,w2,w5,w71],[w88,w0,w2,w68,w5],[w88,w4,w0,w22,w5],[w86,w88,w4,w0,w2],[w88,w0,w5,w40,w6],[w88,w0,w54,w2,w6],[w4,w149,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_27 : LevelN true s15_T 4 s15_d_4_27 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 59 [3593723807081710047,4746526807936998909,16126534936264351989,15922624726394961729,17677155521182945051,2435831383918601501,8439176910619819440,2422896607484685106,10744338]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_28 : List (List Nat) := [[w4,w21,w0,w5,w71],[w4,w0,w2,w47,w71],[w4,w0,w102,w5,w6],[w4,w0,w2,w19,w6],[w80,w0,w2,w68,w5],[w80,w4,w0,w22,w5],[w80,w86,w4,w0,w2],[w151,w4,w2,w5,w6],[w4,w21,w0,w68,w5],[w4,w0,w2,w68,w47],[w2,w68,w203,w5,w6],[w151,w2,w68,w5,w6],[w0,w2,w68,w5,w23],[w21,w0,w2,w68,w5],[w0,w2,w68,w47,w5],[w49,w0,w2,w68,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_28 : LevelN true s15_T 4 s15_d_4_28 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 42 [16116640389906952863,11539083210213357905,17590491169219367391,2431093535803563947,4746525263057637240,4551500259898023850,11692276]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_29 : List (List Nat) := [[w4,w0,w5,w83,w6],[w4,w0,w22,w47,w5],[w4,w0,w22,w47,w6],[w4,w0,w22,w47],[w49,w4,w0,w22,w5],[w86,w4,w0,w22,w6],[w86,w4,w0,w2,w23],[w86,w4,w21,w0,w2],[w4,w21,w0,w108,w6],[w4,w21,w0,w54,w6],[w4,w21,w0,w47,w6],[w86,w4,w21,w0,w6],[w86,w4,w21,w0],[w4,w0,w47,w40,w6],[w95,w4,w0,w47,w6],[w4,w85,w0,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_29 : LevelN true s15_T 4 s15_d_4_29 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 77 [14263479721581808847,12442584029024434831,5380765675910984735,16283331603089536426,9025477539079888907,13402801500136342847,12685885743781761792,14830178732389384416,2157231170217433867,213]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_30 : List (List Nat) := [[w2,w204,w5,w6],[w205,w2,w47,w5,w6],[w86,w205,w2,w5,w6],[w206,w17,w2,w5,w6],[w207,w17,w2,w5,w6],[w17,w0,w2,w47,w6],[w86,w17,w0,w2,w6],[w0,w22,w5,w40,w6],[w0,w22,w47,w5,w40],[w0,w2,w44,w5],[w208,w22,w2,w5,w6],[w0,w22,w96,w5,w6],[w0,w2,w56,w5],[w209,w2,w5,w6],[w143,w2,w120,w5,w6],[w210,w2,w120,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_30 : LevelN true s15_T 4 s15_d_4_30 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 61 [5899464323026220834,12691625529052416798,12331412934519157196,16072128032482049135,18281095684506197841,1234631345546403597,418533078471]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_31 : List (List Nat) := [[w143,w0,w2,w120,w6],[w143,w2,w120,w6],[w211,w0,w2,w120,w6],[w210,w2,w120,w6],[w0,w2,w47,w56,w5],[w21,w0,w2,w212,w6],[w21,w0,w2,w139,w6],[w21,w0,w5,w40,w6],[w88,w0,w2,w108,w6],[w21,w213,w2,w5,w6],[w21,w214,w2,w5,w6],[w21,w0,w96,w5,w6],[w118,w0,w54,w2,w6],[w86,w21,w0,w54,w2],[w0,w54,w2,w47,w6],[w86,w0,w54,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_31 : LevelN true s15_T 4 s15_d_4_31 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 45 [7347066567993000319,8605448369122205542,4266139260589403743,12972039704368361772,10310461325413917616,3033360438781]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_32 : List (List Nat) := [[w21,w0,w2,w44,w5],[w21,w208,w2,w5,w6],[w0,w92,w47,w5,w6],[w215,w0,w47,w5,w6],[w216,w2,w47,w5,w6],[w0,w134,w5,w40,w6],[w217,w2,w47,w5,w6],[w95,w88,w0,w5,w6],[w2,w218,w5,w6],[w97,w100,w2,w5,w6],[w219,w100,w2,w5,w6],[w97,w100,w0,w5,w6],[w97,w100,w5,w6],[w219,w100,w5,w6],[w100,w220,w0,w5,w6],[w2,w221,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_32 : LevelN true s15_T 4 s15_d_4_32 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 56 [1016425673087651316,11654347329602633500,2952991440771375583,4824532854961672952,3766402314787484472,8901383599933633583,8827]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_33 : List (List Nat) := [[w2,w96,w222,w5,w6],[w223,w2,w96,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_33 : LevelN true s15_T 4 s15_d_4_33 := levelStep_fast (nl := 300) (nx := s15_x_3) (decHints s15_P 5 [42606355]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_4 : List (List Nat) := (((((s15_d_4_0 ++ s15_d_4_1) ++ (s15_d_4_2 ++ s15_d_4_3)) ++ ((s15_d_4_4 ++ s15_d_4_5) ++ (s15_d_4_6 ++ s15_d_4_7))) ++ (((s15_d_4_8 ++ s15_d_4_9) ++ (s15_d_4_10 ++ s15_d_4_11)) ++ ((s15_d_4_12 ++ s15_d_4_13) ++ (s15_d_4_14 ++ (s15_d_4_15 ++ s15_d_4_16))))) ++ ((((s15_d_4_17 ++ s15_d_4_18) ++ (s15_d_4_19 ++ s15_d_4_20)) ++ ((s15_d_4_21 ++ s15_d_4_22) ++ (s15_d_4_23 ++ s15_d_4_24))) ++ (((s15_d_4_25 ++ s15_d_4_26) ++ (s15_d_4_27 ++ s15_d_4_28)) ++ ((s15_d_4_29 ++ s15_d_4_30) ++ (s15_d_4_31 ++ (s15_d_4_32 ++ s15_d_4_33))))))
set_option maxRecDepth 16384 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_4_0 s15_l_4_1) (LevelN_append s15_l_4_2 s15_l_4_3)) (LevelN_append (LevelN_append s15_l_4_4 s15_l_4_5) (LevelN_append s15_l_4_6 s15_l_4_7))) (LevelN_append (LevelN_append (LevelN_append s15_l_4_8 s15_l_4_9) (LevelN_append s15_l_4_10 s15_l_4_11)) (LevelN_append (LevelN_append s15_l_4_12 s15_l_4_13) (LevelN_append s15_l_4_14 (LevelN_append s15_l_4_15 s15_l_4_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_4_17 s15_l_4_18) (LevelN_append s15_l_4_19 s15_l_4_20)) (LevelN_append (LevelN_append s15_l_4_21 s15_l_4_22) (LevelN_append s15_l_4_23 s15_l_4_24))) (LevelN_append (LevelN_append (LevelN_append s15_l_4_25 s15_l_4_26) (LevelN_append s15_l_4_27 s15_l_4_28)) (LevelN_append (LevelN_append s15_l_4_29 s15_l_4_30) (LevelN_append s15_l_4_31 (LevelN_append s15_l_4_32 s15_l_4_33))))))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 530 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w10,w2,w5,w6],[w87,w0,w2,w5,w6],[w163,w0,w2,w5,w6],[w21,w9,w0,w5,w6],[w9,w0,w2,w47,w5,w6],[w9,w0,w2,w5,w6,w99],[w49,w9,w0,w2,w5,w6],[w86,w9,w0,w2,w5,w6],[w2,w13,w5,w11,w6],[w4,w2,w13,w5,w6],[w2,w13,w5,w6,w23],[w21,w2,w13,w5,w6],[w2,w37,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 269 [967713037625463330,149229781447295789,2166237121343193120,2458622414984052923,1288188867833364513,2351150719563731355,4252631631786606594,6832155180322876827,7129251387252258831,18231895038113115425,17019967224362871616,576470375140651513,9856269688219107576,4578156342660960957,18160915237036389116,13815020605611422225,13267356047161487615,4585222679324234235,18424502250560764941,16118966069434793122,2454737776746693116,980377348707224987,1052472252860236272,3600272901405801247,3416314096282302561,2292882099862118250,15587231268168749566,13]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w2,w13,w47,w5,w6],[w2,w13,w5,w6,w99],[w49,w2,w13,w5,w6],[w86,w2,w13,w5,w6],[w0,w2,w45,w5,w6],[w0,w2,w105,w5,w6],[w10,w0,w2,w5,w11,w6],[w10,w4,w0,w2,w5,w6],[w10,w0,w22,w5,w6],[w10,w0,w2,w5,w6,w23],[w10,w21,w0,w2,w5,w6],[w10,w21,w0,w5,w6],[w10,w0,w2,w47,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 308 [17357989034238962477,2790729973004554418,12819131366695678571,18130710329771458767,10322126234397969183,10356071495944341976,2453353151219633182,18427235183488662284,211945748232539216,9839414436847323144,5530979844571317099,2379899249022111192,11245823694305624323,14047658662103357889,501101664439435103,2310419184597004655,17748439978587987393,17820481878314274614,2387343351402001222,2030932194654913776,17725799706741420322,14897290398260011076,15202550607195164349,4260723264606790900,698077876107944225,4270806283931786016,266321175053548356,17993080876115276720,12805228108434468788,17415897024778686353,164]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w10,w0,w2,w5,w6,w99],[w49,w10,w0,w2,w5,w6],[w86,w10,w0,w2,w5,w6],[w39,w2,w5,w6],[w10,w2,w5,w7,w6],[w10,w2,w45,w5,w6],[w2,w45,w5,w6],[w10,w2,w5,w6,w104],[w10,w2,w105,w5,w6],[w10,w2,w5,w11,w6],[w10,w4,w2,w5,w6],[w10,w22,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 306 [2387362974302017267,2454814392732027727,17349113995664038641,14108390190933012946,1639622324161297588,17731514162603046430,3620666772148350962,8013807073610964303,8012212078078198279,3535661728870427897,8007435544934412561,5642747871758337019,3663387317066792180,8097459983424385692,1231645600703182511,17343608430073389279,9158052796596951821,4905578992995643698,2603116046469838836,3763513169656366655,1386849328279173876,17499897574770872596,5721811778580807477,10145194335243072318,2387244145484165936,4539722914478546979,4287219288807830327,18428935471545589697,17293875757792378742,18266351612081423410,18316116653542629251,6864870576633146170,9170602038731292163,38398]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w10,w2,w5,w6,w23],[w10,w21,w2,w5,w6],[w10,w21,w5,w6],[w10,w2,w47,w5,w6],[w10,w2,w5,w6,w99],[w49,w10,w2,w5,w6],[w86,w10,w2,w5,w6],[w0,w2,w31,w5,w6],[w124,w0,w2,w5,w6],[w25,w0,w26,w2,w5,w6],[w4,w25,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 317 [1302806110961594428,18086085846536290306,18387926463988892483,17524402270428692261,4611923445661302795,2941096001319960320,12626834373249542580,9176071712150354676,720287395945462,7727036488970357599,4547479973003129195,612318023077532656,6892828996924277951,3765910083615753719,3544623125313566877,5728372331147824625,3859362500185359247,13781037300709596724,13890001561859704310,2878221665575052272,4842571262363159284,17298664535077928753,17567280743790609291,10370375280101635028,1783729137559481328,9323033045362611729,16000710139745933505,17437973976095390143,16086591768887566093,17356592662010664176,13912957432765660149,18212397523779275796,16000711210471231245,6625041256462553616,412934507082088993]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w25,w0,w22,w2,w5,w6],[w25,w0,w2,w5,w6,w23],[w20,w25,w0,w2,w5,w6],[w21,w25,w0,w2,w5,w6],[w25,w0,w2,w47,w5,w6],[w25,w0,w2,w47,w6],[w49,w25,w0,w2,w5,w6],[w86,w25,w0,w2,w6],[w25,w2,w31,w5,w6],[w2,w31,w5,w6],[w60,w25,w2,w5,w6],[w25,w2,w5,w6,w122],[w124,w25,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 294 [7066744506591153648,17356662596383530219,17443026086284694550,1306343083391111059,8715079910002994421,12687239503312592369,2395063652064214931,1975709289549789473,12833920892244440427,1975702665452790822,12804414483110959979,2399388977400820150,15351887071271854354,17523987509147749433,5533601003071033101,16230121207403072715,16075037977650225506,17942868131771913985,2157843431271931933,16149342023301409728,7494304197607621087,1287802023212284047,7503576838941871972,2159495672697320076,10093094225476444049,2004504332200645087,7057455034193294113,16096183788231880977,1860292318387040801,13133092391583034142,3126094034474507762,13340188948315972063,12760152613814215346,5507059979353191954,8078878367582843682,18168047636210338833,16136993392149123613,6386937098289]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w25,w26,w2,w5,w6],[w4,w25,w2,w5,w6],[w25,w22,w2,w5,w6],[w25,w2,w5,w6,w23],[w20,w25,w2,w5,w6],[w21,w25,w2,w5,w6],[w25,w2,w47,w5,w6],[w25,w2,w47,w6],[w49,w25,w2,w5,w6],[w86,w25,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 313 [16098118925885187617,3127281770341752849,3593647231445643743,3593682415817806692,7364249794561309782,134970678493492943,13527626906661259513,12906753100667500086,1593484678821699349,3919958850185115238,13180055493581938163,11496836417269397090,16082668703927179760,12953409304468321297,7296358142701608434,3160135144127510059,3114311569091916447,2159829923968471731,2158971559800301220,10334355827949490100,12943111572903097962,17590480887301283314,17525422784272728543,17506536364395161276,2440742219569280623,17489213961085853181,10325061586897278237,17640436373295006715,3593710835189867037,4174909283611047254,16076536971105875243,2157575084923813377,12856399408360528674,18384220463411622577,16101808986505806621,3138155511302453329,1537158066380857131,17666322515667935522,868108398009201621,3687088041634160427,6869488425878025557,18212013596636740797,11483330994488840148,20825640012477105]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w25,w2,w5,w6],[w0,w2,w136,w5,w6],[w0,w2,w5,w176,w6],[w29,w0,w22,w2,w5,w6],[w29,w0,w2,w5,w6,w23],[w20,w29,w0,w2,w5,w6],[w29,w21,w0,w2,w5,w6],[w29,w0,w2,w47,w6],[w2,w1,w5,w6],[w15,w26,w2,w5,w6],[w4,w15,w2,w5,w6],[w15,w22,w2,w5,w6],[w15,w2,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 287 [3702487905375206673,6004377979209526117,12763501698314279857,1031851896068059419,17321371129106788386,1302128192109483549,2157331831956037377,1239374071110688566,10436280628489084678,3127219970986172895,4062774472537403713,11969990643533880816,2157705936257539910,16509626957602615750,7052590775530468272,1975748547948163505,2464513660905709346,16138119245289611122,17809236174294708337,3705572938789893917,8583287433772495327,4211392966704001503,1329244110233235935,8301995001879852956,2159331374867969979,8205408109140762583,2291120736162668383,17709773873248416545,512846728420599837,17546551172724494011,16104241515053664285,8174560529959298689,13220349636590923207,9358329789657767801,12953410747586059768,14365484189474866114,14098551609130076597,30517]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w20,w15,w2,w5,w6],[w21,w15,w2,w5,w6],[w15,w2,w47,w5,w6],[w49,w15,w2,w5,w6],[w0,w2,w144,w5,w6],[w146,w0,w2,w5,w6],[w185,w0,w26,w2,w5,w6],[w185,w0,w2,w5,w11,w6],[w12,w185,w0,w2,w5,w6],[w4,w185,w0,w2,w5,w6],[w185,w0,w22,w2,w5,w6],[w21,w185,w0,w2,w5,w6],[w185,w0,w2,w47,w5,w6],[w86,w185,w0,w2,w5,w6],[w0,w2,w188,w5,w6],[w0,w2,w192,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 301 [16655006004629614450,9043755577325860145,2158850911956334396,16085833303339457768,656948662636507521,16112603110327816671,13420461474663232369,6662092547711433145,12856553308293215687,16102258442174378278,17690666352452268945,3688665585549281309,14164347984057349573,13892322679008746613,9358287069422292048,2441298535299532233,16073663401961787964,2159354935074747793,191717389620076425,13339081631990944032,16216376155707183583,15644938383997845698,729003667444634079,1881934078389646593,2389755474020241887,1301621784760787423,11664280282567447007,17442908777939590933,1299167405039180317,617519892364647659,1950877903480758587,5533790474182201889,11174012496239270321,5233709957562571185,2452950927072173556,12817568560722286256,12258218442929236758,2480095648301228511,1091]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w194,w0,w26,w2,w5,w6],[w194,w0,w2,w5,w11,w6],[w194,w12,w0,w2,w5,w6],[w194,w4,w0,w2,w5,w6],[w32,w2,w5,w6],[w4,w0,w2,w5,w6],[w0,w2,w5,w119],[w62,w0,w2,w5,w6],[w62,w0,w2,w5],[w21,w0,w26,w5,w6],[w0,w26,w2,w47,w5,w6],[w49,w0,w26,w2,w5,w6],[w8,w2,w5,w6],[w0,w2,w5,w11,w6,w23],[w21,w0,w2,w5,w11,w6],[w0,w2,w47,w11,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 264 [1299184996701576688,17379894666995572212,2157296453718969117,12816984719192359211,16091513329958379284,144678391934754209,6565675274213966561,1295972029869502943,11476434089940233138,11486978269777711109,13669042656828973143,625794311943850749,13970185980725205358,16083231618961634103,16114406395232517489,16941962070761356803,873121994096369419,13969896711470838240,4414405027668377090,13969952800887487755,17704176817132286723,10666387656157385501,2159108644502440704,15789050170873778275,2157304069415551455,4648242010299351132,1305511526894842335,7790653767671484945,6004296788515495414,13970125621684989967,17524695406322245433,13969979097925602333,1125268645625854391,368041854854984702,5995958092417038832,37972]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w0,w2,w5,w38,w6],[w0,w2,w5,w38],[w98,w0,w2,w5],[w224,w2,w5,w6],[w0,w2,w5,w36,w6],[w12,w4,w0,w6],[w39,w4,w0,w2,w5,w6],[w39,w4,w2,w5,w6],[w69,w4,w2,w5,w6],[w4,w75,w0,w2,w5,w6],[w88,w4,w0,w2,w5,w6],[w88,w0,w2,w5,w6],[w4,w0,w2,w5,w6,w71],[w80,w4,w0,w2,w5,w6],[w4,w0,w2,w68,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 283 [11664077986966535231,11092459671869322451,13673455868163631040,8283485528112038918,16092719594609309775,3700354762570784705,3831751818029693525,6001808003658216501,9193245620737587539,3723160017068958971,2166813139996254213,149205171054007776,3762392314394047744,2159722643143647283,2097952976870170429,18001414982762746335,16126578808078707997,11237076159985472929,13525947812050353199,2159915314837577515,15122918443063398381,3323078052481474047,16086327864934217270,14679168384933688545,13476773392625416991,17861803301613533471,9776784800141512221,16275936614261317511,14677564208235552252,17428928487557504511,2242220738997984752,17578076686509076959,11094039197481258781,6481508756134228447,13448172758910578573,2159724369454952624,2160522695716500511,5809394982585491373,16275937713825374076,15123033801298419185,3323092414865808891,14924351860822958559,16126578770465382331,69490507778]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w0,w2,w68,w5,w6],[w4,w0,w22,w5,w6],[w4,w0,w2,w5,w6,w23],[w4,w21,w0,w2,w5,w6],[w4,w21,w0,w5,w6],[w4,w0,w2,w47,w5,w6],[w4,w0,w2,w47,w6],[w49,w4,w0,w2,w5,w6],[w86,w4,w0,w2,w6],[w205,w2,w5,w6],[w17,w0,w2,w5,w6],[w21,w0,w2,w5,w6],[w0,w22,w2,w47,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 282 [17375453469716512527,2890739428922306605,3481333038000844880,16095915610372955907,2161217558590387970,17428649117355076542,2161322102654885699,17943149511520038968,16122937222094626861,8953206586215693570,2161168029762716995,16112119351357195711,972638916385395970,16275785136791019264,17294874672334566324,84987863116320541,2161603576612123475,3543753123502939976,10394444739040776927,17690666771682820831,2158790123457674781,6132739537777924958,206959558075105424,16070271594466877937,12322657409498220050,17428785423551959775,8083385239180123914,3843561557409672693,18209990493259236096,5700980145546977236,3311939939929628148,1360069692814974928,17501271834555919859,5265516509201006893,16078161912564624884,6481867078110424082,16068975540671995648,8936287497331014930,11813170774918340403,7713270882510696603,8936557623205499615,206900681621188085,39578]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w0,w22,w2,w47,w5],[w49,w0,w22,w2,w5],[w86,w0,w22,w2,w5,w6],[w86,w0,w2,w5,w23],[w0,w2,w19,w5,w6],[w225,w2,w5,w6],[w0,w2,w226,w6],[w0,w2,w120,w5,w6],[w0,w2,w120,w6],[w20,w0,w2,w47,w5],[w227,w21,w0,w2,w5,w6],[w21,w228,w0,w2,w5,w6],[w88,w21,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 254 [2161656928317796842,12142231700050071300,157057140998231466,12365480361095721706,12225947750686915257,17338832154501521067,14700558060083255325,2512730801911770621,1871632266014542339,13672087200766963187,18218224736439386125,16073025093528797162,17302633732553883138,4746685090352931322,693284420555513336,11140426763719532412,12992238253213576004,1523025012936679437,3842661834571571230,6160372476590462291,2387297226939446595,14966620390353740511,9358451414245828090,4930034865104494076,3312435868144845971,3314191525952249746,16903216213790050738,11768930720939126258,2161237298190454698,2157862070031343542,12929801742352310153,3311055299713055513,17428652578866126834,114598]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w21,w0,w2,w5,w108,w6],[w118,w21,w0,w2,w5,w6],[w21,w0,w54,w2,w5,w6],[w0,w54,w2,w5,w6],[w21,w0,w2,w47,w5,w6],[w21,w0,w2,w5,w99],[w86,w21,w0,w2,w5,w6],[w86,w21,w0,w2,w5],[w229,w0,w2,w47,w5,w6],[w230,w0,w2,w47,w5,w6],[w0,w134,w2,w47,w5,w6],[w0,w2,w47,w5,w40,w6],[w0,w2,w5,w40,w6],[w95,w0,w2,w47,w5,w6],[w88,w0,w2,w47,w5,w6],[w231,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 257 [9358381037940388575,13330675648605400575,3310764612038426800,1798118085622882099,2952870636284747251,17371191906834354655,14919283306597012269,185174358668526283,17595757792623194185,1089304594493746205,3310340022701370283,6892252214441573491,1359822254935186939,829557268146307250,17868963572291281631,1011902588584506255,3665810447375253507,16126531269791970051,1011902544379351826,12735538778354004144,6267919403314261488,813445862783709327,16087189855964159774,16134460068256938546,13164333156516935920,17854047794251036337,17353264356822864173,17428881277323435888,5033617158292188661,17421260244382588069,5484806080658792412,3313065058200707551,15842260554970168049,3312031431597871583,5899630824652382179,16071765070407982856,2159847516134045234,301161804333244255,10751026762827768289,22351010116]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w0,w232,w5,w6],[w100,w0,w2,w5,w6],[w100,w0,w5,w6],[w0,w2,w102,w5,w6],[w0,w2,w47,w5,w6],[w208,w2,w5,w6],[w0,w2,w96,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 530) (nx := s15_x_4) (decHints s15_P 197 [11476462376328713184,1243801866963615243,229739733973131041,17581805842834850880,3843051479470177359,3311063678095477075,3311626627669307204,6139344812409828708,5763854647836210249,16078169278821374705,17708680694174972497,13837484998303395613,13333763836282604215,12807497719796077270,4947901235874864902,2168275271435961139,2512818604698898706,3401683999795622578,3310471468770495472,16082967736217837972,34903283394085682]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := (((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ ((s15_d_5_3 ++ s15_d_5_4) ++ (s15_d_5_5 ++ s15_d_5_6))) ++ ((s15_d_5_7 ++ (s15_d_5_8 ++ s15_d_5_9)) ++ ((s15_d_5_10 ++ s15_d_5_11) ++ (s15_d_5_12 ++ s15_d_5_13))))
set_option maxRecDepth 16384 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append (LevelN_append s15_l_5_3 s15_l_5_4) (LevelN_append s15_l_5_5 s15_l_5_6))) (LevelN_append (LevelN_append s15_l_5_7 (LevelN_append s15_l_5_8 s15_l_5_9)) (LevelN_append (LevelN_append s15_l_5_10 s15_l_5_11) (LevelN_append s15_l_5_12 s15_l_5_13))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 181 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w9,w0,w2,w5,w6],[w2,w13,w5,w6],[w10,w0,w2,w5,w6],[w10,w2,w5,w6],[w25,w0,w2,w5,w6],[w25,w2,w5,w6],[w29,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 181) (nx := s15_x_5) (decHints s15_P 264 [14988067521392198146,2450488355168256000,7058600687772754450,6703906023397050383,9033700588636893680,1233458721554889487,15064981733750411601,2387507182932205615,1080880459329708322,9437064063005690833,17402470875330153980,3390435475903295377,17446664714144763146,1315599881191825329,1234584505728045074,16290120266647933329,6133658678778323475,17730633597742690549,4548388625164681072,17375486939577255167,6900347317254746370,2806146118504629503,133403824029525237,1806244862808388849,6260586365447335697,6714766960120624435,87374671]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w15,w2,w5,w6],[w185,w0,w2,w5,w6],[w194,w0,w2,w5,w6],[w0,w26,w2,w5,w6],[w0,w2,w5,w11,w6],[w12,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 181) (nx := s15_x_5) (decHints s15_P 255 [11465651863029116706,17415150362854815070,1158008194083991338,8003201175842266927,4549222634308587046,17984966597315335152,1158008493829549882,8003201175842266831,17501571864091250218,11044116285175328563,337489605211195716,17997963237120753154,17501159899009138665,18189790473228509412,17719128438964813914,734035032410949108,3616495303710749525,10139565119943026881,7705762657257653504,6139869051935004144,16110876969463151349,17365915494045269920,17293980900167518989,17701947220722457357,17671573667004981027,14282776822]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w4,w0,w2,w5,w6],[w0,w22,w2,w5,w6],[w0,w2,w5,w6,w23],[w20,w0,w2,w5,w6],[w21,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 181) (nx := s15_x_5) (decHints s15_P 266 [18136765292885831807,12610084819594846759,12653619177683117049,17351525995281135099,15348161682148699952,8020916777698803643,17762012144849944335,1512226566995831,1093813989642666498,5754744852445142785,16202999039271435720,3317603716037607507,10605897896963343487,18147007566297679865,4365381963298697233,4329124832613798063,11024970236251516674,6888325537443981305,9044917751465286,6853923788931783409,17676590320961251320,3406007399591071522,16931727316933508610,13806226639679072689,15050837056408216560,1126174504802851832,8025679183036269566,11185519460575541680,9176066743027567033,10488771792398290950,11924111]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w0,w2,w47,w5,w6],[w0,w2,w5,w6,w99],[w49,w0,w2,w5,w6],[w86,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 181) (nx := s15_x_5) (decHints s15_P 235 [17779120007596651823,8138685204872474936,13497101932620611135,270052797749125878,10305327622010298591,17834063618970182644,11959695397049040775,11340615101866465689,15219169274506705679,3618008231782402393,17962969210466675153,7562954805748237592,10688507793613614069,14265437800699576645,14415834698881763732,5742917195696726768,5696003019067117766,4749402907718907231,1536345558658291029,3482752281176957151,17932224639341949413,14209761679238319169,17669087316088024916,13110699349294022485,156586837]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 s15_l_6_3))
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 22 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 22) (nx := s15_x_6) (decHints s15_P 28 [7058599869125022316,2244431509505343730,1108724502233981175,76280805583598588]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 3973951957934428224
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (71777214294589695,8,[2,0,1,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,6,[1,2,4,3],false),(71777214294589695,8,[2,0,1,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,12,18,24,29],[2,4,7,8,13,16,19,22,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,4096,262144,16777216,536870912]
def s16_QM : List Nat := [4,16,128,256,8192,65536,524288,4194304,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 511 5 9 512 68853957121 35184372088831 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,0]]
def s16_d_8 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 21 [4504699407499521,167641345]) s16_cfg (LevelN_nil true s16_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 8680820740569200760
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64]
def s17_QM : List Nat := [2,4,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 3 3 8 73 511 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2,5]]
def s17_d_1 : List (List Nat) := [[w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w9,w0,w5],[w9,w5],[w10,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 3 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 3) (nx := s17_x_2) (decHints s17_P 5 [274960]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 1567276585067746752
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[6,7,10,12],[2,3,4,5,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,128,1024,4096]
def s18_QM : List Nat := [4,8,16,32,2048,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 4 8 256 16843009 4294967295 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1248]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 8594170462546993280
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,6,[1,0,4,3],false) := mkSlice (w := 4) s19_B s12_B s12_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,6,[1,0,4,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,13,18,24,25,26],[3,5,6,9,10,12,16,17,23,27])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,8192,262144,16777216,33554432,67108864]
def s19_QM : List Nat := [8,32,64,512,1024,4096,65536,131072,8388608,134217728]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [118752]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 8629028554568398784
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s20_B s9_B s9_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,512,1024,4096,16384]
def s20_QM : List Nat := [2,4,8,16,2048,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 8232705739953566272
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18374966859414961920,3,[1,0,2],false) := mkSlice (w := 8) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[0,2]],[6,9,12],[1,2,4,7,8,11])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,512,4096]
def s21_QM : List Nat := [2,4,16,128,256,2048]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 63 3 6 64 4161 262143 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,2]]
def s21_d_3 : List (List Nat) := [[w21,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 4 [12816]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 6138499958182008112
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,256,4096]
def s22_QM : List Nat := [1,64,512,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 1729408645591996416
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[11,12],[3,4,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2048,4096]
def s23_QM : List Nat := [8,16,256,512,1024,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 2 8 256 257 65535 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [53216]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 3829244012798424356
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,5,[0,2,1],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,5,[0,2,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,5,8,12,13],[0,3,4,6,9,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,32,256,4096,8192]
def s24_QM : List Nat := [1,8,16,64,512,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 5 6 64 17043521 1073741823 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [45024]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 5999445615937998848
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,4,2,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,4,2],false) := mkSlice (w := 8) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (71777214294589695,6,[1,2,0,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18446462603027742720,6,[1,0,2,3],false) := mkSlice (w := 16) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s25_B s11_B s11_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(6148914691236517205,5,[1,4,2,3],false),(18374966859414961920,4,[0,1,4,2],false),(71777214294589695,6,[1,2,0,4],false),(18446462603027742720,6,[1,0,2,3],false),(3674993371882992384,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(3,1,2),(1,1,3)]),(4,[(1,1,3)]),(0,[(1,0,2)]),(3,[(3,0,1),(1,4,2)]),(3,[(3,0,1),(3,4,3)]),(4,[(3,0,2)]),(0,[(3,1,3)]),(4,[(1,0,1)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(3,[(2,1,2)]),(5,[]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(3,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[12,14,17,22,24,25,28],[6,8,9,10,15,16,18,19,20,21,23,26,27,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4096,16384,131072,4194304,16777216,33554432,268435456]
def s25_QM : List Nat := [64,256,512,1024,32768,65536,262144,524288,1048576,2097152,8388608,67108864,134217728,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 20 20 16383 7 14 16384 (ofL [72061992352890881,16778240]) (ofL [1152921504606846975,274877906943]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,0,3,4,2,6,20,23,7,14,21,22,25,26,13,24],[32,10,5,27,28,39,29,31,33,12,18,30,34,35,17,8],[9,11,15,16,36,37,38,40,41,42,19]]
def s25_d_3 : List (List Nat) := [[w15,w2,w234,w235],[w15,w236,w235,w233],[w237,w15,w2,w235]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 3 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w15,w13,w11,w6,w233],[w0,w2,w238,w5,w6],[w0,w2,w234,w3,w6],[w15,w2,w11,w235,w233],[w4,w15,w2,w235,w233],[w15,w2,w132,w235,w233],[w239,w15,w2,w235,w233],[w15,w0,w2,w234,w6],[w240,w2,w5,w235,w233],[w0,w2,w234,w5,w235],[w0,w5,w236,w235,w233],[w237,w0,w2,w5,w235],[w0,w234,w5,w11,w6],[w241,w0,w234,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 3) (nx := s25_x_3) (decHints s25_P 7 [3127249830]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 14 = s25_d_4.length := rfl
def s25_d_5_0 : List (List Nat) := [[w15,w2,w13,w5,w6,w233],[w0,w13,w5,w11,w6,w233],[w0,w2,w37,w5,w6,w233],[w0,w2,w5,w242,w6,w233],[w243,w0,w2,w5,w6,w233],[w69,w0,w2,w5,w6,w233],[w15,w2,w5,w3,w6,w233],[w0,w2,w3,w11,w6,w233],[w4,w0,w2,w3,w6,w233],[w33,w0,w2,w5,w6,w233],[w0,w2,w1,w5,w6,w233],[w15,w2,w5,w235,w233],[w15,w0,w2,w11,w6,w233],[w4,w15,w0,w2,w6,w233],[w0,w2,w5,w11,w235,w233],[w4,w0,w2,w5,w235,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 14) (nx := s25_x_4) (decHints s25_P 36 [3096925428516449,13236837657414514466,13525887511511631719,4]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w0,w2,w132,w5,w235,w233],[w239,w0,w2,w5,w235,w233],[w240,w0,w2,w5,w6,w233],[w4,w0,w5,w11,w6,w233],[w0,w244,w2,w5,w6,w233],[w4,w0,w2,w234,w5,w6],[w0,w2,w234,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 14) (nx := s25_x_4) (decHints s25_P 24 [11181033572256193312,6682087352396203440,1817959275]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 23 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w2,w13,w5,w6,w233],[w0,w2,w5,w3,w6,w233],[w15,w0,w2,w5,w6,w233],[w0,w2,w5,w235,w233],[w0,w2,w5,w11,w6,w233],[w4,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 23) (nx := s25_x_5) (decHints s25_P 178 [16938497658573557760,12915956787038172939,1853424772254990350,4772473102308981527,1948950516607433508,3098592213849088001,11364192644603822080,2054169333314543646,11265056658298274504,6596394963991637060,12802345142284173424,4589805879300264906,4760615624790249395,13746883558673967908,482186061775293881]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 6 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 6) (nx := s25_x_6) (decHints s25_P 38 [153247734619443296,3680023712713347843,33130893157169]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1567287855061934080
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,8,[0,1,3,4],false) := mkSlice (w := 4) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,8,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[13,22,26,28],[5,6,9,10,12,15,18,20,27,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8192,4194304,67108864,268435456]
def s26_QM : List Nat := [32,64,512,1024,4096,32768,262144,1048576,134217728,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 4 11 2048 8594130945 17592186044415 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_8 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [110560]) s26_cfg (LevelN_nil true s26_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 3985746487887804240
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(0,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,6,8,9,10,12,13],[0,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,64,256,512,1024,4096,8192]
def s27_QM : List Nat := [1,32,2048,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 31 7 5 32 1108378657 34359738367 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[2,1,0,4,5,3,6]]
def s27_d_3 : List (List Nat) := [[w2,w5,w245,w6],[w0,w246,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 2 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w0,w22,w5,w6],[w0,w2,w47,w5,w6],[w49,w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 2) (nx := s27_x_3) (decHints s27_P 8 [1090720034]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 3 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 3) (nx := s27_x_4) (decHints s27_P 11 [24299336144657376]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 6295803582111232000
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,6,[1,0,2,4],false),(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(17294086455919964160,3,[4,0,1],true),(3472328296227680304,3,[0,4,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(0,1,3)]),(1,[(0,0,3)]),(2,[(0,0,3)]),(1,[(3,1,3)]),(1,[(0,1,3)]),(1,[(2,0,3)]),(1,[(2,1,3)]),(1,[(1,1,3)]),(3,[]),(0,[(1,0,2),(0,4,1)]),(2,[(0,0,1)]),(0,[(0,2,3),(1,4,0)]),(2,[]),(1,[(1,0,1),(0,4,2)]),(4,[]),(2,[(0,1,2)]),(1,[]),(0,[]),(0,[(3,0,2)]),(0,[(1,0,3),(0,4,1)]),(1,[(3,0,3),(3,4,2)]),(0,[(3,0,3)]),(2,[(2,2,3)]),(1,[(0,1,3),(1,4,0)]),(0,[(0,2,3),(3,4,0)]),(1,[(0,1,3),(3,4,2)]),(1,[(1,1,3),(2,4,0)]),(1,[(1,1,3),(0,4,2)]),(0,[(2,2,3),(3,4,1)]),(1,[(2,1,3),(3,1,3)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(5,[]),(1,[(1,0,3)]),(0,[(1,0,3)]),(1,[(3,0,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[12,13,16,19,20,22,24,25,26,28,30],[3,4,5,6,8,9,10,14,15,21,23,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4096,8192,65536,524288,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s28_QM : List Nat := [8,16,32,64,256,512,1024,16384,32768,2097152,8388608,134217728,536870912,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 39 39 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[9,13,17,18,1,15,3,7,8,12,0,37,4,5,19,60],[31,32,33,44,46,47,59,22,65,34,45,48,49,50,51,54],[55,74,38,39,40,41,42,43,52,53,61,62,64,66,69,70],[71,35,36,10,14,56,57,58,23,63,24,67,68,27,28,29],[72,77,84,2,6,11,16,20,21,25,26,30,73,75,76,78],[79,80,81,82,83]]
def s28_d_4_0 : List (List Nat) := [[w247,w2,w248,w5,w233],[w247,w249,w5,w6,w233],[w250,w247,w2,w5,w233],[w251,w247,w5,w6,w233],[w247,w2,w5,w252,w233],[w253,w2,w5,w6,w233],[w254,w2,w5,w6,w233],[w247,w2,w5,w38,w233],[w247,w255,w2,w5,w233],[w247,w5,w256,w6,w233],[w257,w247,w2,w5,w233],[w258,w247,w5,w6,w233],[w247,w2,w5,w259,w233],[w260,w2,w5,w6,w233],[w8,w5,w6,w233,w261],[w0,w5,w38,w233,w261]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_d_4_1 : List (List Nat) := [[w0,w2,w262,w38,w233],[w263,w2,w5,w6,w233],[w0,w2,w264,w5,w233],[w265,w2,w5,w6,w233],[w4,w0,w255,w5,w233],[w0,w255,w5,w233,w261],[w266,w0,w2,w5,w233],[w267,w0,w255,w5,w233],[w268,w2,w5,w6,w233],[w257,w0,w5,w256,w233],[w268,w5,w256,w6,w233],[w269,w257,w0,w5,w233],[w270,w257,w0,w5,w233],[w271,w257,w0,w5,w233],[w258,w0,w262,w6,w233],[w272,w0,w2,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [10]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_d_4_2 : List (List Nat) := [[w0,w2,w262,w259,w233],[w0,w273,w2,w5,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_2 : LevelN true s28_T 4 s28_d_4_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_d_4 : List (List Nat) := (s28_d_4_0 ++ (s28_d_4_1 ++ s28_d_4_2))
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append s28_l_4_0 (LevelN_append s28_l_4_1 s28_l_4_2))
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 34 = s28_d_4.length := rfl
def s28_d_5_0 : List (List Nat) := [[w247,w2,w274,w5,w6,w233],[w275,w247,w2,w5,w6,w233],[w276,w247,w2,w5,w6,w233],[w247,w2,w5,w277,w6,w233],[w278,w247,w2,w5,w6,w233],[w279,w247,w2,w5,w6,w233],[w247,w2,w5,w11,w6,w233],[w4,w247,w2,w5,w6,w233],[w247,w2,w5,w6,w233,w261],[w280,w247,w2,w5,w6,w233],[w247,w2,w262,w5,w6,w233],[w247,w2,w5,w6,w233,w281],[w282,w247,w2,w5,w6,w233],[w283,w247,w2,w5,w6,w233],[w8,w2,w5,w6,w233],[w0,w5,w11,w6,w233,w261]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 34) (nx := s28_x_4) (decHints s28_P 41 [14275192863154305220,10445144940452990155,4882683137951320756,11600930523682031800,609516]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w0,w2,w262,w11,w6,w233],[w0,w2,w5,w38,w233],[w0,w2,w5,w284,w6,w233],[w285,w0,w2,w5,w6,w233],[w286,w0,w2,w5,w6,w233],[w287,w0,w2,w5,w6,w233],[w4,w280,w0,w5,w6,w233],[w4,w0,w2,w262,w6,w233],[w288,w2,w5,w6,w233,w261],[w288,w2,w5,w6,w233],[w280,w0,w5,w6,w233,w261],[w0,w2,w289,w5,w6,w233],[w0,w290,w2,w5,w6,w233],[w280,w0,w255,w2,w5,w233],[w0,w255,w2,w5,w233],[w0,w2,w5,w256,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 34) (nx := s28_x_4) (decHints s28_P 54 [14240392852321164449,12477548980540059892,2466595667085874065,13021028270017875810,15946045463729000698,749]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_2 : List (List Nat) := [[w0,w262,w5,w256,w6,w233],[w0,w5,w256,w6,w233],[w269,w0,w262,w5,w6,w233],[w282,w0,w2,w262,w6,w233],[w257,w0,w2,w262,w5,w233],[w257,w0,w2,w5,w233],[w0,w2,w262,w6,w233,w281],[w291,w2,w5,w6,w233],[w258,w0,w5,w6,w233],[w0,w2,w5,w259,w233],[w282,w292,w2,w5,w6,w233],[w292,w2,w5,w6,w233],[w0,w2,w293,w5,w6,w233],[w282,w283,w0,w2,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_2 : LevelN true s28_T 5 s28_d_5_2 := levelStep_fast (nl := 34) (nx := s28_x_4) (decHints s28_P 50 [17985684819121216913,1220492185455177184,2184850365246017308,220399107497001487,4679840371240537916,2151028945935]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ (s28_d_5_1 ++ s28_d_5_2))
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 (LevelN_append s28_l_5_1 s28_l_5_2))
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 46 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w247,w2,w5,w6,w233],[w0,w2,w5,w11,w6,w233],[w4,w0,w2,w5,w6,w233],[w0,w2,w5,w6,w233,w261],[w280,w0,w2,w5,w6,w233],[w0,w2,w262,w5,w6,w233],[w0,w2,w5,w6,w233,w281],[w282,w0,w2,w5,w6,w233],[w283,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 46) (nx := s28_x_5) (decHints s28_P 299 [16468481573128882374,4928141525658247713,14106050021376682678,12851917364041293389,5521695722230774565,3675972623667953937,1226863827749768144,1708192175481893809,1418934055396380267,13456387878690700284,5489521718766526142,12695043845198540049,9016906916836896004,3732299921094324699,13942313289599619315,13991314811459324703,1233727978656830129,12733765266099231931,12803788650464621360,9812367250807521456,1157448548355293680,5772207763754184827,2461059360655368688,7788053198830270239,14356481105873566763,1955155360109479879,15864779829078460337,31791143198371867]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 9 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 9) (nx := s28_x_6) (decHints s28_P 27 [3579264121078074082,13308668839635006227,507165119]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 6157203544328030208
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085086035472220160,4,[1,0,3],false) := mkSlice (w := 16) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (11574427654092267680,5,[1,3,4],false) := mkSlice (w := 5) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (14699973487531969536,4,[0,4,2],false) := mkSlice (w := 10) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (71776119077928960,3,[1,0,2],false) := mkSlice (w := 16) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(1085086035472220160,4,[1,0,3],false),(3689292520605548544,4,[0,3,2],false),(11574427654092267680,5,[1,3,4],false),(14699973487531969536,4,[0,4,2],false),(1080880403494997760,4,[0,1,4],false),(868082074056920076,4,[0,4,3],false),(71776119077928960,3,[1,0,2],false),(723401728380766730,5,[1,3,4],false),(217020518514230019,4,[0,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,2)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(2,[(3,1,2)]),(2,[(0,1,2)]),(2,[]),(3,[(3,0,2)]),(2,[(1,0,1)]),(3,[(1,0,2)]),(2,[(3,0,1)]),(2,[(3,0,1),(3,3,2)]),(0,[]),(2,[(2,0,2)]),(2,[(0,1,2),(1,3,0)]),(2,[(0,1,2),(3,3,0)]),(2,[(2,1,2)]),(1,[(3,0,2),(1,3,1)]),(4,[]),(5,[]),(6,[]),(2,[(1,1,2),(2,3,0)]),(7,[]),(8,[]),(3,[(1,1,2)]),(1,[]),(3,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(3,0,2)]),(7,[(0,1,2)]),(7,[(2,1,2)]),(1,[(1,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[11,14,15,17,20,21,22,24,26,28,30],[1,3,4,5,6,7,8,9,10,12,16,18,19,23,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2048,16384,32768,131072,1048576,2097152,4194304,16777216,67108864,268435456,1073741824]
def s29_QM : List Nat := [2,8,16,32,64,128,256,512,1024,4096,65536,262144,524288,8388608,33554432,134217728,536870912,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 35 35 262143 11 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,6,12,9,23,22,19,20,25,18,5,10,4,8,2,14],[15,26,28,16,27,13,35,1,39,42,46,41,43,44,45,50],[54,30,40,7,47,49,29,36,37,38,51,52,56,48,53,55],[77,57,66,68,72,32,83,87,99,11,58,59,60,61,64,65],[67,69,71,73,74,79,81,82,85,88,89,91,92,95,100,24],[62,63,70,75,76,78,80,84,86,90,93,94,96,97,98,101],[102,34,0,17,21,31,33,103]]
def s29_d_3 : List (List Nat) := [[w294,w295,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4_0 : List (List Nat) := [[w247,w296,w3,w6,w233],[w297,w247,w2,w6,w233],[w298,w247,w3,w6,w233],[w247,w2,w299,w6,w233],[w300,w2,w3,w6,w233],[w301,w2,w3,w6,w233],[w247,w302,w2,w6,w233],[w247,w3,w6,w303,w233],[w304,w247,w2,w6,w233],[w295,w2,w3,w6,w233],[w294,w305,w3,w6,w233],[w0,w3,w6,w306,w233],[w0,w302,w307,w6,w233],[w308,w0,w2,w6,w233],[w304,w0,w6,w303,w233],[w309,w304,w0,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_0 : LevelN true s29_T 4 s29_d_4_0 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 3 [196851503]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_1 : List (List Nat) := [[w310,w304,w0,w6,w233],[w311,w304,w0,w6,w233],[w0,w6,w312,w303,w233],[w309,w0,w6,w312,w233],[w313,w0,w2,w5,w233],[w294,w295,w0,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_1 : LevelN true s29_T 4 s29_d_4_1 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 1 [187]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4 : List (List Nat) := (s29_d_4_0 ++ s29_d_4_1)
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := (LevelN_append s29_l_4_0 s29_l_4_1)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 22 = s29_d_4.length := rfl
def s29_d_5_0 : List (List Nat) := [[w247,w2,w274,w3,w6,w233],[w275,w247,w2,w3,w6,w233],[w314,w247,w2,w3,w6,w233],[w247,w2,w3,w6,w315,w233],[w316,w247,w2,w3,w6,w233],[w317,w247,w2,w3,w6,w233],[w247,w2,w3,w6,w23,w233],[w21,w247,w2,w3,w6,w233],[w247,w2,w3,w318,w6,w233],[w319,w247,w2,w3,w6,w233],[w305,w2,w3,w6,w233],[w294,w0,w3,w6,w23,w233],[w0,w2,w3,w6,w320,w233],[w0,w302,w2,w6,w233],[w0,w2,w321,w3,w6,w233],[w21,w0,w307,w3,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 46 [17067518598026312651,10095963066364054970,14966519168108387115,12731888011693989299,2761693291361072]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w322,w0,w2,w3,w6,w233],[w288,w2,w3,w6,w233],[w0,w2,w323,w6,w233],[w0,w2,w3,w324,w233],[w325,w0,w2,w3,w233],[w326,w2,w3,w6,w233],[w0,w2,w3,w327,w6,w233],[w0,w3,w318,w6,w303,w233],[w0,w3,w6,w303,w233],[w309,w0,w3,w318,w6,w233],[w309,w0,w3,w6,w233],[w304,w0,w2,w318,w6,w233],[w304,w0,w2,w6,w233],[w328,w2,w3,w6,w233],[w0,w329,w3,w6,w233],[w330,w0,w3,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 96 [3458800867232190754,2305899084342566403,3247283352421728258,13024044211421359179,6614480553778545460,11655561856005357824,216225559245492514,34]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w0,w2,w331,w6,w233],[w332,w2,w3,w6,w233],[w0,w2,w318,w6,w312,w233],[w0,w2,w6,w312,w233],[w15,w0,w318,w6,w303,w233],[w309,w15,w0,w318,w6,w233],[w333,w0,w307,w2,w5,w6],[w185,w247,w2,w5,w315,w233],[w0,w2,w334,w5,w6,w233],[w335,w0,w5,w6,w336,w233],[w337,w247,w2,w5,w6,w233],[w247,w0,w296,w5,w6,w233],[w314,w0,w2,w5,w315,w233],[w298,w247,w0,w5,w6,w233],[w316,w317,w0,w2,w5,w233],[w317,w0,w2,w5,w23,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 49 [1234549261543153936,2991218158477760688,1384212334518776786,14308768156329665713,1245]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_3 : List (List Nat) := [[w300,w0,w2,w5,w6,w233],[w301,w0,w2,w5,w6,w233],[w305,w247,w2,w5,w6,w233],[w0,w338,w2,w5,w6,w233],[w339,w0,w2,w5,w6,w233],[w228,w247,w2,w5,w6,w233],[w247,w0,w5,w6,w303,w233],[w295,w0,w2,w5,w6,w233],[w294,w305,w0,w5,w6,w233],[w0,w5,w6,w306,w233],[w340,w0,w2,w5,w6,w233],[w341,w0,w2,w5,w6,w233],[w342,w21,w0,w5,w6,w233],[w343,w0,w2,w5,w6,w233],[w288,w2,w344,w6,w233],[w345,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_3 : LevelN true s29_T 5 s29_d_5_3 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 45 [5851067690698605843,15186678299313111121,2328663722277716433,85131538]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_4 : List (List Nat) := [[w337,w0,w5,w6,w303,w233],[w337,w309,w0,w5,w6,w233],[w0,w6,w303,w346,w233],[w309,w0,w6,w346,w233],[w328,w2,w347,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_4 : LevelN true s29_T 5 s29_d_5_4 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 18 [8593421466757084747,206445894491]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := ((s29_d_5_0 ++ s29_d_5_1) ++ (s29_d_5_2 ++ (s29_d_5_3 ++ s29_d_5_4)))
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append s29_l_5_0 s29_l_5_1) (LevelN_append s29_l_5_2 (LevelN_append s29_l_5_3 s29_l_5_4)))
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 69 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := [[w163,w0,w2,w5,w6,w233],[w21,w9,w0,w5,w6,w233],[w0,w2,w348,w5,w6,w233],[w294,w10,w0,w5,w6,w233],[w247,w2,w3,w6,w233],[w0,w22,w2,w3,w6,w233],[w0,w2,w3,w6,w23,w233],[w20,w0,w2,w3,w6,w233],[w21,w0,w2,w3,w6,w233],[w0,w307,w2,w3,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 256 [365162153303019787,7052649668911038592,806672465038479659,3237721237828619,9228914683085404944,3977651613174478465,14473169269404702,14677419938783081643,7933035488015884556,7984730228850880,16184753552493318188,218902732231782674,870060128610429758,13813438027483261739,8867872442421351186,8920256485300178944,12758893320776724480,202858869107503920,1012161055552176176,16150492864689483824,265713460397191442,122956]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w0,w2,w3,w6,w233,w261],[w294,w0,w2,w3,w6,w233],[w280,w0,w2,w3,w6,w233],[w0,w2,w3,w318,w6,w233],[w0,w2,w3,w6,w233,w349],[w350,w0,w2,w3,w6,w233],[w319,w0,w2,w3,w6,w233],[w15,w0,w2,w318,w6,w233],[w351,w185,w0,w2,w5,w6,w233],[w314,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 280 [1157443592927584816,1157446891467572016,1230010794616314883,15001678448274037424,1133411770865221638,217018388159992622,11682865405944144384,4500510113644961,2279280595045511439,13989086954086901,1157446059492901411,17324359434458038320,3315124315590033744,626302578837881105,3458917942937395210,12759172952435528112,12682384708553289729,2261073206963089841,8140481389765202455,10097857389610523830,3966110495365710306,10049033874514904886,696759]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w333,w0,w2,w5,w6,w233],[w185,w247,w2,w5,w6,w233],[w185,w0,w307,w2,w5,w6,w233],[w0,w2,w5,w6,w336,w233],[w247,w0,w2,w274,w5,w6,w233],[w275,w247,w0,w2,w5,w6,w233],[w314,w247,w0,w2,w5,w6,w233],[w247,w0,w2,w5,w6,w315,w233],[w316,w247,w0,w2,w5,w6,w233],[w317,w247,w0,w2,w5,w6,w233],[w317,w0,w2,w5,w6,w233],[w247,w0,w2,w5,w6,w23,w233],[w21,w247,w0,w2,w5,w6,w233],[w247,w0,w2,w5,w318,w6,w233],[w319,w247,w0,w2,w5,w6,w233],[w0,w2,w5,w352,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 256 [94880170587656475,2987988884108584722,1657448998384960258,12715947637425279221,12257138651854598179,5860083929285290800,7764267447060857121,11743192881119867176,11652246694783990982,12943619575013576621,5871200743252360904,17920108634385387962,3675518969742161842,17431376971739500880,13673195936513750976,4404293734054502195,9742424213249126861,6706360746170264299,2429439184764768015,3468521692113546355,9308465794449456]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w305,w0,w2,w5,w6,w233],[w294,w0,w5,w6,w23,w233],[w0,w2,w5,w6,w320,w233],[w225,w0,w2,w5,w6,w233],[w228,w0,w2,w5,w6,w233],[w0,w2,w321,w5,w6,w233],[w21,w0,w307,w5,w6,w233],[w342,w0,w2,w5,w6,w233],[w322,w0,w2,w5,w6,w233],[w288,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 289 [6152217443705762099,12876704062459678769,7578380540927194050,5742987960726585846,2241621206795051039,9670214001281241119,1152954696166625619,9309808305513149697,5167936930560608256,1228164592959173769,211683272949781857,15041476347273720587,217033557291046684,7526416714394850096,4954556907856990708,4688593902138032611,12947852987760588629,1364897760644709251,14267456417833159472,3679450259664628559,104488055126211665,8206135952612208656,537050163]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_4 : List (List Nat) := [[w288,w2,w5,w6,w233],[w0,w2,w5,w324,w233],[w325,w0,w2,w5,w233],[w326,w0,w2,w5,w6,w233],[w0,w2,w5,w327,w6,w233],[w337,w0,w2,w5,w318,w6,w233],[w337,w0,w2,w5,w6,w233],[w0,w5,w318,w6,w303,w233],[w0,w5,w6,w303,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 292 [8302141968295789360,2441003981290348546,2333770613151367214,2314852902337914306,4476578167985156128,2320208374282592768,2172091956035977262,9009527160701440,3707960101625463056,13196141927327662103,86396816637771786,8165628686871314547,1342074888516620881,229867945203850663,1275100359195431333,13218346219671628449,13147769792043990484,13020900723690577540,3912277284463771892,5418785519367681203,3690194902230283062,14552367990]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_5 : List (List Nat) := [[w309,w0,w5,w318,w6,w233],[w309,w0,w5,w6,w233],[w0,w2,w318,w6,w346,w233],[w353,w0,w2,w318,w6,w233],[w328,w0,w2,w5,w6,w233],[w328,w2,w5,w6,w233],[w0,w329,w5,w6,w233],[w330,w0,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 268 [3599985362374493816,25692585355228251,4637304663789537415,6566518417428332608,5021522773254304859,1909535428944704603,8516099050112002586,10500514038955865391,8522408459480770850,41062989011765062,12904310540649956144,1091773278630969617,3675500412371803683,174571188302049824,3324184497546600480,4679838366240350720,144680337743778338,9605345963803395,3315497057833386786,16285061554043518242,537010179]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_6 : List (List Nat) := [[w332,w0,w2,w5,w6,w233],[w0,w2,w5,w318,w6,w233],[w354,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_6 : LevelN true s29_T 6 s29_d_6_6 := levelStep_fast (nl := 69) (nx := s29_x_5) (decHints s29_P 91 [11912602762162155520,2941566339011152657,7435471684464839538,5951768462636160,1968129119555158563,16262808385992626449,112433]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := ((s29_d_6_0 ++ (s29_d_6_1 ++ s29_d_6_2)) ++ ((s29_d_6_3 ++ s29_d_6_4) ++ (s29_d_6_5 ++ s29_d_6_6)))
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append s29_l_6_0 (LevelN_append s29_l_6_1 s29_l_6_2)) (LevelN_append (LevelN_append s29_l_6_3 s29_l_6_4) (LevelN_append s29_l_6_5 s29_l_6_6)))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 66 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w9,w0,w2,w5,w6,w233],[w10,w0,w2,w5,w6,w233],[w0,w2,w3,w6,w233],[w15,w0,w2,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 127 [12988544329300238657,12543683950595408907,4647728851470810648,5862245536413277712,7075830349676385123,7148174889615180252,1406085560475076148,13965293866620935070,5524840725059974082,15429972540870615548,37408]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w185,w0,w2,w5,w6,w233],[w194,w0,w2,w5,w6,w233],[w247,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 146 [7932032358020313489,5580648738441991445,8761575030687636449,1808610272566015853,1247874097256555331,16255991334189570353,10634653720159919674,5215466748719403539,17965410602387068641,6780202310509328737,15581911955983753691,2489749626757123975,1551]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w355,w0,w2,w5,w6,w233],[w0,w22,w2,w5,w6,w233],[w0,w2,w5,w6,w23,w233],[w20,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 277 [1544193721157943585,71520066566955525,170593491812904466,11186959526968115232,8402480489278670515,13043621455244931995,144682562975109145,289413490445163272,9843461727094261760,12876003414553953024,13128334927981656418,4842129648515775762,4872127562751816761,3116820052923657011,2558315313980781236,652811945610601254,4639892069412458564,16968291274677297184,553952079405939579,290482812496380675,10592617484954088244]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w21,w0,w2,w5,w6,w233],[w0,w307,w2,w5,w6,w233],[w0,w2,w5,w6,w233,w261]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 246 [3919118994584439651,4914929405703315637,3511897940620944995,3510380746571309238,3508502071218605835,12998307017461556035,4627509138592893744,12827442514308841787,9490970862554428099,5913247978883136256,4253157958134830144,4620732825132613664,9259409767443145650,13561308394306012723,2310541165255073794,4627455420890354194,2675701395537134082,7719732853556445445,2453285947079442674]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w294,w0,w2,w5,w6,w233],[w280,w0,w2,w5,w6,w233],[w0,w2,w5,w318,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 232 [2667292896672092704,941008269764534529,2520645863268368418,2314885404306418546,4477706137197649216,576796129958568448,7174343401969570338,7091416929868726400,9232432562564707179,2748077856440476419,3288373997925859840,1931430651010420010,13007145771744471463,143586636263722854,1896721503410030695,11718958176221139231,2693951976477922]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_5 : List (List Nat) := [[w0,w2,w5,w6,w233,w349],[w350,w0,w2,w5,w6,w233],[w319,w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_5 : LevelN true s29_T 7 s29_d_7_5 := levelStep_fast (nl := 66) (nx := s29_x_6) (decHints s29_P 224 [7796736057522914096,2310383932156289026,4818904584541966866,16294852896449630962,1302191273294307330,1306081286370230930,5782657518772875792,10016604655361069074,2934529954526536200,16293469336654447104,1277107572521967618,2609332631931687195,15967831496683360693,11034311400672145848,12804326525037032219,2428058297445876513,45226703053339]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ (s29_d_7_1 ++ s29_d_7_2)) ++ (s29_d_7_3 ++ (s29_d_7_4 ++ s29_d_7_5)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 (LevelN_append s29_l_7_1 s29_l_7_2)) (LevelN_append s29_l_7_3 (LevelN_append s29_l_7_4 s29_l_7_5)))
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 20 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 20) (nx := s29_x_7) (decHints s29_P 42 [15847060825687507387,2040435327739107265,1534790884933712940,25962828130489621]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 18428764863862939648
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,5,[1,2,4,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[13,22,25,26,28],[5,6,9,12,15,17,18,20])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8192,4194304,33554432,67108864,268435456]
def s30_QM : List Nat := [32,64,512,4096,32768,131072,262144,1048576]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 5 8 256 4311810305 1099511627775 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2016]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 8358808453694649344
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[10,12,13],[2,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [1024,4096,8192]
def s31_QM : List Nat := [4,16,256,512,2048,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 63 3 6 64 4161 262143 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 8647043227959982080
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[11,13,14],[3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2048,8192,16384]
def s32_QM : List Nat := [8,32,64,512,1024,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 3 6 64 4161 262143 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2272]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 2238359658946379840
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (4919131752989213764,4,[4,3,2],false) := mkSlice (w := 2) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(6124988953138320640,4,[1,2,4],false),(23925738098196565,4,[1,4,2],false),(14699973487531969536,4,[0,2,4],false),(4919131752989213764,4,[4,3,2],false),(67555025218437360,4,[0,1,4],false),(3689292520605548544,3,[0,2,3],false),(6148820867675914240,3,[1,2,3],false),(17294086455919964160,4,[0,1,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,2),(3,1,2)]),(1,[(0,0,2),(0,1,2)]),(0,[(3,0,1)]),(2,[(3,0,1)]),(0,[]),(1,[(3,1,2)]),(1,[(0,0,2)]),(1,[]),(1,[(0,1,2)]),(3,[]),(2,[]),(4,[]),(3,[(1,1,2)]),(4,[(3,0,1),(3,0,2)]),(4,[(3,0,1)]),(4,[(1,0,1),(1,0,2)]),(1,[(3,0,2)]),(4,[(1,0,1)]),(4,[(1,0,2)]),(5,[]),(6,[]),(4,[(3,0,2)]),(7,[(3,0,1)]),(7,[]),(2,[(1,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,14,20,24,25,26,27,28],[2,4,7,8,9,10,11,12,13,15,16,17,18,21,22,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,16384,1048576,16777216,33554432,67108864,134217728,268435456]
def s33_QM : List Nat := [4,16,128,256,512,1024,2048,4096,8192,32768,65536,131072,262144,2097152,4194304,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 26 26 262143 8 18 262144 (ofL [18014467229220865,281476050456576,64]) (ofL [1152921504606846975,1152921504606846975,16777215]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[5,12,11,10,20,8,4,7,24,0,15,18,26,27,9,30],[29,35,28,33,31,21,34,37,39,45,32,36,38,40,42,43],[3,19,41,44,46,22,56,59,2,49,50,51,53,57,61,14],[16,17,23,47,48,54,58,60,63,64,1,6,13,52,55,62],[65,25]]
def s33_d_1 : List (List Nat) := [[w356,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_1 : LevelN true s33_T 1 s33_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 0) rfl rfl (by decide +kernel)
def s33_x_1 := toC16 s33_d_1
theorem s33_n_1 : 1 = s33_d_1.length := rfl
def s33_d_2 : List (List Nat) := [[w358,w359,w233],[w86,w356,w233],[w358,w360,w357],[w84,w233,w361],[w69,w357,w361],[w362,w84,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_2 : LevelN true s33_T 2 s33_d_2 := levelStep_fast (nl := 1) (nx := s33_x_1) (decHints s33_P 7 [17393428143001]) s33_cfg s33_l_1 s33_n_1 rfl (by decide +kernel)
def s33_x_2 := toC16 s33_d_2
theorem s33_n_2 : 6 = s33_d_2.length := rfl
def s33_d_3_0 : List (List Nat) := [[w37,w363,w6,w233],[w86,w358,w364,w233],[w356,w5,w6,w233],[w86,w358,w360,w233],[w358,w360,w262,w6],[w358,w365,w15,w233],[w365,w15,w233],[w358,w15,w357,w233],[w86,w69,w233,w361],[w362,w86,w69,w233],[w84,w15,w233],[w69,w15,w357,w233],[w15,w359,w2,w233],[w86,w15,w366,w233],[w15,w2,w357,w361],[w367,w15,w2,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_0 : LevelN true s33_T 3 s33_d_3_0 := levelStep_fast (nl := 6) (nx := s33_x_2) (decHints s33_P 26 [13371952249549102044,13159475997776852407,4304595349522869]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3_1 : List (List Nat) := [[w86,w368,w15,w233],[w15,w360,w2,w357],[w86,w2,w369,w233],[w86,w370,w2,w233],[w371,w15,w2,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3_1 : LevelN true s33_T 3 s33_d_3_1 := levelStep_fast (nl := 6) (nx := s33_x_2) (decHints s33_P 2 [31580]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_d_3 : List (List Nat) := (s33_d_3_0 ++ s33_d_3_1)
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := (LevelN_append s33_l_3_0 s33_l_3_1)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 21 = s33_d_3.length := rfl
def s33_d_4_0 : List (List Nat) := [[w15,w37,w6,w233],[w15,w13,w262,w6,w233],[w37,w5,w6,w233,w372],[w13,w363,w5,w6,w233],[w358,w37,w5,w6,w233],[w0,w37,w262,w6,w233],[w13,w5,w373,w6,w233],[w14,w364,w5,w6,w233],[w14,w360,w5,w6,w233],[w14,w15,w262,w6,w233],[w15,w2,w363,w6,w233],[w86,w358,w15,w2,w233],[w358,w364,w5,w6,w233],[w358,w360,w5,w6,w233],[w86,w358,w15,w233],[w358,w15,w262,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_0 : LevelN true s33_T 4 s33_d_4_0 := levelStep_fast (nl := 21) (nx := s33_x_3) (decHints s33_P 50 [1977565375795525238,4274825599587333040,8884842488713507761,7545668611977202523,44907737782]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_1 : List (List Nat) := [[w69,w5,w6,w233,w361],[w362,w69,w5,w6,w233],[w86,w69,w15,w233],[w69,w15,w262,w6,w233],[w86,w15,w24,w2,w233],[w86,w364,w15,w2,w233],[w15,w366,w5,w6,w233],[w86,w15,w2,w233,w361],[w15,w2,w262,w6,w361],[w362,w86,w15,w2,w233],[w368,w15,w5,w6,w233],[w86,w15,w360,w2,w233],[w15,w360,w2,w262,w6],[w2,w369,w5,w6,w233],[w370,w2,w5,w6,w233],[w86,w15,w307,w2,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_1 : LevelN true s33_T 4 s33_d_4_1 := levelStep_fast (nl := 21) (nx := s33_x_3) (decHints s33_P 51 [893636690486475643,15234476283404311644,14822106899760083126,69736990689177618,5421319878438273899,63230097601]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4_2 : List (List Nat) := [[w15,w2,w374,w6,w233],[w294,w86,w15,w2,w233],[w15,w2,w357,w233],[w0,w375,w262,w6,w233],[w2,w376,w5,w6,w233],[w86,w2,w377,w5,w233],[w86,w378,w0,w2,w233],[w371,w0,w2,w5,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4_2 : LevelN true s33_T 4 s33_d_4_2 := levelStep_fast (nl := 21) (nx := s33_x_3) (decHints s33_P 15 [1246419578801297857,2632707036]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_d_4 : List (List Nat) := (s33_d_4_0 ++ (s33_d_4_1 ++ s33_d_4_2))
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := (LevelN_append s33_l_4_0 (LevelN_append s33_l_4_1 s33_l_4_2))
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 40 = s33_d_4.length := rfl
def s33_d_5_0 : List (List Nat) := [[w15,w13,w5,w6,w233],[w13,w5,w6,w233,w372],[w0,w37,w5,w6,w233],[w0,w13,w262,w5,w6,w233],[w358,w0,w5,w6,w233],[w14,w15,w5,w6,w233],[w14,w379,w5,w6,w233],[w14,w0,w262,w5,w6,w233],[w358,w15,w0,w5,w6,w233],[w364,w0,w2,w5,w6,w233],[w0,w360,w2,w5,w6,w233],[w15,w2,w5,w6,w233,w372],[w15,w379,w2,w5,w6,w233],[w15,w0,w2,w262,w6,w233],[w358,w15,w2,w5,w6,w233],[w358,w15,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 40) (nx := s33_x_4) (decHints s33_P 196 [3580558809740882746,16391700814274514947,360381447390708994,8870696205591720704,12857981132278800931,4914329047751404303,16402992346531709859,7732768571468873729,3017829565735002,484330748955872581,13308426309128102837,1208870235411757843,12875867941210689557,12092978411283353862,14035374220553911603,514727]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 : List (List Nat) := [[w69,w15,w5,w6,w233],[w15,w24,w2,w5,w6,w233],[w364,w15,w2,w5,w6,w233],[w15,w2,w5,w6,w233,w361],[w362,w15,w2,w5,w6,w233],[w15,w360,w2,w5,w6,w233],[w15,w307,w2,w5,w6,w233],[w294,w15,w2,w5,w6,w233],[w86,w15,w2,w233],[w15,w2,w262,w6,w233],[w0,w2,w363,w5,w6,w233],[w379,w0,w26,w5,w6,w233],[w0,w26,w375,w5,w6,w233],[w0,w375,w5,w6,w233],[w0,w26,w262,w6,w233],[w2,w377,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 40) (nx := s33_x_4) (decHints s33_P 147 [14105474273723331491,11964669941340223076,4372059060331129756,13907326828832277405,1225558806332096724,851512090848580048,7119272750639746241,7120702141120497862,1936479120539502284,4251683972896550424,2464607214977186500,4720375206383402361,14127584447834677636,1155358971]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_2 : List (List Nat) := [[w378,w0,w2,w5,w6,w233],[w86,w0,w307,w2,w5,w233],[w0,w2,w374,w5,w6,w233],[w294,w86,w0,w2,w5,w233],[w0,w2,w5,w380,w233],[w0,w2,w5,w380],[w0,w2,w5,w357,w233],[w0,w2,w5,w373,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5_2 : LevelN true s33_T 5 s33_d_5_2 := levelStep_fast (nl := 40) (nx := s33_x_4) (decHints s33_P 57 [15072718778570648512,3590253105654750,121038505662029313,1518088137105084958,1055195635126733]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5 : List (List Nat) := (s33_d_5_0 ++ (s33_d_5_1 ++ s33_d_5_2))
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append s33_l_5_0 (LevelN_append s33_l_5_1 s33_l_5_2))
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 40 = s33_d_5.length := rfl
def s33_d_6_0 : List (List Nat) := [[w0,w13,w5,w6,w233],[w14,w0,w5,w6,w233],[w25,w2,w5,w6,w233],[w15,w0,w2,w5,w6,w233],[w15,w2,w5,w6,w233],[w0,w2,w5,w6,w233,w372]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 40) (nx := s33_x_5) (decHints s33_P 211 [760725063467520,5971806236736104370,3468581297426467675,11181876999780164427,5810849362213844704,3593905699414874592,12687167985376485406,12754561395055545147,698902483942032454,1153785449279258880,14106179767440104272,11307285294220378116,14095475189912637837,1212026924953506110,914230909853503550,7801644344120968192,16146812061825110543,4]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := [[w379,w0,w2,w5,w6,w233],[w0,w26,w2,w5,w6,w233],[w0,w26,w5,w6,w233],[w4,w0,w5,w6,w233],[w0,w307,w2,w5,w6,w233],[w294,w0,w2,w5,w6,w233],[w0,w2,w5,w99,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 40) (nx := s33_x_5) (decHints s33_P 225 [3954348564132537092,12344421348112711931,3684563533120753836,2458474056580784657,15213463084382572065,2526854824868393210,1236274528193299218,2585554442591015396,3330379020195997729,2387718340713061921,11327435983606263838,2468572929882919972,1451288485230813762,3684543883645168849,1792472496610747628,1161405199393302496,12963053364583952]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_2 : List (List Nat) := [[w86,w0,w2,w5,w233],[w0,w2,w262,w5,w6,w233],[w282,w0,w2,w5,w6,w233],[w0,w2,w5,w318,w233],[w319,w0,w2,w5,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_2 : LevelN true s33_T 6 s33_d_6_2 := levelStep_fast (nl := 40) (nx := s33_x_5) (decHints s33_P 164 [1152940338593141008,1157724536555236654,14704835598889319445,364519671306724306,13925765843949130091,16232909297155129627,581320740805718146,9575008917666324736,1157443800500864288,2387209146292569424,85007289968305188,108515073925712014]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6 : List (List Nat) := (s33_d_6_0 ++ (s33_d_6_1 ++ s33_d_6_2))
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append s33_l_6_0 (LevelN_append s33_l_6_1 s33_l_6_2))
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 18 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 18) (nx := s33_x_6) (decHints s33_P 47 [13091990162172287776,2390207160691404292,2017943251257918059,73114326737410832,76]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 1519155634033205248
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(18374966859414961920,6,[1,0,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[13,18,20,26,28],[2,5,9,10,12,15,19,22,27,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8192,262144,1048576,67108864,268435456]
def s34_QM : List Nat := [4,32,512,1024,4096,32768,524288,4194304,134217728,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w0,w2,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [135136]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def stop_T : Nat := 1008820233802152960
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,8,12),(3,2,10),(4,9,25),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4278255360,5,[0,4,2,1],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294901760,5,[0,2,1,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592318504960,5,[4,0,3,1],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374686483949813760,5,[2,5,0,1],false) := mkSlice (w := 24) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,6,[4,5,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829382473034410,9,[4,2,5,1,3],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,0,4,2],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681808895,7,[5,2,0,1,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (187647121205930,6,[2,3,5,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (225176545447116,5,[2,5,0,3],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,4,3,1,0],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2863311530,5,[2,4,1,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2459565876494606882,8,[5,4,2,3],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,5,4,1],false) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (281470681743360,5,[2,3,1,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,4,0,2,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395258967641292,8,[2,4,5,0,3],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18374687579166474495,9,[2,5,1,0,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (264913582878960,4,[5,0,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592571150095,6,[5,4,0,1,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13889313184910721216,6,[4,5,0,3],false) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,5,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,2,1,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (93823560602965,4,[5,2,1,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (858993459,5,[0,4,2,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (11936128518282651045,8,[4,5,0,1,3],false) := mkEqSlice (src := 0) (dst := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17298308644996116495,7,[5,4,0,1,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s34_B s34_L (by decide +kernel)
def stop_Z : List SliceD := [(4278255360,5,[0,4,2,1],false),(4294901760,5,[0,2,1,3],false),(1085102592318504960,5,[4,0,3,1],false),(18374686483949813760,5,[2,5,0,1],false),(17361641481138401520,6,[4,5,0,3],false),(12297829382473034410,9,[4,2,5,1,3],false),(3674993371882992384,5,[5,0,4,2],false),(281470681808895,7,[5,2,0,1,3],false),(187647121205930,6,[2,3,5,1],false),(225176545447116,5,[2,5,0,3],false),(18446744069414584320,8,[2,4,3,1,0],false),(2863311530,5,[2,4,1,3],false),(2459565876494606882,8,[5,4,2,3],false),(12249977906276641280,5,[2,5,4,1],false),(281470681743360,5,[2,3,1,0],false),(3689348814741910323,9,[5,4,0,2,3],false),(14757395258967641292,8,[2,4,5,0,3],false),(18374687579166474495,9,[2,5,1,0,3],false),(264913582878960,4,[5,0,3],false),(1085102592571150095,6,[5,4,0,1,3],false),(13889313184910721216,6,[4,5,0,3],false),(3472328296227680304,6,[4,5,0,3],false),(6148820867675914240,4,[5,2,1,3],false),(93823560602965,4,[5,2,1,3],false),(858993459,5,[0,4,2,3],false),(11936128518282651045,8,[4,5,0,1,3],false),(17298308644996116495,7,[5,4,0,1,2],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,2,3)]),(1,[(3,1,2)]),(0,[(1,2,3)]),(2,[]),(3,[(1,0,3)]),(4,[]),(5,[(1,1,3),(0,1,4)]),(6,[]),(7,[(0,1,4),(1,1,3)]),(8,[(0,0,1),(1,0,3)]),(9,[(0,0,3)]),(7,[(1,1,3),(3,1,4)]),(10,[(1,0,3),(0,0,2)]),(11,[(1,0,2)]),(4,[(3,1,3),(2,1,3)]),(1,[(1,1,2)]),(12,[(2,0,3),(1,4,1)]),(13,[(1,0,3)]),(14,[(1,0,2)]),(15,[]),(16,[]),(12,[(2,2,3),(0,2,3)]),(15,[(3,1,4),(3,5,2)]),(9,[(2,2,3)]),(17,[(0,0,4),(1,0,2)]),(16,[(0,0,4)]),(16,[(3,0,4),(0,1,3)]),(0,[(0,0,1)]),(16,[(3,1,3),(3,0,4)]),(10,[(3,1,2),(3,5,4)]),(18,[]),(4,[(1,0,3)]),(19,[]),(4,[(0,0,3)]),(16,[(0,0,4),(1,1,4)]),(12,[(0,2,3),(0,0,3)]),(16,[(0,0,4),(0,2,4)]),(10,[(1,0,3),(3,0,2)]),(16,[(0,0,4),(2,2,4)]),(12,[(0,2,3),(2,0,1)]),(16,[(0,0,4),(3,1,2)]),(12,[(2,2,3),(1,4,1)]),(5,[(1,1,3)]),(17,[(1,0,2)]),(10,[(1,0,3)]),(12,[(3,2,3),(0,0,3)]),(16,[(3,0,4),(0,2,4)]),(16,[(3,0,4),(2,2,4)]),(12,[(3,2,3),(2,0,1)]),(8,[(1,0,3)]),(16,[(0,0,2),(1,5,4)]),(12,[(0,0,2),(3,4,3)]),(15,[(3,0,3),(0,5,4)]),(4,[(3,1,3)]),(12,[(0,0,2),(1,4,1)]),(16,[(0,0,2),(2,2,4)]),(15,[(2,0,4),(3,0,3)]),(15,[(2,0,1),(3,0,3)]),(16,[(1,1,4),(0,5,0)]),(12,[(1,1,3),(0,4,2)]),(16,[(1,1,4),(0,5,2)]),(10,[(1,0,3),(1,1,2)]),(16,[(3,1,2),(2,5,4)]),(16,[(0,2,4),(2,2,4)]),(16,[(0,2,4),(3,1,2)]),(15,[(2,0,1),(0,0,4)]),(4,[(2,1,3)]),(16,[(2,2,4),(3,5,0)]),(12,[(2,0,3),(3,4,2)]),(10,[(1,0,3),(3,1,2)]),(16,[(2,2,4),(1,5,1)]),(10,[(1,0,3),(2,1,2)]),(16,[(3,1,2),(1,5,4)]),(16,[(0,0,4),(1,5,1)]),(20,[(2,0,3)]),(21,[]),(9,[]),(20,[(1,0,3)]),(8,[(0,0,1)]),(22,[]),(3,[]),(12,[(0,2,3),(1,4,1)]),(7,[(0,1,4)]),(5,[]),(23,[]),(24,[]),(0,[]),(11,[]),(1,[]),(25,[(0,2,4)]),(17,[]),(10,[]),(7,[(3,1,4),(3,5,0)]),(8,[(3,0,1),(3,4,2)]),(21,[(0,0,3)]),(8,[(3,0,1)]),(21,[(0,0,1)]),(10,[(3,1,2),(3,0,2)]),(21,[(0,0,1),(3,4,3)]),(8,[(0,1,2)]),(7,[(0,0,4)]),(8,[(3,1,2)]),(7,[(2,0,4)]),(10,[(3,0,1),(3,5,2)]),(4,[(0,1,3)]),(17,[(3,0,4),(1,0,2)]),(10,[(3,0,1),(1,5,2)]),(21,[(2,1,3),(3,1,3)]),(21,[(1,0,3)]),(13,[]),(14,[]),(15,[(2,3,4)]),(5,[(1,1,3),(2,1,4)]),(15,[(0,3,4)]),(5,[(3,1,4),(1,1,3)]),(5,[(1,1,3),(0,0,1)]),(15,[(3,1,3)]),(15,[(0,1,3)]),(5,[(3,0,1),(1,1,3)]),(5,[(1,1,3),(0,1,2)]),(15,[(3,0,3)]),(17,[(0,0,1),(1,0,2)]),(10,[(1,0,3),(0,1,2)]),(5,[(1,1,3),(1,0,4)]),(16,[(1,1,4)]),(5,[(1,1,3),(0,2,4)]),(16,[(0,2,4)]),(5,[(1,1,3),(2,2,4)]),(16,[(2,2,4)]),(17,[(1,0,2),(0,1,4)]),(5,[(1,1,3),(3,0,2)]),(16,[(3,1,2)]),(17,[(2,1,4),(1,0,2)]),(12,[(0,2,3)]),(20,[]),(15,[(0,3,4),(1,5,1)]),(15,[(0,3,4),(3,5,1)]),(17,[(3,0,4)]),(17,[(3,0,4),(0,0,4)]),(7,[]),(26,[]),(5,[(1,0,1),(0,1,4)]),(5,[(0,1,4),(3,0,1)]),(5,[(0,1,4),(0,1,2)]),(15,[(0,3,4),(0,0,3)]),(5,[(3,1,2),(0,1,4)]),(16,[(0,1,4)]),(15,[(0,1,4),(0,3,4)]),(15,[(2,0,1),(0,1,4)]),(10,[(3,0,2)]),(5,[(0,0,2),(0,1,4)]),(16,[(0,1,2)]),(15,[(0,0,1)]),(5,[(1,1,4),(2,5,0)]),(5,[(3,1,4),(3,5,2)]),(5,[(3,1,4),(3,0,1)]),(16,[(3,0,4)]),(5,[(3,1,4),(0,1,2)]),(17,[(0,0,4)]),(10,[(1,1,2)]),(21,[(3,0,1)]),(5,[(0,0,1),(3,5,4)]),(15,[(0,1,3),(3,5,4)]),(10,[(3,0,1)]),(5,[(2,0,1),(3,5,4)]),(5,[(2,0,1),(3,5,2)]),(5,[(0,2,4),(2,0,1)]),(15,[(2,1,3)]),(5,[(2,0,1),(2,2,4)]),(21,[(3,1,3)]),(5,[(0,1,2),(0,0,4)]),(15,[(2,0,4),(0,0,3)]),(15,[(2,0,1),(0,0,3)]),(5,[(3,1,2),(3,5,4)]),(5,[(3,1,2),(1,5,0)]),(5,[(3,1,2),(0,0,4)]),(5,[(0,0,4),(3,5,1)]),(15,[(0,1,4),(0,0,4)]),(5,[(3,0,2),(0,0,4)]),(5,[(0,2,4),(3,5,1)]),(15,[(0,0,4),(3,5,3)]),(10,[(3,1,2)]),(5,[(0,0,2),(3,5,1)]),(15,[(0,0,1),(3,5,3)]),(5,[(0,0,2),(3,5,4)]),(15,[(0,0,1),(3,5,4)]),(5,[(3,0,2),(3,5,1)]),(15,[(2,0,1),(3,5,3)]),(5,[(3,0,2),(1,5,4)]),(5,[(0,1,4)]),(5,[(1,1,4)]),(10,[(1,0,2)]),(5,[(2,1,4)]),(5,[(3,1,4)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(5,[(1,0,1)]),(10,[(1,0,1)]),(5,[(3,0,1)]),(5,[(0,1,2)]),(15,[(0,0,3)]),(5,[(3,1,2)]),(5,[(0,0,4)]),(15,[(0,1,4)]),(5,[(1,0,4)]),(15,[(1,1,4)]),(5,[(0,2,4)]),(15,[(0,0,4)]),(5,[(2,2,4)]),(15,[(2,0,4)]),(5,[(0,0,2)]),(17,[(0,1,4)]),(5,[(3,0,2)]),(15,[(2,0,1)]),(17,[(2,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[11,13,14,15,25,26,27,28,30,35,37,39,42,43,57,58],[0,3,5,6,7,9,17,18,19,20,22,24,29,31,33,34,38,41,45,46,47,49,50,51,52,53,55,56,60,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2048,8192,16384,32768,33554432,67108864,134217728,268435456,1073741824,34359738368,137438953472,549755813888,4398046511104,8796093022208,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,8,32,64,128,512,131072,262144,524288,1048576,4194304,16777216,536870912,2147483648,8589934592,17179869184,274877906944,2199023255552,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,36028797018963968,72057594037927936,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 215 215 2147483647 16 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[3,32,7,4,75,2,5,91,87,86,49,80,44,90,15,139],[30,12,19,20,83,8,13,17,24,6,25,88,43,42,9,51],[109,10,35,16,39,21,18,114,45,95,110,54,196,31,122,41],[100,116,117,78,59,167,68,61,119,126,36,37,85,105,123,149],[163,46,48,124,66,94,127,128,131,195,108,115,33,82,148,189],[69,152,162,215,223,58,64,67,104,161,165,221,224,50,55,65],[229,99,103,111,118,125,137,143,164,193,206,219,220,222,38,227],[217,218,225,226,133,157,166,179,199,202,208,210,212,216,11,60],[71,228,232,234,235,101,102,237,238,244,245,130,145,159,184,198],[204,230,231,81,84,236,96,239,113,249,250,134,150,270,182,185],[186,190,192,194,201,203,29,40,76,233,121,240,241,242,243,246],[254,255,140,141,154,281,282,178,284,200,300,73,112,247,248,251],[252,132,253,256,257,258,259,260,261,142,264,265,266,155,158,267],[269,160,273,275,276,278,172,173,283,285,287,188,296,0,14,34],[47,53,63,70,72,74,79,92,98,107,129,136,262,263,144,146],[153,156,268,271,272,274,277,279,280,168,171,174,176,180,286,183],[187,288,289,290,291,301,1,22,23,26,27]]
def stop_d_3 : List (List Nat) := [[w381,w382,w11,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w382,w383,w11,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [2079]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w254,w0,w47,w6,w384,w385],[w386,w0,w47,w6,w233,w385],[w387,w332,w47,w11,w6,w385],[w382,w5,w11,w6,w233,w388],[w389,w382,w5,w11,w6,w233],[w382,w5,w284,w11,w6,w385],[w390,w382,w5,w11,w6,w233],[w391,w5,w38,w11,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 4 [394323423919]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w392,w0,w5,w6,w384,w385],[w382,w393,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 10 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w247,w0,w47,w11,w6,w384,w385],[w394,w0,w47,w11,w6,w233,w385],[w200,w0,w11,w6,w233,w384,w385],[w0,w47,w284,w11,w6,w384,w385],[w0,w47,w395,w11,w6,w233,w385],[w0,w47,w396,w11,w6,w233,w384],[w0,w47,w397,w11,w6,w233],[w350,w387,w0,w47,w11,w6,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 24 [12837016723423168543,30518272112460746,89388459]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w398,w399,w0,w5,w11,w233],[w382,w5,w11,w6,w233,w385],[w391,w5,w11,w6,w233,w385],[w0,w5,w400,w6,w233,w385],[w247,w0,w5,w40,w6,w384,w385],[w394,w0,w5,w40,w6,w233,w385],[w332,w47,w5,w40,w6,w233,w385],[w354,w47,w5,w40,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 77 [376959817853128811,14100835236765743877,17560441806975811384,12618576185353387779,5918851159327755058,2461137697531617980,10029676838231235525,12888137698324491436,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w47,w5,w40,w6,w401,w233],[w402,w0,w2,w47,w6,w233,w385],[w403,w247,w0,w2,w47,w6,w385],[w86,w404,w0,w2,w6,w233,w385],[w405,w86,w247,w0,w2,w6,w385],[w355,w405,w86,w0,w2,w6,w385],[w406,w2,w407,w5,w6,w233,w385],[w382,w2,w5,w408,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 12 [1008753247596297650,201157805620161]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w409,w382,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 10) (nx := stop_x_5) (decHints stop_P 6 [3218526290100527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 25 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w0,w47,w5,w11,w6,w233,w349,w385],[w200,w0,w47,w6,w233,w385],[w0,w47,w11,w6,w233,w384,w385],[w387,w0,w47,w11,w6,w233,w385],[w0,w47,w11,w318,w6,w233,w385],[w0,w47,w11,w6,w233,w349,w385],[w0,w47,w11,w410,w6,w233,w385],[w398,w0,w47,w11,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 243 [12891024132322547122,13970762056180051903,135774389070070762,17432095718221815646,4554897553640993107,7905747929560736352,16981674201637196251,15842369116440837355,12695377629481533718,76896772100461514,12321888140094368939,2261195287559058411,12337266167338752817,3942543797169604291,12892621819850989275,2759287868099842606,5938958550422564694,1298925088819346667,7734648020401456662,2442836299092830990,2310068208724026219,3292762132519796582,2789253200593800043,3691]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w47,w11,w6,w411,w233,w385],[w412,w0,w47,w11,w6,w233,w385],[w0,w5,w11,w6,w233,w413,w385],[w86,w0,w11,w6,w233,w349,w385],[w86,w0,w11,w410,w6,w233,w385],[w398,w86,w0,w11,w6,w233,w385],[w412,w86,w0,w11,w6,w233,w385],[w257,w0,w5,w11,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 305 [486455468839725995,13170333365767770959,3942538273533835958,1153375516660801131,7740521327328949859,3514760701496903347,1038984282328749744,1238807846217634651,6585218901152482844,1945556233501131296,15978123718238019611,3299769408271725138,3832038965454725842,7710549656272502866,17716277329593192463,69055993430893824,2306443569980985088,7362456076441119539,7710766344855094703,2310155684455075855,17567194375803432992,5706064173343335280,68498843036038579,3215623108970231221,7327856208857799212,1953161581200217526,6565709159486178240,3020015084962067]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w5,w11,w6,w414,w233,w385],[w399,w0,w5,w11,w6,w233,w385],[w0,w5,w11,w6,w233,w415,w385],[w398,w0,w416,w5,w11,w6,w233],[w412,w0,w416,w5,w11,w6,w233],[w417,w0,w5,w11,w6,w233,w385],[w0,w5,w11,w318,w410,w6,w233,w385],[w412,w0,w5,w11,w318,w6,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 301 [1302608107663045323,3414398902266343953,14092463658643234,3192033651791245852,3521563559972246828,480508694699791972,14178822891522824987,1183023186112680020,10515993106762258095,1563079142169336656,12925812632907354387,13987110642330786613,6608295444126634273,1953210891350902374,17301452336840508731,17334905821211975474,5793429825896075314,16918302812754022,1005903722254654299,12704754650272780435,7363779128323749205,1953185770434665563,6582921509629244188,12806744080429462835,6573623416106103233,6574195757517316659,3690054711986434907,53588763]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w418,w5,w11,w6,w233,w349,w385],[w0,w418,w11,w6,w233,w349,w385],[w0,w418,w11,w6,w233,w385],[w419,w0,w11,w6,w233,w349,w385],[w0,w5,w11,w6,w233,w420,w385],[w421,w0,w5,w11,w6,w233,w385],[w398,w0,w5,w11,w410,w6,w233],[w412,w0,w5,w11,w410,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 235 [2576671087528841826,6251605547023150514,2242249457128028703,15759153018349994954,1590352439141847865,4230782386131834385,16149586235862485683,14651003277087023653,2510020544077900979,14212158817308974627,7016983302079957938,12808718225540140901,2536021034389348801,1235787443088403490,14650827663209264738,3220886055176969763,3580845152554954530,1980164512562691250,3684442827883524891,3403511596758184738,1953350530076029428,3355955]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w398,w0,w422,w11,w6,w233,w385],[w398,w0,w423,w11,w6,w233,w385],[w0,w423,w11,w6,w233,w385],[w0,w5,w11,w6,w233,w424,w385],[w425,w0,w5,w11,w6,w233,w385],[w0,w5,w11,w6,w426,w233,w385],[w0,w5,w40,w6,w233,w384,w385],[w0,w47,w5,w40,w318,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 285 [10445644208399920306,2788330475460112896,3220638891152572661,13167433671732757195,2788295291506467622,2242248247498987184,13676062952129625276,1301855215615292349,10444458999059714326,16626198471198850079,17549464270586130993,7003979418716810258,3930221402977680225,1953466146020783030,14563545098260652595,13453772003242758850,13957132165666947514,6175942886171583921,8354963680066775899,2386384208078750252,12621812210111504737,16308929953522007849,1953191910745199154,4547539555267494428,17645416341060341556,2531924088289149704,15811072595171991569,19]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w47,w5,w40,w6,w233,w349,w385],[w350,w0,w47,w5,w40,w6,w233,w385],[w319,w0,w47,w5,w40,w6,w233,w385],[w29,w0,w2,w47,w6,w233,w384,w385],[w247,w0,w2,w47,w5,w6,w384,w385],[w394,w0,w2,w47,w5,w6,w233,w385],[w0,w2,w47,w397,w5,w6,w233],[w427,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 144 [3752958280580442866,17753098316321857857,12859448936763806733,17346651409890751293,18143608355107135299,10226290037698461362,795884852677228895,13874783379524211648,486407383019253510,12722669294073151535,152841255956556547,13498838264627050649,10655831229019667336,16221403748368435541,25238418841]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w403,w0,w2,w47,w6,w233,w385],[w428,w0,w2,w47,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w429,w385],[w0,w2,w5,w430,w318,w6,w233],[w405,w86,w0,w2,w6,w233,w385],[w0,w2,w5,w6,w233,w431,w385],[w432,w86,w0,w2,w6,w233,w385],[w425,w86,w0,w2,w5,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 221 [2455583279803135823,12768849607114293265,2244396436712788258,13236089994373290194,5300736830403557304,8574856676244632619,14626492369864477424,11598071910519349004,6141567755617321024,6985510669014774709,10376592682463073807,17046282960711012224,10050727442423520014,1347026354467605371,8889923060328740651,1564454545324587383,773124968613483025,12326657367284154512,1589196361194345809,15776362097528466521,38844828427]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w433,w257,w0,w2,w5,w6,w233,w385],[w257,w0,w2,w5,w434,w6,w233,w385],[w257,w0,w2,w5,w410,w6,w233,w385],[w0,w2,w5,w6,w435,w233,w385],[w0,w2,w5,w436,w6,w233,w385],[w0,w2,w437,w407,w5,w6,w233,w385],[w438,w0,w2,w407,w5,w6,w233,w385],[w0,w2,w407,w5,w410,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 104 [6275607755367075847,55689946917987056,8070468230595524528,770875001120405291,13040659047104442487,72492431751970827,8118621077651914755,15833667071356439303,8842665529970094842,44469]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w2,w5,w6,w439,w233,w385],[w440,w0,w2,w5,w6,w233,w385],[w398,w399,w0,w2,w5,w233],[w405,w0,w2,w5,w318,w6,w233,w385],[w0,w418,w5,w441,w6,w233,w349,w385],[w405,w398,w0,w2,w5,w6,w233],[w412,w405,w0,w2,w5,w6,w233],[w382,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 267 [868171750137509423,13238533127566128687,1005067064082109208,8608017240537762982,5736349683187831308,8840921312667416506,898317695792061879,879205751641060597,6609120416024803119,881386491108415675,10738153356860603269,10065751375940400528,2299915247885203584,881363074824530681,9271525640032224176,8583306122494938921,14483585782033418376,536737853922183179,6854070274078312619,807001703149720825,13182251307713662092,16771738767995976460,14466609576654979889,12732574106985214904,3678089852243468483,4051885825226128139,33595]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w2,w5,w442,w6,w233,w385],[w391,w2,w5,w6,w233,w385],[w0,w2,w443,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 25) (nx := stop_x_6) (decHints stop_P 95 [8868129642241629164,3146627477309979531,2173268945719569195,4596981024480349020,8354781751521620147,14684368954097410018,1288658153594052555,914427810939003422,16329508954241753374,24065]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 75 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w47,w5,w11,w6,w233,w385],[w0,w47,w11,w6,w233,w385],[w49,w0,w5,w11,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 179 [7977612232520109803,1612688814506437422,1279334628865770230,1505892341174571355,1614002144177165030,13164263446628646374,16962296633502380038,6048728404454276046,13185255136142910449,17797094809861028719,7740283673398820611,1229816311661589055,1651520760001511724,1257613823903716854,6800454889690436033,10320774317535404747,3503771999667096257,6160946]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w86,w0,w11,w6,w233,w385],[w0,w262,w5,w11,w6,w233,w385],[w282,w0,w5,w11,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 162 [16639505928435512038,18214159898457009355,17888117255804292864,7273329894975560480,1351380411194806107,2250676069418668063,12322398077623907264,2022422816420356576,1274819301024403905,1614001594345849115,6777281602481295334,1612681953198391569,7357774676079941590,3413271196695466262,412412738503680825,3485757605451785758,385054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w416,w5,w11,w6,w233,w385],[w0,w5,w11,w318,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 171 [6800825497083363601,1971203197982561757,1006016175686949853,1257895253238681991,3342038597155022577,6876809430115769953,6599166405278379547,12954256632069562172,14067605501733778874,4369558902005938867,12327305571412062495,4230482172542449078,13452568037936183987,12913427302718322229,13094978647838340805,13453344755722598085,5628556097866111797,17558186648221334607,212]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w5,w11,w6,w233,w349,w385],[w0,w5,w11,w410,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 194 [3299785013869720335,17524367461953227723,3526929987285011248,2243396456712318155,15219273097248117752,15070770032519792114,2886627946760666978,2886667666581730002,14784614943140876070,1016728458838693903,2428877413310225205,15549292384242896463,11744177024459036623,11743751189381182149,1991419756924582780,7282440577638890526,265787132441068272,16057300717158907167,15258159115493365342,2034320076810670527,5700419072340242885,3322518478416853852,1151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w398,w0,w5,w11,w6,w233,w385],[w0,w5,w11,w6,w411,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 188 [12753264791851348210,4102887451448119056,1108557583757796849,3413501752100241660,14628183411154239055,14684888170534734607,13479049044962560802,1081466374794109372,13280864135457826041,3729247943954330081,2531900520062366527,12707816773810867995,13453313376122225605,6605422394167444421,64653352725265468,1181545115335809311,14245415288288511659,13093871135323024470,1971199684977142634,14606457072835603230,16265523764074494641,24509527477]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w412,w0,w5,w11,w6,w233,w385],[w0,w47,w5,w40,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 174 [431134740680803827,7331032471661075216,3859358122774433635,12689836559908486735,430592623529362869,6558915821418814515,1364762882459053595,5700249821897513731,3700651796921967033,4417804605083032411,6570218902191827187,4474677088910126619,10663056340692963439,10662623603225870252,1711282075305369772,1285479801006657857,13744905781122240769,1184233467325538543,9869215649261138014,6162831]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w49,w0,w2,w47,w6,w233,w385],[w0,w2,w47,w5,w6,w233,w384,w385],[w387,w0,w2,w47,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 195 [2283883541795881697,6778112130355555102,16158541758469316128,6778499209791421969,10309226599855030754,2211477134101952762,8650836476496384143,18099881214917806321,12757337833645060369,3666265521562648992,2143065044444786196,16999718534918111233,797894745601847949,7710181587459105089,1788986614482073264,18261840034562963665,3320911142192935179,12754477685754895151,1004899759788069136,168]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w2,w444,w5,w6,w233,w385],[w445,w0,w2,w5,w6,w233,w385],[w0,w2,w47,w6,w99,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 277 [9339086500580264888,10067049428359912433,30236023153996728,1707281079738242993,14101809236997824907,12817609775200824064,16213262922895004338,12718283024166532505,43639275064945414,7715082913914226608,11529338701196891911,1997552597749235712,13275269785049202944,10761652438624332555,73947311133899532,13082976069055742209,483767525837602899,16310962671254704610,1513311388787130545,18096302496990496498,9162431752023573218,3323956695986279191,369858747011621376,48]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w2,w47,w6,w233,w281,w385],[w282,w0,w2,w47,w6,w233,w385],[w0,w2,w47,w416,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 234 [807000958076522980,4071043715831463691,4643001814697374787,4898566482939819028,5335379766268658939,12840646420444824255,41711076082003968,2287741826208293187,1458623455845147131,3508833312230424622,16144009606819000499,16144053642217143825,16149400159000805649,2030945400231046981,483777436487488857,6123506946168020496,7740351010811147413,5626154919018959104,207459419056641815,482043949476763993,36971]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w446,w0,w2,w47,w6,w233,w385],[w0,w2,w47,w5,w318,w6,w233,w385],[w0,w2,w47,w5,w6,w233,w349,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 221 [16151563007539011648,6165709441687687234,2162016677825222137,4611804125781579073,402386558716543233,15260676497120193387,16936889354798289864,17459318308055593503,285335116201277709,2358214926393306203,4806098551325174546,1020922569791961771,4846317212126589471,13372095555263217969,15842268386729628141,796676212596104345,2886640176031001436,18099881286858972974,3427136729963761442,4543888094802041647,15783750362060694035,649509182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w2,w47,w5,w410,w6,w233,w385],[w398,w0,w2,w47,w5,w6,w233,w385],[w0,w2,w47,w5,w6,w411,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 247 [13244725622691317696,8935965228198324174,1131242571284023232,15853885060675538960,108094598745490352,12682148645840159049,7710200082272589494,13813205175431135851,12763236601422610991,14749291026455574198,3174758464392380421,12695685695628386336,13512999902347264,1653877054081466512,1656956807170584320,441204389280743791,3436810092440978975,74864651544822011,33507274249644801,193583110950917,7710328273600624937,2411]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w412,w0,w2,w47,w5,w6,w233,w385],[w447,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 201 [1166361602370038684,1225278716632939563,678754444425379888,13878969155598272960,3389451970984873737,540442963404074497,11024970218282877047,4157016740704205065,10031966610975034267,3112342154781996978,3979918878346252834,12835454531424912311,881310294815273136,2464562212019256076,4847071807187657764,12836140968399057987,161882572532003]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w2,w5,w6,w448,w233,w385],[w49,w0,w102,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 184 [6607387604088409010,12950252141330152376,443112360052636547,12865473184866480866,306289876649780259,288300998371771463,5925374885313541440,11797267956752326688,1927841378431160866,2287741851057347601,76854836564398369,13885127744936870161,7016909351076707013,16311494958179704353,24065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w2,w5,w6,w233,w413,w385],[w449,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 172 [2471654674770744530,5564675757318540877,8355533337326885709,12932971240139920594,798491743297043240,3103174838706703122,2463486700214228147,266313480736027171,593229406616490272,6636530805471983367,8868022079563306929,8174333821351813499,3873291264263840257,16167399162085421235,26460719563288081]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w450,w0,w2,w5,w6,w233,w385],[w0,w2,w5,w6,w451,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 166 [12760863239388639505,2513425835554969784,16285318279252873905,16198184763488607761,16222776326805929489,1153247763842997797,9921430644952117800,16145932982606345144,12716767526881714705,10380798369462369064,1157707684897714193,160767430996553729,16145703765646377518,130]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w0,w2,w5,w430,w6,w233,w385],[w0,w2,w5,w430,w6,w233],[w282,w86,w0,w2,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 246 [13526649766825118644,4289884621127388089,7208107995129690171,5239229293711282276,6053968558910293077,4252529455752562436,8462281567971065920,5018057066573092037,9621255129333478804,9159905908649361600,10948471249189177737,9910593741786473544,4662510707633342476,17704796509395005617,1310929323000512352,1251518015251694386,810155627841272385,17343559195001817907,307146662846660649,216185082911777600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w86,w0,w2,w416,w6,w233,w385],[w86,w0,w2,w5,w318,w6,w233,w385],[w86,w0,w2,w5,w6,w233,w349,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 237 [537059883062761444,6165889657257256023,4707404005687337977,6144615321354343951,1522538922226504420,10400383378453500089,14109436029122402640,13450917427687468739,1923365980100276912,13745235311409019407,11101159760066574762,13748575679378538911,3030660821179932912,4662092253199541775,1090145520418761231,11034398577618096674,11741152382099901276,17362847653984611115,14005170738866315213,4552344010710103493,2459303093432434216,2375980996380410401,131218]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w86,w0,w2,w5,w410,w6,w233,w385],[w398,w86,w0,w2,w5,w6,w233,w385],[w86,w0,w2,w5,w6,w411,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 235 [2463433617930222812,4529371431892052,10914263644531014493,3376799069309426821,15865551316140162335,801676212778912065,2516422510061311243,6641896855872151554,2355945632952357602,4478210515365904907,10914263643154746112,2760584465843379333,167776221213622786,7061296511518510850,18062601122163420268,13455255491357440437,14436701452277298099,6912159892997185230,6985752567555876283,812230754158334032,2481370913667896587,2533323930402969]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w412,w86,w0,w2,w5,w6,w233,w385],[w257,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 196 [9889841696087941363,17469740911013348540,1086567391236067168,17999136255568286242,14527602264874096,1118466621606044474,218159991859033319,793453042624467763,16283251105538761200,8212515266353036831,12894380962824527755,1093050528370438604,11238459128415953586,17429487026267939320,16283508524335213281,2262486100775854586,12042356072396190199,12760702155950279499,1894630834547388688,549173214270103568,20133317406]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w452,w0,w2,w5,w6,w233,w385],[w0,w2,w262,w5,w410,w6,w233,w385],[w398,w0,w2,w262,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 238 [10018169412756549760,9228280738090780848,1225102727667785728,5452264311426288257,6165742357223352490,72340297546939305,577933384937902337,4326840143012825646,1139411533677446703,14399916554738991853,72528119517417478,8574942684281577605,12330296884252999687,792829110243810059,15476276909951433739,1161973367238209799,13452446415703834641,17297117739499696128,793264662727684147,50067567765639408,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w453,w0,w2,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w454,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 211 [2484621137182044706,2389080103158188939,12818066021434962610,2821261223982681378,13885128488953060904,2747857452617741109,6072333563800583718,5455047949222457826,4289884620969455803,13081753758530779195,6143020272485140569,8883548706775448388,306342653744928949,4614596445913235515,2708112005498508288,1184461251024324869,293539416837]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w282,w0,w293,w5,w6,w233,w385],[w0,w2,w5,w6,w455,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 177 [8888717372372136209,1250612404351775713,3508833105190392065,1288129597092354979,12913427287859356001,16238641144330788357,1570825113088040497,13887326787675210466,2716256616557097781,10027179406099931666,12763783131935277794,1374385285674183458,2453087549401399563,586226898622423552,12890285831]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w456,w0,w2,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w457,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 172 [12760863239388639505,12817661782978664632,9228171478847001106,4074547341491419323,834073294744370051,16383560180079528755,6345573779979656705,12718371522024606645,6418157311366987785,10018169462688779413,1801721402706560944,1225285867069837328,8277654462727959952,300728782450688]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w2,w407,w5,w6,w233,w385],[w0,w2,w5,w458,w6,w233,w385],[w0,w2,w5,w458,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 274 [15202387432519476388,3435454474936364335,18073784038646397613,5238947818734570194,3335561262248780900,12762815702037083371,8284540816299242164,16481554268427875063,12245548747301446817,11838737164436436783,18138734522571989156,12271088895809664497,11912285588439805727,13531271546844628544,5018052022429322071,312723906509488192,4629771063247176709,12282846775246923141,17316605022665288357,11838655021663487312,2283078373110752420,5400373013607554991,6794325776136430692,11868316082586825914,10794170]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w283,w0,w2,w5,w410,w6,w233,w385],[w398,w283,w0,w2,w5,w6,w233,w385],[w0,w416,w5,w459,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 229 [3449707509987134271,13600602996033141563,765368246741083610,14645571149714755408,2256568306481542131,4702158978059981309,3389817073109238704,1103646593235362043,12878801846091689989,12299526343430747376,15476280227545234443,13452446402818950170,17504362264232153328,3133656241749811,843572056052682997,13046660046628387087,4474349049239375616,9821318916070122232,1246964390725958476,13912060228558486348,1972824787567513872,6418722048043049313,1955393134851269365,13271575198249902520,33505]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w0,w2,w5,w6,w414,w233,w385],[w399,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 221 [14042887886455116258,12913439410344860453,2387600435054664880,3326104566846618414,2821243624818283008,72351245562291986,2458974338852725009,8102048482639094315,13027142736446227746,6391954452928810073,12182543879415099771,6271139634934944437,14177696991540462665,1534601900885067092,5500386171987382092,1207405694782801198,5821348439331021023,4679339516649050245,2384]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w2,w5,w6,w233,w415,w385],[w0,w2,w416,w5,w318,w6,w233,w385],[w398,w0,w2,w416,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 305 [951118312179310093,940471338656412430,1001752748565216155,15047424453429481741,268158618305247152,1373891503516750768,1160252435222433969,3653302391277851440,9439689615489369010,14510383131687060539,935866545035141059,14060117416678797257,10533721766462076342,3533981119407799804,11147318069496032145,8040002717899559961,6366250938920204031,9625758956930428731,5513869345652716987,312023842209155152,13511845964061964152,629097379245306671,17346603197666145624,18156348977938204722,4268018484867829695,9194187173593051951,4254090035016514314,1404408000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w412,w0,w2,w416,w5,w6,w233],[w0,w2,w5,w6,w460,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 194 [5513959302772407173,6091129509735844688,10067928313622779908,10065716741348765883,844490057015055744,11509504443539259880,8578296515034175755,9489229249913051143,6453869625817979146,6629828744974588219,807089963144317360,553975878571516107,16324150828405928059,504692333766413825,12189193992310279,16145528290464694448,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w2,w461,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w462,w385],[w446,w0,w2,w5,w318,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 239 [2164455231050482148,14551351165886367065,8865529908813327112,208385217749059760,74146051598084971,7714842268274786368,6438184524191921847,16431021157545372416,3678579669575867905,698058607975925771,12701052837355193918,16160851200599689991,12690637839022452756,8637977615676407810,14322174639185924208,4850430308421287206,11073000920805083824,17352311913180019708,4702316880965213969,6148455501425531289,5863624103287]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w353,w0,w2,w5,w6,w233,w385],[w417,w0,w2,w5,w6,w233,w385],[w0,w2,w5,w318,w410,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 277 [1707177557764976913,16247715395947509937,5409580900953494193,11596794428317151505,5452226421728091386,12912017911124200243,3319349605313426336,4159781645611900442,14462056470054222747,3112475814709508027,12930805584482235251,11761335869215648338,1127513622063559866,10608525863330713841,4220780307975349050,9592163613821207971,827638937964329299,17945539654127438204,18244031629141757794,11599404572810684098,8623116940877732735,8607313626127316267,13334643490132580435,2581638062193910442,611125]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w412,w0,w2,w5,w318,w6,w385],[w0,w2,w418,w5,w6,w233,w349,w385],[w0,w2,w418,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 241 [14104213845962406547,11903631960986336315,14410049837636175866,12275180471057599402,3602122352917194045,6040406353537874446,18175751383766639418,4011145572394635061,11370355182068650901,16321323909513028142,11685481410134525426,6691457629853199147,2692887672478905122,2279369105834171147,2168959983854620970,12762643796314411421,10022674637989710615,17501584162410864401,12820373826372235937,1346905116057348882,12889619961501651226,423580099165576720]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w419,w0,w2,w5,w6,w233,w349,w385],[w0,w2,w5,w6,w233,w420,w385],[w421,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 230 [2500259627456514908,16073154857676223162,13884850304141043196,3701433873358766629,1089344110176644879,13511437679881431330,13275269785045863352,13283848187627157595,1221099971410234299,17848404080388351055,10749197906540137284,9548007052743661858,12626731703642969169,5919184733139531055,13054623856503518498,3004634592676393139,2389074438096321320,2173024805670953508,14664626942155394232,143603155536166069,5935689116481696523,867391970]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w0,w2,w5,w410,w6,w463,w233,w385],[w405,w0,w2,w5,w410,w6,w233,w385],[w405,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 210 [2292879666132271848,9588114116438986573,901034393946637632,13103223736230248648,558587926508065715,9223508513985122312,9256873950984995444,1159695531581112398,9279680784154789120,1851280165427009520,1781368367949803931,1234392986129469835,1662138398073229681,4548099903650328599,14119005575882705292,11029583635627654920,2162518421740253903,908459417371538145,4115669817699849]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w398,w0,w2,w5,w410,w6,w233],[w412,w0,w2,w5,w410,w6,w233],[w398,w0,w2,w5,w422,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 225 [2843912627088949986,13597998455163068594,5702343842653659739,12817910291782553135,2171776487541224240,4824395285422914435,4202477169409229699,18137173789491999363,13387994134396582833,13511705479700061275,17595355887041639471,17524684088629392817,11495585048199180209,6302518517393733982,9383588007878801466,2306124492277211778,9857126905162019339,17895109736195395826,9619885825797326144,138067525879]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w398,w0,w2,w423,w5,w6,w233,w385],[w0,w2,w423,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w424,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 278 [2310632494258269138,12682711735688981280,3174758465299024860,3469868345265758240,13546494481137840,2288376627168673920,2168960121293574444,7740285795456242109,8869753202102336272,2441485299515201713,1183157026921652014,797450226178845470,1301823354026696977,12691339510343076654,2938812090949830326,2201190455450939020,14535588539786317579,6884917206891870648,8874556589538577455,4262870951919298739,3533930646458802699,5905660623760437556,3112588922269839583,13051186201386726258,3115227857626537504,725039987]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w432,w0,w2,w5,w6,w233,w385],[w425,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 203 [1707206145067299089,16247715395947509937,1230803701261734179,3961539227033211159,18060765643416739354,14959072247625419318,6481490332877540260,16187261671681663713,11050068337011692726,10687490196713813371,5959584699434815828,18029583544421264215,12273885916089940533,8022353107501427275,10761648482492040948,6437085679270016186,5905807582490458457,6149764611046003999,5178198925144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w0,w2,w464,w5,w6,w233,w385],[w0,w2,w5,w6,w426,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 75) (nx := stop_x_7) (decHints stop_P 186 [8005624501439006063,14684154084234205973,1707178769655991183,16252109731338432907,13884804109449125107,1275346700417965579,16213364863951532401,16193831123692687539,16342167753256279589,11178543071395711730,14653781571472705970,12860976676294776143,12549476672404097831,4306606868398591777,16311973319877942211,2482093959315333302,8225581395303641719,14310134450]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))))) ++ ((((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)))) ++ (((stop_d_8_27 ++ stop_d_8_28) ++ (stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31))) ++ ((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_27 stop_l_8_28) (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31))) (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 95 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w5,w11,w6,w233,w385],[w0,w2,w47,w5,w6,w233,w385],[w0,w2,w5,w6,w99,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 250 [2663913326643576364,7007425370588074998,7545371507553951791,2591411585435612811,4547258016940017951,13743512988191261687,2252355886122999487,12979179186627919540,2252361338245038590,16952110521971244724,14462834715985125040,13812975444352694202,18157341595652817407,18135146519889509292,4936777724295445420,13213327191097428756,17604130069679656724,6852595449758675332,18185487947883934026,2877801807834488583,13971331813737497471,12989114864667836965,6658273740879521529,3324890607237133769,2604251231562543739,9435813362202330148,4767977827784663220,2830271019824116980,685867207572]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w49,w0,w2,w5,w6,w233,w385],[w86,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 210 [8571979230427772657,17477089960490117041,4912687578374437762,3101825592579895985,14610320338675889649,8573378308065640746,13837780956917450607,3324081977278607130,3393513996944353327,72410818455815205,4940458824422175243,8925258101755255756,15416635695074855092,8206767170838545588,14757670972449638215,16356163780858563789,18216550194710720460,14127735831360581602,15871931684994960844,5603846062929104324,7490688492495142734,18099882212350030308,1137435498599681960,227492084]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w2,w262,w5,w6,w233,w385],[w0,w2,w5,w6,w233,w281,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 187 [140932110366023549,17383928756863171227,2255072095697379206,139620861315936160,15544130909597325233,9042387989737183159,14990190117239515089,3103741781375535895,8091594206543462219,1491900120204832881,18035592283571927627,11393345098384081144,2133314367467167051,3334429832491408142,5166907812584571979,5423655446570525835,5412839385232984900,17594231422536321803,7872491988624018457,5135404575367410868,1095]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w282,w0,w2,w5,w6,w233,w385],[w283,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 199 [17608963602825299441,12793472531014594885,12789461082040620760,4912032900802277554,7893667141900497181,833997570221207838,5039731595715852591,1438567560013465903,6851892611151654253,12991552639354224970,55363368427458580,11217920904648765616,13442028259530222010,5425608111034972888,12093496078384675371,17843063036214447691,1129857796778364843,12313117006725255086,12514850321900482063,12514055145223187158,2181066161765082142,17658421692703487162,1269086873]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w2,w416,w5,w6,w233,w385],[w446,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 188 [11231366081485266252,15942484145766257656,4543250026666646941,1222640568362827229,8928377142119219083,5484961360627636401,9115087786534761673,6852965255213279052,8006765772055297951,17587898986108596418,908178204487926119,310078971347676793,5237821921957622939,4960697691424665739,5405520009167694320,9910574519051765575,2195670779244771695,15343797422136903232,18010712153014682628,99061961]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w2,w5,w318,w6,w233,w385],[w0,w2,w5,w6,w233,w349,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 191 [12555945874661810975,16427366604135441594,16427693256432328890,3599009038498508746,13022357023745309295,13449701978898664359,13449718604985509044,13573650981732435124,14591562413834301616,8409551180396101583,832309285740301178,3012709846512962556,6193310774379737871,17680933335672931087,2692972467535678256,17514386470202634907,1005026161448914725,2886569931831775196,2886570633203331707,12733006070885644303,2604525202274383024,2734353014673243743,13020155779319587513,17472122063815283888,26]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w2,w5,w410,w6,w233,w385],[w398,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 182 [17905453364665065084,3430472924167634162,899861203394533327,17112586215707103023,8898248630599139631,17112706536196312045,9360711471328980348,16114475352945719119,17940809953278462753,12737508293281254412,10157860126045514626,12462278171022561481,17579971748975080434,17722362898380695474,2161483588934967775,2391938116172084995,12750393680401052079,12753982699165658127,12753982986858209884,18162773101199179531,1093860202921194099,13326752176710356780,16697086384039571615,31102432789078193]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w0,w2,w5,w6,w411,w233,w385],[w412,w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 95) (nx := stop_x_8) (decHints stop_P 183 [11551627833081045071,358770252137996367,17431077146780740026,17983407810099421025,10063210597781584481,10347363130973402298,13412597052073528236,13021237062698486692,1030095860389508274,5426402925652201695,1511128771910702328,11280339458421914524,2161662421606267003,10497755705674741827,13929385829801781035,5448398704754824441,14044365576730165583,6705290041504102857,18000060451865087247,17986900954130128080,16706656194387463128,5435015652863440049,51078752611575]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ stop_d_9_7)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 stop_l_9_7)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w5,w6,w233,w385]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 31 [16697130233681477275,1436717979680056572,4573144807796633647,8603268037526651895,8106606458159]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1008820233802152960
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [2, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 35) (p1 := 51) (p2 := 59) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127631__k13

theorem PEqualNP.Outside.V_meta_127631__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1008820233802152960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1008820233802152960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127631__k13.upper, PEqualNP.Outside.V_meta_127631__k13.lower⟩
