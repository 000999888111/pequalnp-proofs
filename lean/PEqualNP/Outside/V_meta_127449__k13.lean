import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127449__k13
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
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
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


def y0:=0xcccccccccccccccc
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xff00ff00ff00ff00
def y3:=0xf0f0f0f0f0f0f0f0
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0xfffffffff0f0f0f0
def y7:=0xcccc0000cccc0000
def y8:=0xff000000ff000000
def y9:=0xcc00cc00cc00cc00
def ya:=0x88aa00aa88aa00aa
def yb:=0xcc00cc00cc00cc
def yc:=3435973836
def yd:=0xff00ff00f000f000
def ye:=0xffaaffaaffaaffaa
def yf:=0xccccccccc0c0c0c0
def yg:=4278255360
def yh:=0xfff0fff0fff0fff0
def yi:=0x8888888888888888
def yj:=0x3300ff003300ff00
def yk:=0xf0f00000f0f0
def yl:=0xff000000ff0000
def ym:=0xcccc0000cccc
def yn:=0xc0c0c0c0c0c0c0c0
def yo:=0x4444444444444444
def yp:=0xffffffff00cc00cc
def yq:=0xcccccc00cccccc
def yr:=0xeeeeeeeeeeeeeeee
def yt:=0xaaaa0000aaaa
def yu:=0xff00ff00f000f0
def yv:=0x3300330033003300
def yw:=0xffffffffff00ff00
def yx:=0xf000f000f000f0
def yy:=0xaaaa0000aaaa0000
def yz:=0xcccccccc00cc00cc
def yA:=4042322160
def yB:=0x2222222222222222
def yC:=0xcc44cc44cc44cc44
def yD:=0xaa22aa22aa22aa22
def yE:=0xaa00aa00aa00aa
def yF:=2292842666
def yG:=0xfffff0f0fffff0f0
def yH:=0xff00ff0033003300
def yI:=0xa0a0a0a0a0a0a0a0
def yJ:=0xc0c0c0c0c0c0c0c
def yK:=0xbbbb0000bbbb0000
def yL:=0xfcfcfcfcfcfcfcfc
def yM:=0xffffff00ffffff00
def yN:=0xcc00cc00c000c000
def yO:=0xffffffff33003300
def yP:=0xa0a0a0a0a0a0a0a
def yQ:=0xaa00aa00aa00aa00
def yR:=0xffccffccffccffcc
def yS:=0x330033003f003f00
def yT:=0xff44ff44ff44ff44
def yU:=0xffccff00ffccff00
def yV:=0xf0f00000f0f00000
def yW:=0xccffccffc0f0c0f0
def yX:=0xffffffffcccccccc
def yY:=0xccc0ccc0ccc0ccc0
def yZ:=0xffaaff00ffaaff00
def y00:=0xcccc4444cccc4444
def y01:=0x3030f0f03030f0f0
def y02:=0xcc00cc0ccc0ccc
def y03:=0xcc000000cc000000
def y04:=0x3030303030303030
def y05:=0xff330000ff330000
def y06:=0xffffffff3300ff00
def y07:=0xff00ff0000000000
def y08:=0xfafafafafafafafa
def y09:=0xf000f000f000f00
def y0a:=0xaaaa2222aaaa2222
def y0b:=0x44cc44cc44cc44cc
def y0c:=0x22aa22aa22aa22aa
def y0d:=0xc0ccccc0c0ccccc
def y0e:=0x3333333330303030
def y0f:=0xff33ff33f030f030
def y0g:=0xfff0fff0f0f0f0f0
def y0h:=3422604288
def y0i:=0xffffffff88aa00aa
def y0j:=0xf0f0f0f00000000
def y0k:=0xcccccccc00000000
def y0l:=0x5050505050505050
def y0m:=0xffff4444ffff4444
def y0n:=0xfcfcfcfcf0f0f0f0
def y0o:=0xffff2222ffff2222
def y0p:=0xf0f03030f0f03030
def y0q:=0xcccc0c0ccccc0c0c
def y0r:=0x7755ff557050f050
def y0s:=0xaaa0aaa0aaa0aaa0
def y0t:=0xbb000000bb0000
def y0u:=0xcc88cc88cc88cc88
def y0v:=0xf0a0f0a0f0a0f0a0
def y0w:=0x33003300ff00ff00
def y0x:=0xffffffff00cccccc
def y0y:=0xb0b0b0b0b0b0b0b0
def y0z:=0xff22ff22ff22ff22
def y0A:=0xccff00ffc0f000f0
def y0B:=0xccff00ff00000000
def y0C:=0xff00ff00ffccffcc
def y0D:=0xd0d0d0d0d0d0d0d0
def y0E:=0xbbb0bbb0bbb0bbb0
def y0F:=0xff550000ff550000
def y0G:=0xffaa0000ffaa0000
def y0H:=0x3333000033330000
def y0I:=0xaa00faf0aa00faf0
def y0J:=0xcc44fcf4cc44fcf4
def y0K:=0xcc00fcf0cc00fcf0
def y0L:=0xaa22faf2aa22faf2
def y0M:=4291624908
def y0N:=0xffccffccffc0ffc0
def y0O:=0xff33ff3300000000
def y0P:=0xfffffffff3f0f3f0
def y0Q:=0xcccccccccc00cc00
def y0R:=0xcc00cccccccccc
def y0S:=0xcc00cc00cccccccc
def y0T:=0x4c4c4c4c4c4c4c4c
def y0U:=0x3232323232323232
def y0V:=0x2a2a2a2a2a2a2a2a
def y0W:=0x5454545454545454
def y0X:=0x5550fff05550fff0
def y0Y:=0xff30fff0ff30fff0
def y0Z:=0xdddd0000dddd0000
def y10:=0xffcc0000ffcc0000
def y11:=0x5555000055550000
def y12:=0x3330333033303330
def y13:=0x30b030b030b030b0
def y14:=0x50d050d050d050d0
def y15:=0xffccffccfcccfccc
def y16:=0xfff0fff0f3f0f3f0
def y17:=0xf000f000ff00ff00
def y18:=0xcc00cc00c000c0
def y19:=0xff00ff00cc00cc00
def y1a:=0xff00ff00cc00cc
def y1b:=13369548
def y1c:=0xff00ff00000000
def y1d:=0xf2f2f2f2f2f2f2f2
def y1e:=0xf4f4f4f4f4f4f4f4
def y1f:=0xa8a8a8a8a8a8a8a8
def y1g:=0xf000f000f000f000
def y1h:=0xff220000ff220000
def y1i:=0xfff4fff4fff4fff4
def y1j:=0x8888000088880000
def y1k:=0xeeee0000eeee0000
def y1l:=0xffbbff00ffbbff00
def y1m:=0x4444cccc4444cccc
def y1n:=0x2222aaaa2222aaaa
def y1o:=0xfcfcf0f0fcfcf0f0
def y1p:=0x3330fff03330fff0
def y1q:=0xee00ee00ee00ee
def y1r:=0xffffaaaaffffaaaa
def y1s:=0xffffccccffffcccc
def y1t:=0x7070707070707070
def y1u:=0xffff44ccffff44cc
def y1v:=0xffff22aaffff22aa
def y1w:=0xf0003000f00030
def y1x:=0xcc000c00cc000c
def y1y:=0xf3a2f3a2f3a2f3a2
def y1z:=0xcf8acf8acf8acf8a
def y1A:=0x5500550055005500
def y1B:=0x88aa00aa88a800a0
def y1C:=0x88aa00aa00000000
def y1D:=0xffccffccf0c0f0c0
def y1E:=0xccffccff00000000
def y1F:=0x3300330030003000
def y1G:=0xc0c0c0c0cccccccc
def y1H:=0xf3f0f3f0f3f0f3f0
def y1I:=0xf0fff0fff0f0f0f0
def y1J:=0xc8c8c8c8c8c8c8c8
def y1K:=0xeaeaeaeaeaeaeaea
def y1L:=0xdd000000dd0000
def y1M:=0xff44ffccff44ffcc
def y1N:=0xfa00f000fa00f0
def y1O:=0xff50fff0ff50fff0
def y1P:=0xff22ffaaff22ffaa
def y1Q:=0xfc00f000fc00f0
def y1R:=0xffffff44ffffff44
def y1S:=0xfffaf0f0fffaf0f0
def y1T:=0xfafaf0f0fafaf0f0
def y1U:=0x5050f0f05050f0f0
def y1V:=0x3030b0b03030b0b0
def y1W:=0x3000f0003000f0
def y1X:=0x88008800880088
def y1Y:=0xff55ff00ff55ff00
def y1Z:=0xff33ff00ff33ff00
def y20:=0x8080808080808080
def y21:=0x44cc040c44cc040c
def y22:=0xfcf40000fcf4
def y23:=0x8800a8a08800a8a0
def y24:=0x22aa020a22aa020a
def y25:=0xfaf20000faf2
def y26:=0x8800c8c08800c8c0
def y27:=0xfcf4fcf4fcf4fcf4
def y28:=0xffffcc44ffffcc44
def y29:=0xfaf2faf2faf2faf2
def y2a:=0xffffaa22ffffaa22
def y2b:=0x888800008888
def y2c:=0xeeee0000eeee
def y2d:=0xfffff2f2fffff2f2
def y2e:=0xfffff4f4fffff4f4
def y2f:=0xf0acf8a0f0acf8a
def y2g:=0x3322f3a23322f3a2
def y2h:=0xfca8fca8fca8fca8
def y2i:=0xff0cffccff0cffcc
def y2j:=0xf030f030f030f030
def y2k:=0x3322332233223322
def y2l:=0xcc0ccc0ccc0ccc0c
def y2m:=0xf0a0f0a0f0a0f0a
def y2n:=0xeeeeaaaaeeeeaaaa
def y2o:=0xfafaaaaafafaaaaa
def y2p:=0xf0f00000f0f0000
def y2q:=0xfc00fc00fc00fc00
def y2r:=0xff440000ff440000
def y2s:=0xbb00bb00bb00bb00
def y2t:=0x33ff000033ff0000
def y2u:=0xbbaabbaabbaabbaa
def y2v:=2292711584
def y2w:=0xbb003300bb003300
def y2x:=0xffffffff4444cc44
def y2y:=0xf7f5fff5f0f0f0f0
def y2z:=0x88aa00aa80a000a0
def y2A:=0xccffcc00ccffcc
def y2B:=0xfcfff0fff0f0f0f0
def y2C:=0x8888008888880088
def y2D:=0x4444cc444444cc44
def y2E:=0x7755ff5500000000
def y2F:=0xff333333f0303030
def y2G:=0x33ff33ff30f030f0
def y2H:=0x3333ffff3300ff00
def y2I:=0xffffff00cccccc
def y2J:=0xcc00cc00cf00cf00
def y2K:=0xcc00cc00cc0ccc0c
def y2L:=0xff33333300000000
def y2M:=0xffffffffcc00cc00
def y2N:=0xf0f0f0f0fcfcfcfc
def y2O:=3435187392
def y2P:=0xf3f3f3f3f0f0f0f0
def y2Q:=0xffccccccffcccccc
def y2R:=0xffff0000ff000000
def y2S:=0xccccccccffccffcc
def y2T:=0xccffccffcccccccc
def y2U:=0xf0f0f0f0fff0fff0
def y2V:=0x3333333300000000
def y2W:=0xe0e0e0e0e0e0e0e0
def y2X:=0xdcdcdcdcdcdcdcdc
def y2Y:=0xcececececececece
def y2Z:=0xecececececececec
def y30:=0xccc0ccc0ccc0ccc
def y31:=0x50f050f050f050f0
def y32:=0x7770fff07770fff0
def y33:=0x1110fff01110fff0
def y34:=0xff770000ff770000
def y35:=0xff88ff00ff88ff00
def y36:=0x8880888088808880
def y37:=0xffeeff00ffeeff00
def y38:=0xeee0eee0eee0eee0
def y39:=0xffddff00ffddff00
def y3a:=0xddd0ddd0ddd0ddd0
def y3b:=0xdddddd00dddddd00
def y3c:=0xbbbbbb00bbbbbb00
def y3d:=0x33bb000033bb0000
def y3e:=0xfffafff0fffafff0
def y3f:=0x5000f0005000f0
def y3g:=0xaafa00f0aafa00f0
def y3h:=0xfffcf0f0fffcf0f0
def y3i:=0x55dd000055dd0000
def y3j:=0xfffcfff0fffcfff0
def y3k:=0xccfc00f0ccfc00f0
def y3l:=0x444c444c444c444c
def y3m:=0x222a222a222a222a
def y3n:=0xffaa0000ffaa
def y3o:=0xaa000000aa0000
def y3p:=0xcccceeeecccceeee
def y3q:=0xcc000000cc0000
def y3r:=0xaaaa8888aaaa8888
def y3s:=0x5555444455554444
def y3t:=0x5550555055505550
def y3u:=0xaaaaa0a0aaaaa0a0
def y3v:=0xccccc0c0ccccc0c0
def y3w:=0xaaaaaa00aaaaaa00
def y3x:=0xcccccc00cccccc00
def y3y:=0xffff30b0ffff30b0
def y3z:=0x33bb30b033bb30b0
def y3A:=0xffff50d0ffff50d0
def y3B:=0x55dd50d055dd50d0
def y3C:=0xffffd0d0ffffd0d0
def y3D:=0xffffff22ffffff22
def y3E:=0xff002200ff0022
def y3F:=0xddddd0d0ddddd0d0
def y3G:=0xffffb0b0ffffb0b0
def y3H:=0xff004400ff0044
def y3I:=0xbbbbb0b0bbbbb0b0
def y3J:=75642964034764
def y3K:=0xcc440000cc44
def y3L:=0xfcfcf4f4fcfcf4f4
def y3M:=38113539793578
def y3N:=0xaa220000aa22
def y3O:=0xfafaf2f2fafaf2f2
def y3P:=0x5050d0d05050d0d0
def y3Q:=0xffffa0a0ffffa0a0
def y3R:=0xffff5050ffff5050
def y3S:=0xff00aa00ff00aa
def y3T:=0xffffc0c0ffffc0c0
def y3U:=0xffff3030ffff3030
def y3V:=0xff00cc00ff00cc
def y3W:=0xff00fff0ff00fff0
def y3X:=0xff000f00ff000f00
def y3Y:=0x8800880088008800
def y3Z:=0xfa00ba00fa00ba
def y40:=0xee00ae00ee00ae
def y41:=0xc080c080c080c080
def y42:=0x3070307030703070
def y43:=0xc4c0c4c0c4c0c4c
def y44:=0xfafababafafababa
def y45:=0xfff0ff30fff0ff30
def y46:=0xc00cc000c00cc
def y47:=0xeeeeaeaeeeeeaeae
def y48:=0xffccff0cffccff0c
def y49:=0xc0c00000c0c00000
def y4a:=0xfcfc0000fcfc0000
def y4b:=0xaeaeaeaeaeaeaeae
def y4c:=0xff0cff0cff0cff0c
def y4d:=0xf3f30000f3f30000
def y4e:=0xbabababababababa
def y4f:=0xff30ff30ff30ff30
def y4g:=0xcfcf0000cfcf0000
def y4h:=0xfff00000fff00000
def y4i:=0xc4c4c4c4c4c4c4c4
def y4j:=0xa2a2a2a2a2a2a2a2
def y4k:=0xee00ee00ee00ee00
def y4l:=0xfa00fa00fa00fa00
def y4m:=0xddccddccddccddcc
def y4n:=0xcfcccfcccfcccfcc
def y4o:=0xff110000ff110000
def y4p:=0xeeeeee00eeeeee
def y4q:=0xee00eeeeee00eeee
def y4r:=0xff222222ff222222
def y4s:=0x22ff222222ff2222
def y4t:=0xbb000000bb000000
def y4u:=0x4400ff004400ff00
def y4v:=0xff444444ff444444
def y4w:=0x44ff444444ff4444
def y4x:=0xeeccaa00eeccaa00
def y4y:=0xccee00aaccee00aa
def y4z:=0xeeaacc00eeaacc00
def y4A:=0xaaee00ccaaee00cc
def y4B:=0x88aa888888aa8888
def y4C:=0x4455444444554444
def y4D:=0x55ff000055ff0000
def y4E:=0xaaff0000aaff0000
def y4F:=0x88aa88aa88aa88aa
def y4G:=0xccff0000ccff0000
def y4H:=0xaaffaaaaaaffaaaa
def y4I:=0xaa00aaaaaa00aaaa
def y4J:=0xccffccccccffcccc
def y4K:=0xcc00cccccc00cccc
def y4L:=0x7777ff777070f070
def y4M:=0x7755ff5588aa00aa
def y4N:=0xffffffff88880088
def y4O:=0x4444cc44cccccccc
def y4P:=0xcceeccee88aa00aa
def y4Q:=9570297529893034
def y4R:=0x8faf0faf88aa00aa
def y4S:=0xffaaffaa88aa00aa
def y4T:=0x3300ffcc3300ffc0
def y4U:=0x33cc33cc3fc03fc0
def y4V:=0xccffcc00ccfccc
def y4W:=0x33cc33cc3ccc3ccc
def y4X:=0xffccffccf0ccf0cc
def y4Y:=0xff00ff00f300f300
def y4Z:=0xccf0ccf0c0f0c0f0
def y50:=0xf8faf0faf8faf0fa
def y51:=0xcc00cccccccc
def y52:=0xccff00ffccfc00f0
def y53:=0xff00ff0ccc0ccc
def y54:=0xff00ff0033cc33cc
def y55:=0x333333333f003f00
def y56:=0xff333333ff303030
def y57:=0x33333333ff30ff30
def y58:=0xfff3f3f3f0f0f0f0
def y59:=0xffffffff00fc00fc
def y5a:=0xfcfcfc00fcfcfc
def y5b:=0xfcfcfcfc00fc00fc
def y5c:=0xfcf0fcf0f0f0f0f0
def y5d:=0xc000c000cc00cc00
def y5e:=0xcc00ccffccffcc
def y5f:=0xffccffcc00cc00cc
def y5g:=0xfff3fff3f0f0f0f0
def y5h:=0xfcf0fcf00cc00cc
def y5i:=0x33003300ffccffcc
def y5j:=4291624704
def y5k:=0xf3f3fffff0f0f0f0
def y5l:=0xccff00ffcccc0000
def y5m:=0xf000f0c0f0c0f0
def y5n:=0xfff0fff033303330
def y5o:=0xff00ffcccccccc
def y5p:=0xff333333ff000000
def y5q:=0xccc00000ccc00000
def y5r:=0xffffffffc0ccc0cc
def y5s:=0xffffffffc0c0c0c0
def y5t:=0xff33ff33ff30ff30
def y5u:=0xfffffffff000f000
def y5v:=0xff000000ff0f0000
def y5w:=0xffffffff00f000f0
def y5x:=0x3f003f0033003300
def y5y:=0xccc0ccc00cc00cc
def y5z:=4291611852
def y5A:=0xf0fffffff0f0f0f0
def y5B:=0xfcfcfcfcf0fcf0fc
def y5C:=0xcc000000cccc0000
def y5D:=0xfc00fc00fc00fc
def y5E:=4244438268
def y5F:=0xcc00cc0000000000
def y5G:=0xffffffffcccc0000
def y5H:=0x3333ffff00000000
def y5I:=0xffccffccff00ff00
def y5J:=202116108
def y5K:=0xff33ff33ff00ff00
def y5L:=0xcc00cc00ff00ff00
def y5M:=4293984240
def y5N:=0xc0ccc0ccc0ccc0cc
def y5O:=0xffffffff0f000f00
def y5P:=0xff0fff0fff00ff00
def y5Q:=0xfff0f0f0fff0f0f0
def y5R:=0xffffffffff000000
def y5S:=0xffffff00000000
def s0_T := 0x2c2c2c2c2c2c2c2c
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[y0,y2W],[y2X,y3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[y0,yr,y3],[yB,y0,y3],[yI,y0,y3],[y0l,y0,y3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 0xacacacacacacacac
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
def s1_d_2 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T := 0x3e3e3e3e3e3e3e3e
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
def s2_d_1 : List (List Nat) := [[y0,y1d],[y2Y,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[y0,yr,y3],[yB,y0,y3],[y0,y3,y08],[yP,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 0x1818181818181818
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
def s3_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s3_d_2 : List (List Nat) := [[yi,yr,y3],[y1,y0,y1d],[y1,y0,y0D],[y1,y0,y1e],[y1,y0y,y0],[y1,y2Z,y3],[y0T,y1,y3],[y1,y1J,y3],[y0U,y1,y3],[yP,y0l,y0],[y0,y1K,y3],[y0V,y0,y3],[y1f,y0,y3],[y0W,y0,y3],[yJ,y04,y1]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 15 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[yi,y1,y0,y3],[y1,y0,yr,y3],[yB,y1,y0,y3],[yo,y1,y0,y3],[yI,y1,y0,y3],[y1,y0,y3,y08],[yP,y1,y0,y3],[y0l,y1,y0,y3],[y1,yn,y0,y3],[y1,y0,y3,yL],[yJ,y1,y0,y3],[y04,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (decHints s3_P 18 [0xb0ba119876543200,28423090]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [0xba1987654320]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T := 0x2828282828282828
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[yi,yI],[yP,yB]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[yi,y1,y3],[yB,y1,y3],[yI,y1,y0],[yP,y1,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [4112]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 0x8b008b008b008b0
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,4,[1,2,3],false),(43605,5,[0,1,2],false),(52428,4,[0,2,3],false),(52275,4,[0,2,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(2,[]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,32,128,2048]
def s5_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 4095 4 12 4096 68736258049 0xffffffffffff s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,5,1,4,3,6,7]]
def s5_d_3 : List (List Nat) := [[y30,y1,y3,y2],[yx,y09,y1,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[y1,y0,y1g,y3,y2],[y1,y0,y3,y2,yh],[yx,y1,y0,y3,y2],[y09,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 10 [146381422896]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 10 [0x76245e19e010]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T := 0x9898989898989898
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[y0U,y1],[y0W,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[y1,y0,y08],[y0l,y1,y0],[y1,y0,yL],[y04,y1,y0]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T := 0x98b098b098b098b0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(65280,4,[0,1,2],false),(61680,4,[3,1,0],true),(43690,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,0)]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,128,2048,4096,32768]
def s7_QM : List Nat := [1,2,4,8,64,256,512,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s7_d_3 : List (List Nat) := [[yi,yQ,y0,y3],[y31,yQ,y1,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[yi,y1,y0,y3,y2],[yB,y1,y0,y3,y2],[yQ,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 9 [4600434691]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 18 [0x1141e06021142523,24068]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T := 0x2e2e2e2e2e2e2e2e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T := 0xbebebebebebebebe
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[y0l,yr],[yo,y08]]
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[y1,yr,y3],[yo,y1,y3],[y1,y0,y08],[y0l,y1,y0]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [272]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T := 0x606060606060606
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4]
def s10_QM : List Nat := [1,8,16,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[y08,yL],[yP,yJ]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[y0,y3,y08],[yP,y0,y3],[y1,y3,yL],[yJ,y1,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [4112]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 0x1a1a1a1a1a1a1a1a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[y1,y0y],[y1K,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[y1,yr,y3],[yo,y1,y3],[y1,yn,y3],[y04,y1,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T := 0x8282828282828282
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,128]
def s12_QM : List Nat := [1,4,8,16,32,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[yP,yi],[yB,yI]]
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[yi,y1,y3],[yB,y1,y3],[yI,y1,y0],[yP,y1,y0]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 4 [272]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T := 0x9b009b009b009b0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,4,[2,3,1],false),(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(52428,4,[0,2,3],false),(65280,4,[2,0,1],true),(3855,4,[3,0,1],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,7,8,11],[0,1,2,3,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,128,256,2048]
def s13_QM : List Nat := [1,2,4,8,64,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 2047 5 11 2048 17600780175361 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,0,1,2,3,5,6]]
def s13_d_5 : List (List Nat) := [[y09,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 15 [0x1e05050034431221]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 1) (nx := s13_x_5) (decHints s13_P 24 [0x4343212121212121,1610957635]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T := 0x98bbb00098bbb0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (15728880,4,[4,1,0],true) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (4042260480,4,[3,0,1],true) := mkSlice (w := 20) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (4042264335,7,[0,1,3,2],false) := mkEqSlice (src := 2) (dst := 4) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(2290649224,4,[2,3,4],false),(11141290,3,[1,2,4],false),(15728880,4,[4,1,0],true),(252645135,6,[0,1,3,4],false),(16711935,6,[0,1,2,4],false),(286331153,3,[2,3,4],false),(16711680,4,[0,1,2],false),(202116108,4,[0,3,4],false),(168430090,4,[1,3,4],false),(4042260480,4,[3,0,1],true),(4042264335,7,[0,1,3,2],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(0,[(3,2,0),(1,3,1)]),(2,[]),(3,[]),(3,[(0,0,1)]),(4,[(0,0,1),(0,0,3)]),(0,[(2,0,1)]),(5,[]),(6,[]),(3,[(3,0,1),(1,4,2)]),(3,[(3,0,1),(3,4,3)]),(3,[(3,0,1),(3,4,2)]),(6,[(1,2,0)]),(0,[(1,0,2)]),(4,[(0,0,3),(1,4,2)]),(4,[(0,0,3),(3,4,2)]),(2,[(0,2,0)]),(6,[(3,0,2)]),(3,[(2,0,3),(3,4,1)]),(6,[(3,1,2)]),(0,[(2,0,1),(1,3,2)]),(3,[(1,1,2)]),(3,[(1,0,2)]),(4,[(0,0,1)]),(0,[]),(7,[]),(4,[(2,0,1)]),(8,[]),(8,[(0,0,2)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(4,[(0,0,3)]),(9,[]),(2,[(3,1,0)]),(10,[(0,0,1)]),(4,[]),(10,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,8,9,11,12,13,15,19,20,23],[0,1,2,3,6,10,14,16,17,18,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,256,512,2048,4096,8192,32768,524288,1048576,8388608]
def s14_QM : List Nat := [1,2,4,8,64,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 38 38 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,8,9,1,25,4,26,33,28,5,36,7,24,16,45],[20,41,43,17,40,44,48,49,52,56,57,60,27,32,39,42],[46,10,47,54,58,59,38,50,11,51,53,14,15,55,19,22],[23,70,77,85,30,31,96,62,65,67,68,69,82,84,89,111],[6,13,18,61,63,64,66,71,72,75,76,80,81,83,86,88],[91,95,97,100,104,105,109,110,112,115,118,37,12,73,74,78],[79,29,87,90,92,93,94,98,99,101,102,103,106,107,108,113],[114,116,117,119,120,121,122,2,21,34,35]]
def s14_d_4 : List (List Nat) := [[y32,y1,y0,y2,y4],[y0X,yi,y0,y2,y4],[y33,y1,y0,y2,y4],[y1,yY,y0z,yh,y4],[y1,y0,y1h,yh,y4],[y1L,y1,y0,yh,y4],[y0s,y0,yT,yh,y4],[y0t,y1,y0,yh,y4],[y0s,y0,yT,y1i,y4],[y0t,y1,y0,y1i,y4],[yl,y1,yK,y0,yh],[y0t,y1,yK,y0,yh],[y0s,yK,y0,y2,yh],[yy,y0E,y0,y2,y4],[yo,y0X,y0,y2,y4],[y1,y0E,y7,y2,y4],[yl,y1,y0E,y0,y4],[y1,y0,y1M,yh,y4],[y1N,y1,y0,yZ,y4],[y1,y0,y1O,yZ,y4],[y1,y0,y1P,yh,y4],[y1Q,y1,y0,yU,y4],[y1,y0,y0Y,yU,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [802624]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 23 = s14_d_4.length := rfl
def s14_d_5_0 : List (List Nat) := [[y1,y0,y3,y2,y34,y4],[y1,y0,y3,y2,y35,y4],[y1j,y1,y0,y2,yh,y4],[yx,y1j,y1,y0,y2,y4],[yi,y0,y3,y2,y0F,y4],[yi,y0,y3,y2,yZ,y4],[yi,yy,y0,y2,yh,y4],[yx,yi,yy,y0,y2,y4],[y36,y1,y0,y2,yh,y4],[yi,y0s,y0,y2,yh,y4],[yi,y1,yY,y2,yh,y4],[yl,yi,y1,y0,yh,y4],[y1,yr,y3,y2,y05,y4],[y1,yr,y3,y2,yU,y4],[y1,y7,yr,y2,yh,y4],[y1,y0,y3,y2,y37,y4],[y1,y0,y1k,y2,yh,y4],[y1,y0,y38,y2,yh,y4],[yl,y1,y0,yr,yh,y4],[y1,y0,y0z,yh,y4],[y1,y0,y3,y0z,y4,yM],[y1,y0,y3,y2,y1h,y4],[y1L,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y39,y4],[y1,y0,y0Z,y2,yh,y4],[y1,y0,y3a,y2,yh,y4],[yB,y1,yY,y2,yh,y4],[yl,yB,y1,y0,yh,y4],[y1,y0,y3b,y3,y2,y4],[y1,y0,yT,yh,y4],[y1,y0,y3,yT,y4,yM],[yl,y1,y0,y3,yT,y4],[y0t,y1,y0,y3,y2,y4],[y1,y0,yT,y1i,y4],[y1,y0,y3,yT,y4,y1R],[y0t,y1,y0,y3,yT,y4],[y1,y0,y3,y2,y1l,y4],[y1,yK,y0,y2,yh,y4],[y1,yK,y0,y3,y2,yM],[yl,y1,yK,y0,y3,y2],[y1,yK,y0,y3,y2,y1l],[y0t,y1,yK,y0,y3,y2],[y1,yK,y0,y2,yh],[yo,y0,y3,y2,yZ,y4],[yo,yy,y0,y2,yh,y4],[yo,y1,y3,y2,y05,y4],[yo,y1,y3,y2,yU,y4],[yo,y1,y7,y2,yh,y4],[y1,y0E,y0,y2,yh,y4],[y1,y0E,y0,y2,y4],[yo,y0s,y0,y2,yh,y4],[yl,yo,y1,y0,yh,y4],[y1,y3c,y0,y3,y2,y4],[y1,y0,y2,y0G,y1S,y4],[y1,y0,y2,y0G,y1S],[y3d,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y1M,y4],[y1m,y1,y0,y2,yh,y4],[yx,y1m,y1,y0,y2,y4],[y1,y0,y1T,y2,yZ,y4],[y1N,yy,y1,y0,y2,y4],[yy,y1,y0,y2,y1O,y4],[y1U,y1,y0,y2,yZ,y4],[y1,y0,y2,yZ,y3e,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 23) (nx := s14_x_4) (decHints s14_P 162 [0x50f3c0e0a61bc161,0x9b1061220e01b1ba,0x4007b4c6006b1e04,0xb36b607b47b0614c,0x10e024b4640e0ab7,0xc02027c46c405c4b,0xcccbbb0bb44b407,0xdb3ec06c23dc4cb4,0xe012f60fc322340,0x40fc40412f0e0ec4,0xbb38c14b3cc1ab8c,0x1d60f0e0d660f100,0x1eb4042d2d8b3b1d,0xb13bfb1d1eb610d6,8284492458341299]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[y3f,y1,y0,y2,yZ,y4],[y0X,yy,y1,y0,y2,y4],[y0X,y1,y0,y2,y4],[yy,y1,y3g,y0,y2,y4],[y1V,y1,y00,y2,y4],[y1,y0,y2,y10,y3h,y4],[y3i,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y1P,y4],[y1n,y1,y0,y2,yh,y4],[yx,y1n,y1,y0,y2,y4],[y1,y0,y1o,y2,yU,y4],[y1Q,y1,y7,y0,y2,y4],[y1,y7,y0,y2,y0Y,y4],[y01,y1,y0,y2,yU,y4],[y1,y0,y2,yU,y3j,y4],[y1W,y1,y0,y2,yU,y4],[y1p,y1,y7,y0,y2,y4],[y1p,y1,y0,y2,y4],[y1,y7,y0,y3k,y2,y4],[y3l,y1,y0,y2,yh,y4],[y3m,y1,y0,y2,yh,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 23) (nx := s14_x_4) (decHints s14_P 60 [0x3bdb3c663b13b1fb,0xb225b3d5b23d670f,0x1ac349c309c61225,0x10c5b15b0c1ac616,0xf65b5b66110c6ac6,1560301011]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 85 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[y1X,y1,y0,y3,y2,y4],[y1j,y1,y0,y3,y2,y4],[yE,yi,y0,y3,y2,y4],[yi,yy,y0,y3,y2,y4],[yi,y1,y0,y3,y2,yh,y4],[yi,y1,y0,y2,yh,y4],[yx,yi,y1,y0,y2,y4],[yi,y1,y0,y3,y2,y4,yG],[yi,y1,y0,y3,y2,y4,yM],[yl,yi,y1,y0,y3,y2,y4],[yb,y1,yr,y3,y2,y4],[y1,y7,yr,y3,y2,y4],[y1q,y1,y0,y3,y2,y4],[y1,y0,y1k,y3,y2,y4],[y1,y0,yr,y2,yh,y4],[y1,y0,yr,y3,y2,y4,yM],[yl,y1,y0,yr,y3,y2,y4],[y1,y0,y3,y2,y0z,y4],[y1,y0,y0Z,y3,y2,y4],[yB,y1,y0,y2,yh,y4],[yB,y1,y0,y3,y2,y4,yM],[yl,yB,y1,y0,y3,y2,y4],[y1,y0,y1e,y2,y4],[y1,y0,y3,y2,yT,y4],[y1,y0,y3,yT,y4],[y1,y0,y3,y2,y0m],[y1,yK,y0,y3,y2,y4],[y1,yK,y0,y3,y2],[yE,yo,y0,y3,y2,y4],[yo,yy,y0,y3,y2,y4],[yb,yo,y1,y3,y2,y4],[yo,y1,y7,y3,y2,y4],[yo,y1,y0,y2,yh,y4],[yo,y1,y0,y3,y2,y4,yM],[yl,yo,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y0G,y4],[y1,y0,y3,y2,y0G],[y3n,y1,y0,y3,y2],[y1,yC,y0,y3,y2,y4],[y3o,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y0F,y4],[y1m,y1,y0,y3,y2,y4],[yy,y1,y0,y1T,y2,y4],[y1U,yy,y1,y0,y2,y4],[yy,y1,y0,y3,y2,yZ,y4],[y1,y0,y3,y2,yZ,y4],[yy,y1,y0,y2,yh,y4],[yx,yy,y1,y0,y2,y4],[yy,y1,y0,y3,y2,y4],[y1,y3p,y3,y2,y4],[y1,y00,y0,y3,y2,y4],[y1,y00,y3,y2,y4],[y1,y0,y3,y2,y1Y,y4],[y11,y1,y0,y2,yh,y4],[y1f,y0,y3,y2,y4],[y0W,y0,y3,y2,y4],[y1,y0,y3,y2,y10,y4],[yD,y1,y0,y3,y2,y4],[y3q,y1,y0,y3,y2,y4],[yb,y1,y0,y3,y2,y05,y4],[y1,y0,y3,y2,y05,y4],[y1n,y1,y0,y3,y2,y4],[y1,y7,y0,y1o,y2,y4],[y01,y1,y7,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 85) (nx := s14_x_5) (decHints s14_P 1634 [0x4bc2320061164422,0x20e1261e22b2b004,0xb9b002200423c466,0xc200aa4004401046,0x2b2b00234000e44,0xa205020230220232,0xf4bab1e027baa22,0x20a0102010650f5,73676259906685442,0xb0ab07c2b3e0309b,0xea1616cb2baa0b,0x1b6b42b1b0e41b1b,0xb4b2b1b41b1b41b3,0x2020202a0102611,0xc2004244cb022002,0x3002ec5e24422e4c,0x4146400140047db2,0xe2441e042424200,0xe1260e02020e020,0x4478c0042fc4662,0xc0102d04040db46e,0x2020202eb4740308,0x200e25445eb20020,0x1677fb1c701040e0,0xe50c33ac1c9c0016,0x1160e0200e202021,0x3e07cd0040c80f46,0x3090f0101400fb1c,0xd1c71b0a0f1e0cd0,0xd00c30b0f03019cd,0x204041010111e0d,0x1402020104010102,0x4040414141e141e,0xced4940204020404,0xd400464614144946,0x2021e06d43400f4f,0x2040202020204040,0x6c496cc0f9402020,0x21e022f4d0f496c9,0x2302032034304020,0x4302032032304020,0x2020234341e341e3,0xd32f461162002020,0xc9dc9e0f02020046,0x22e02027d4f0f49d,0xc99dc20020404020,0x2040202452f42f4d,0x20401e49dc01f940,0x4433413e42442004,0xe2336e2445204540,9323269134090752,0x14144910f5500225,0x336e421f200421e4,0xe231e20e420e4244,0x220f22522554e234,0x400ed43e062f8d00,0x30072f31f0011001,0x41f42e001fe0f003,0x30f47408d40010f0,0x82f030f0f31fd9d1,0xad1020206d300202,0x13025530f7d3100f,0x305020201e305032,0x3391696151f16330,0xe050e0343424348b,0x33505040408b0550,0xb40505050408b050,0xb9992f8b9498b2c8,0xe300330032c42c48,0x40405051e043342,0x40441e3403040505,0xe46644114420e40,0x520440a2f4340e05,0x6620e1262000e244,0x444c443323224432,0xe4020430e4010e40,0xe200220e401e4610,0x220e042b2f461160,0x2bd61f5002252255,0xe20d21271f1694e,0x291d1dc2f81e260f,0x923b281f4e29d2f1,0x1f33b3b1e270f0e2,0xf7b452c9842281f7,0x200e2330200e211,0x2216f2f61e2f1633,0x9b330441532c3434,0x3f0e188433461f00,0x308810fab0091f80,0x1638342c34930e03,0xb338b33916961a1f,0x94b0e4334bd1b1b6,0x2000e2441b1b4334,0x220042346620e126,0x2021e044330e0230,0x2020202020202020,0x31e20202be302020,0x2346620e12622322,0x2323d2520e033224,0xd252e23353023023,0x8823323323323323,0x532332323213f3d2,0x4003404040045be3,0x3400461494944020,0x3080104044e02414,80505456532785152,72340177149821185,0x10112e0be1020201,0x1040101505040405,0x4171e141e1405050,0x2130235020255141,0x76123f1633033003,0x4422003324343716,0x2320054611611200,0x21c1c0025244233f,0x2326620e1260e200,0xfcc213220e323223,0x2013130422020221,0x434e3f316160e323,0x46116322003e2330,0x52251e2520042b1f,0x1f1676e240fc1f00,0x2743f822820d212d,0x725b2e1f6e2753f1,140722]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[y1,y7,y0,y3,y2,yU,y4],[y1,y0,y3,y2,yU,y4],[y1,y7,y0,y2,yh,y4],[yx,y1,y7,y0,y2,y4],[y3r,y0,y3,y2,y4],[y3s,y0,y3,y2,y4],[y0a,y1,y0,y3,y2,y4],[y1,y7,y0,y3,y2,y4],[y1,y0,y3,y2,y1Z,y4],[y0H,y1,y0,y2,yh,y4],[y0s,y1,y0,y3,y2,y4],[y1,yY,y0,y3,y2,y4],[y0s,y1,y0,y2,yh,y4],[y3t,y1,y0,y2,yh,y4],[y1,yY,y0,y2,yh,y4],[y12,y1,y0,y2,yh,y4],[yl,y1,y0,yh,y4],[y3u,y1,y0,y3,y2,y4],[y1,y3v,y0,y3,y2,y4],[y3w,y1,y0,y3,y2,y4],[y1,y3x,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 85) (nx := s14_x_5) (decHints s14_P 578 [0xfec78422e1fd1f3,0x1e30200e20200e22,0xe3221673f6163f16,0x38ddb0c1f09b0410,0x3f8f1f0e18843343,0x6383373033088008,0xf46b371676193f1,0xe1b43343362f744,0x2020202021e01b33,0x3020202020202020,0x33040405052e0be,0x303300e304050553,0xe234341e341e3430,0x32423461162000,0x61e2020233002322,0x230e042346620e12,0x1040e02020055330,0xe30016167371e30,0x3080104034e0241,0x2113371b31e081e,0x823201140041e120,0x211009211011022,0x3201140043e12202,0x5c1e17211011082,0x7c83380e0114a3f0,0xe1008801101141f,0xe08030104044e08,0xc70f184140810e04,0x11411a0fbb0b3f05,0x18801101183380e0,0x8030104014e080e,0x5b180e10810e012e,0xdebcb0e1631166e3,0x381181e3811830fd,0x2e120020e133182e,0x20e1220662411402,0xe122020211212311,0x120e106624114024,0xe1262000e211231,0x380e204120234662,0x261e202024433232,0x82041202346620e1,3351331]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ s14_d_6_1)
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 s14_l_6_1)
def s14_x_6 := toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6 : 85 = s14_d_6.length := by decide +kernel
def s14_d_7 : List (List Nat) := [[yi,y1,y0,y3,y2,y4],[y1,y0,yr,y3,y2,y4],[yB,y1,y0,y3,y2,y4],[yo,y1,y0,y3,y2,y4],[y1,y0,y3,y08,y2,y4],[yP,y1,y0,y3,y2,y4],[y1,y0,y3,y2,ye,y4],[yE,y1,y0,y3,y2,y4],[yy,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,y1r],[yt,y1,y0,y3,y2,y4],[y11,y1,y0,y3,y2,y4],[y1,y0,y3,yL,y2,y4],[yJ,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yR,y4],[yb,y1,y0,y3,y2,y4],[y1,y7,y0,y3,y2,y4],[y1,y0,y3,y2,y4,y1s],[ym,y1,y0,y3,y2,y4],[y0H,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yh,y4],[y1,y0,y2,yh,y4],[yx,y1,y0,y2,y4],[y1,y0,y3,y2,y4,yG],[y1,y0,y3,y2,y4,yM],[yl,y1,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 85) (nx := s14_x_6) (decHints s14_P 1697 [0x126012106a550550,0x5032303c210bc250,0x502a020aa5050550,0x2020a50206b209b2,0xbaba7b4ca0202020,0x7c2b5c2bf3fa4ba2,0x402025505050550,0x5040202550020204,0x210625020cb20bb2,0xec210cc45014601,0x41e7477db7450323,96270284617204988,0x355015502d510651,0x2025505050eb530,0x202020202020202,0xc9c1c4e7fb770202,0xc15560550550ac1,0xcd80f5410665510,0x3090f30e500b1545,0x725505050dda0f55,0xed20b0f45045020,0xf20fd25040202502,0x7974976d94502000,0xe1611e0d0f4c0f49,73470483728040192,0x501045010105001,0x4161e141e140e105,0x4103110811014101,0xe190e150e160e141,0x2e162e11e290e13b,0x152521e162e15252,0x1540105d50e050be,0x5d00e3051101054,0x550505050050401,0x601065d4910b1403,0x5343450b41315d11,0xe0f3533032f22f5,0x2f0f45254bc21145,0x2347d2554640e146,0x42b0f4249b242f43,0x2432342154541441,0xb145232542554511,0x3323434131940b10,0x1f86252f252523c2,0xf126611f91202f10,0x6b20e5137d221f10,0x35332525252ed0e2,0x2532325252525532,0x3833938d920f8355,0x405051e032c332c,0x5350300e3530343,0x3030500303030405,0x3601062e341e3450,0x21e3410301434341,0x323272f5323231f3,0x126312136230f41f,0x25252e20e3133233,0x25252351e3233233,0x330de3532332323,0x651015605050505,0x5031f55145082f41,0x30550404050550e0,0x4030505040505353,0x3434933949951f9,0x1092f1500110611e,0x5050101a2f15010,0x50101160100e161,0x1100e100e16ae105,0x1170e155e1031108,0x25e11e270e13be16,0xe152522e162e1525,0x50510104d500500b,0x4d03055050505005,0x3051101055151010,73831205357817870,0x313150b51314d116,0x252bc2500e30b2f5,0x5671e1620e161f25,0x2c2f71f3233bd20e,0x212515112fd22bb2,0x3215155115112523,0x131710b10b115323,0x252d2f2523c23131,0x3252525200f22cb2,0x2f181f8623325232,0x3ff2f1266e2f7120,0x25252520e513bd20,0x1f791f8355323533,0x5051e01e383373a,0x13f3500330530303,0x3050523f3503030,0x9e350300e35300e3,0x3103012e31360106,0x1f3233f23252322e,0x332331263121362b,0x3232325252e20e31,0x1e32332332525232,0x33050505050ce35,0x350c1f5106510156,0x505500500b1f551,0x305050530550503,0x7740f73353305505,0x1619774c1e373373,0x33852e1d1f2e162e,0x2e143f2e162e1619,0xe163e163e173385,0xb7b1130e18187e16,0x1153f10b0b16dfbd,0xb0b151f3320fe1f,0xf3391f73f1163f1,0x318f1f3130b16614,0x6160b61161616161,0x9338d10b91977ab1,0xb3131733a1f10b71,0xf11e31e162e19774,0x1e31e162e152e183,0x2fe165e152e193f1,0x119dc0f9cfc5c160,0x52e3a3f2e313319d,0xb3f2e313319d119d,0x63131313131152e3,0xe12e31131e16311,0x50e3bd0e350e37d3,0xc0e10e3631e160e3,0x31ad11add0fac8c7,0x31331ad11ad1e313,0x3133131f1f38111e,823341281]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 26 = s14_d_7.length := rfl
def s14_d_8 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 26) (nx := s14_x_7) (decHints s14_P 42 [0xb67b4c66b9b3cbc,0xc6cbbb7c5c0b4bab,0x2d8c0bfcdb0b6ecc,0xf60b0c6ac9c6fbeb,0x90f0bcd0b02f680]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def s15_T := 0x9890989098909890
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (255,4,[2,0,1],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceD := [(65280,4,[0,1,2],false),(255,4,[2,0,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(1,[]),(0,[]),(1,[(0,1,0)]),(0,[(1,0,2)]),(1,[(3,1,0)]),(0,[(3,0,2)]),(1,[(0,2,0)]),(0,[(1,1,2)]),(1,[(3,2,0)]),(0,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,128,2048,4096,32768]
def s15_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 2047 5 11 2048 17600780175361 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,3,12,13,14,15,16,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s15_d_3 : List (List Nat) := [[yi,yr,y3,y2],[y1,y0,y1d,y2],[y1,y0,y0D,y2],[y1,y0,y1e,y2],[y1,y0y,y0,y2],[y1,y1J,y3,y2],[y0U,y1,y3,y2],[y1f,y0,y3,y2],[y0W,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [6923]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 9 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[yi,y1,y0,y3,y2],[y1,y0,yr,y3,y2],[yB,y1,y0,y3,y2],[yo,y1,y0,y3,y2],[yI,y1,y0,y3,y2],[y1,y0,y3,y08,y2],[yP,y1,y0,y3,y2],[y0l,y1,y0,y3,y2],[y1,yn,y0,y3,y2],[y1,y0,y3,yL,y2],[yJ,y1,y0,y3,y2],[y04,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 42 [72450125109142032,0x5b4b0110103b872b,0x8b0110107ba96b01,155]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 12 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 12) (nx := s15_x_4) (decHints s15_P 24 [0xaba011e098765432,0xe010e011e0cbbb]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T := 0x2c202c202c202c2
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(43605,5,[1,2,0],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,64,128,512]
def s16_QM : List Nat := [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 4095 4 12 4096 68736258049 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T := 0xbcbcbcbcbcbcbcbc
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128]
def s17_QM : List Nat := [1,2,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[y1t,y0],[y0T,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[yi,y0,y3],[yo,y0,y3],[yI,y0,y3],[y0l,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [12816]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T := 0x8ffa8ffa8ffa8ffa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (42405,4,[1,0,3],false) := mkEqSlice (src := 0) (dst := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (43605,4,[1,0,2],false) := mkEqSlice (src := 0) (dst := 3) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(42405,4,[1,0,3],false),(43605,4,[1,0,2],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s18_QM : List Nat := [1,4,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 31 11 5 32 0x4210842108421 0x7fffffffffffff s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,6,7,8,2,3,4,5,9,10,11,12,13,14,15]]
def s18_d_3 : List (List Nat) := [[y1,y0,y1g,yh]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[yI,y1,y0,y3,y2],[y1,y0,y3,y08,y2],[yQ,y1,y0,y3,y2],[y1,y0,y3,y2,ye],[y1,y0,y1g,y3,y2],[y1,y0,y3,y2,yh],[yx,y1,y0,y3,y2],[y09,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 26 [0x410108710106510,4882248257]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 8 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 8) (nx := s18_x_4) (decHints s18_P 22 [0xe0330ba2294011e0,0x4b3b2b1b12e012]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T := 0x8890889088908890
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (255,4,[2,0,1],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
def s19_Z : List SliceD := [(61680,4,[3,0,1],true),(43605,4,[0,1,2],false),(52275,4,[0,1,2],false),(255,4,[2,0,1],false)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,128,2048,32768]
def s19_QM : List Nat := [1,2,4,8,32,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 4095 4 12 4096 68736258049 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,1,2,4,5,6,7]]
def s19_d_3 : List (List Nat) := [[yi,yr,y3,y2],[y1,y0,y0D,y2],[y1,y0y,y0,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[yi,y1,y0,y3,y2],[y1,y0,yr,y3,y2],[yB,y1,y0,y3,y2],[yo,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 10 [151937765444]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 20 [0x111e022111e07654,1171507]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T := 0x890089008900890
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (255,4,[2,0,1],false) := mkSlice (w := 0) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,4,[2,0,1],false),(61680,4,[3,0,1],true),(43605,5,[0,1,2],false),(52275,5,[0,1,2],false)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(1,[]),(1,[(0,0,1)]),(2,[]),(2,[(0,1,0)]),(2,[(0,2,0)]),(3,[]),(4,[]),(4,[(0,0,1)]),(5,[(0,0,1)]),(5,[]),(4,[(2,2,0)]),(5,[(2,2,1)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,7,11],[0,1,2,3,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,128,2048]
def s20_QM : List Nat := [1,2,4,8,32,64,256,512,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 14 14 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,4,7,8,1,14,3,16,17,10,11,5,6,15,19],[21,9,18,20,12,13]]
def s20_d_4 : List (List Nat) := [[y20,y1,y0,y3,y2],[y1t,y1,y0,y3,y2],[yi,yI,y0,y3,y2],[yi,y1,yn,y3,y2],[y0T,y1,y0,y3,y2],[yx,yI,y1,y0,y2],[y0V,y1,y0,y3,y2],[yx,y1,yn,y0,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 14 [0x2b2001b215711500]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 8 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[yi,y1,y0,y3,y2],[yI,y1,y0,y3,y2],[y1,yn,y0,y3,y2],[yx,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 8) (nx := s20_x_4) (decHints s20_P 93 [0x1e024423b3360100,0xb00613a0096b1181,0x11b130e182442117,0x3770918b164b355,0xb302b03002a0b20e,0x4b23220b00a41145,0xe232ab235b9b23]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 4 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 4) (nx := s20_x_5) (decHints s20_P 24 [0x30814121313b1006,176932565024]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T := 0x88989000889890
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (255,4,[2,0,1],false) := mkSlice (w := 0) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (2863289685,5,[2,0,1,3],false) := mkEqSlice (src := 0) (dst := 4) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (4042322160,6,[4,3,0,1],true) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (3435934515,5,[2,0,1,3],false) := mkEqSlice (src := 1) (dst := 4) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (4026593280,4,[4,0,1],true) := mkSlice (w := 12) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (4027576335,7,[0,1,2,4],false) := mkEqSlice (src := 2) (dst := 3) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(168430090,4,[1,3,4],false),(255,4,[2,0,1],false),(2290649224,4,[2,3,4],false),(65535,6,[0,1,2,3],false),(65280,4,[0,1,2],false),(2863289685,5,[2,0,1,3],false),(4042322160,6,[4,3,0,1],true),(202116108,4,[0,3,4],false),(3435934515,5,[2,0,1,3],false),(16711935,6,[0,1,2,4],false),(4026593280,4,[4,0,1],true),(4027576335,7,[0,1,2,4],false)]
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
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,0)]),(0,[(3,1,0),(2,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[(2,0,2),(1,3,1)]),(1,[(0,0,2)]),(3,[(2,0,3),(3,4,1),(1,5,2)]),(4,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[(0,1,3),(1,2,4),(0,0,5)]),(3,[(2,1,3),(3,4,0),(1,5,2)]),(2,[(3,1,0),(1,3,2)]),(5,[(2,0,1)]),(2,[]),(3,[(0,0,1),(1,0,1)]),(0,[]),(6,[(0,2,3),(1,2,3)]),(7,[]),(6,[(2,2,3),(1,4,0)]),(3,[(2,0,1),(3,4,2)]),(6,[(3,2,3),(1,4,0)]),(3,[(3,0,1),(3,4,2)]),(6,[(0,2,1),(3,4,3)]),(0,[(3,1,0)]),(4,[(3,1,2)]),(6,[(2,2,1),(2,2,0)]),(2,[(1,1,0)]),(6,[(2,2,1),(3,4,3)]),(4,[(1,1,2)]),(5,[(2,1,3),(2,0,1)]),(0,[(0,2,0)]),(6,[(0,3,1),(2,2,4)]),(4,[(3,0,2)]),(4,[(1,0,2)]),(6,[(2,3,1),(3,4,2)]),(2,[(3,1,0)]),(6,[(2,3,1),(2,3,0)]),(8,[(2,2,3),(2,0,2)]),(5,[]),(3,[(0,0,1)]),(9,[(0,0,1),(1,0,1)]),(6,[(0,2,3)]),(3,[(1,0,1)]),(6,[(1,2,3)]),(9,[(2,0,1),(3,4,2)]),(3,[(2,0,1)]),(9,[(2,0,1),(1,4,3)]),(6,[(2,2,3)]),(6,[(1,1,0)]),(9,[(3,0,1),(3,4,2)]),(3,[(3,0,1)]),(9,[(3,0,1),(1,4,3)]),(6,[(3,2,3)]),(3,[(0,0,2)]),(9,[(0,0,2),(1,4,3)]),(6,[(2,2,0)]),(6,[(0,2,1)]),(10,[]),(5,[(2,1,3)]),(3,[(0,1,2)]),(9,[(0,1,2),(1,4,3)]),(6,[(2,3,0)]),(6,[(0,3,1)]),(8,[(2,2,3)]),(8,[(2,0,2)]),(9,[]),(9,[(0,0,1)]),(9,[(1,0,1)]),(6,[]),(3,[]),(9,[(2,0,1)]),(9,[(3,0,1)]),(9,[(0,0,2)]),(11,[]),(9,[(3,0,2)]),(9,[(0,1,2)]),(9,[(3,1,2)]),(8,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,7,11,12,15,19,23],[0,1,2,3,5,6,8,9,10,13,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,128,2048,4096,32768,524288,8388608]
def s21_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 79 79 33554431 7 25 33554432 (ofL [0x4000002000001,1099511660544,1073741856]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,3,14,0,8,16,18,2,9,66,1,58,24,70,42,69],[4,17,35,40,27,79,80,23,26,28,51,81,82,84,46,83],[86,39,85,13,32,87,88,89,90,96,97,98,57,62,63,15],[100,107,108,110,112,43,49,56,6,11,91,95,31,99,102,103],[109,54,146,25,92,93,94,101,33,104,106,111,37,119,120,121],[122,123,127,129,130,60,133,134,142,74,19,20,21,22,105,47],[52,114,116,117,118,124,125,126,128,131,132,138,139,140,141,143],[144,145,147,36,48,53,113,115,135,136,137,148,150,75,77,5],[10,12,29,30,34,38,41,44,45,50,55,59,61,64,149,65],[67,68,71,72,73,76,78]]
def s21_d_3 : List (List Nat) := [[ym,y21,y0I,y1],[yt,y22,yC,y0],[yt,yC,y0J,y0],[yt,y0J,y0],[y23,y0J,y0,y4],[yt,y24,y0K,y0],[ym,y25,yD,y1],[ym,yD,y0L,y1],[ym,y0L,y1],[y26,y0L,y1,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [163]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 10 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[yt,yk,yi,y00,y2],[ym,yk,yi,y0a,y2],[ym,y0b,y1,y3,y1u],[y0b,y1,y0,y1u,yG],[ym,yk,y0b,y1],[ym,y0I,y1,y0],[y26,y0I,y1,y0,y4],[y21,y0I,y1,y0,y4],[yt,yC,y0,y27,y4],[yt,y13,yC,y0,y4],[yt,yC,y0,y3,y28],[yt,yk,yC,y0],[y22,y1,yC,y0,y4],[y1,yC,y0,y4,y3y],[y3z,y1,yC,y0,y4],[y1,yC,y0J,y0,y4],[y1,y0J,y0,y4],[yt,yk,yE,y00,y0],[yt,y0c,y0,y3,y1v],[yt,yk,y0c,y0],[yt,y1,y0K,y0],[y0c,y1,y0,y1v,yG],[y23,y1,y0K,y0,y4],[y24,y1,y0K,y0,y4],[ym,yD,y1,y29,y4],[y25,yD,y1,y0,y4],[yD,y1,y0,y4,y3A],[ym,y14,yD,y1,y4],[ym,yD,y1,y3,y2a],[ym,yk,yD,y1],[y3B,yD,y1,y0,y4],[yD,y0L,y1,y0,y4],[y0L,y1,y0,y4],[ym,yk,yb,y0a,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 10) (nx := s21_x_3) (decHints s21_P 80 [0xf77ab5b11773ea73,0x1c0c3303bbddab44,0xe34c0c3ddbb30033,0x3388345b5b1cdd1,0x54f35b2c35b5b313,0xa64f7ced5b7ced2c,0xbbc5ca0aaac5caa0,44204741605]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 34 = s21_d_4.length := rfl
def s21_d_5_0 : List (List Nat) := [[y2b,yk,y1,y0,y2],[y2c,yi,y3,y2,y4],[yi,yr,y2,y4,yG],[yi,yr,y3,y2,y4,yM],[yt,yi,y00,y3,y2,y4],[yt,yk,yi,y0,y2],[ym,yi,y0a,y3,y2,y4],[ym,yk,yi,y1,y2],[y1,y0,y2,y4,y3C],[y1,y0,y0D,y2,y4,yM],[y1,y0,y2,y0o,yG],[y1,y0,y2,y4,y0o,y2d],[y1,y0,y3,y2,y0o,yM],[y1,y0,y2,y0o,y2d],[y1,y0,y3,y2,y0o,y3D],[y3E,y1,y0,y3,y2,y0o],[y1,y0,y3F,y2,y4],[y1,y0,y2,y4,y3G],[y1,y0y,y0,y2,y4,yM],[y1,y0,y2,y0m,yG],[y1,y0,y2,y4,y0m,y2e],[y1,y0,y3,y2,y0m,yM],[y1,y0,y2,y0m,y2e],[y1,y0,y3,y2,y0m,y1R],[y3H,y1,y0,y3,y2,y0m],[y1,y3I,y0,y2,y4],[y0b,y1,y0,y3,y4,y1u],[y3J,y0b,y1,y0,y3,y4],[ym,y0b,y1,y3,y4],[y0b,y1,y0,y4,yG],[yk,y0b,y1,y0,y4],[ym,yk,yQ,y1,y0],[y0I,y1,y0,y4],[y13,y1,yC,y0,y2,y4],[yE,y13,y1,yC,y0,y4],[yt,yC,y0,y3,y4],[y1,yC,y0,y27,y4],[y13,y1,yC,y0,y4],[y1,yC,y0,y3,y4,y28],[y3K,y1,yC,y0,y3,y4],[y1,yC,y0,y4,yG],[yk,y1,yC,y0,y4],[yt,yE,y00,y0,y3,y4],[yt,yk,yE,y0],[ym,yk,yE,y1,y0],[yt,yk,y1,y00,y0,y2],[y1,y00,y0,y3L,y2,y4],[y1V,y1,y00,y0,y2,y4],[yk,y1,y00,y0,y2],[yt,y0c,y0,y3,y4],[yt,yk,y1,y9,y0],[yt,yk,yb,y1,y0],[y0c,y1,y0,y3,y4,y1v],[y3M,y0c,y1,y0,y3,y4],[y0c,y1,y0,y4,yG],[yk,y0c,y1,y0,y4],[y1,y0K,y0,y4],[y14,yD,y1,y0,y2,y4],[yb,y14,yD,y1,y0,y4],[yD,y1,y0,y29,y4],[y14,yD,y1,y0,y4],[yD,y1,y0,y3,y4,y2a],[y3N,yD,y1,y0,y3,y4],[ym,yD,y1,y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 34) (nx := s21_x_4) (decHints s21_P 531 [0x344881e788c78c77,0x4e454d34d344221e,0x811ab25443346b4d,0x80080833553358ab,0x83e7bb717bb26438,0x3e4333e477008087,0x1f3e4138370e4f1f,0x4402f4e47f1f774f,0x2e412f1e4333e436,0x2f330e412f1e42e3,0xc44334422f2e431,0x10c0014221e11c11,0x411c11004c1a10ea,0x1cb1b1bcb0e14cb4,0xe74c181181883100,0x80e1711e72c17111,0x5c5b5b7c5335774c,0x135131135b35b1e1,0xb80f80f336b12c1e,0x3040ccbcac0033d,0xac9b9beb1e9bdc03,0x3fdebdddd339b74f,0xc1b80fbc3e390f9b,0x441103eb03eb00c,0xb0f0e34eba0feb1e,0xe0dc04e300e300f,0x3553ec2125db48,0x3003503ec8884f11,0x1e7111e7dc2e0538,0xab31348c7781e071,0xf88410f384843ec,0x118878c1e81110f1,0xd1313141fc003322,0xe320f10e38831330,0xb88111b801380d12,0x3fc883181e01b801,0xc114415d001e15d1,0xd11e38303112e349,0x5b35b330f3c0f810,0xe1635b6320f13113,0xf9bd0fd0f636b165,0xeded1b1bcb9b9b94,0xf7b40f9b9b7b9b9b,0x1bd0f1b32f9b1be0,0xf0f83f1b83f1b3,0xe0401b7b01b7b6d,0xd0a00ea06df0f40f,7]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[yD,y1,y0,y4,yG],[yk,yD,y1,y0,y4],[ym,yb,y0a,y1,y3,y4],[ym,yk,yb,y1],[ym,yk,y0a,y1,y0,y2],[y0a,y1,y0,y3O,y2,y4],[y3P,y0a,y1,y0,y2,y4],[yk,y0a,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 34) (nx := s21_x_4) (decHints s21_P 89 [0xe047b4450f7b1100,0xe00e1b01f8d1b1b0,0x1f47d08008088130,0xf1100a66a9d2a261,0x1ea00a60a9daaa4,0x9dbb71748c7d0aa0,0x7178c1e740e74843,8916600]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ s21_d_5_1)
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 s21_l_5_1)
def s21_x_5 := toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5 : 72 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[y1X,y1,y0,y3,y4],[y2b,y1,y0,y3,y2,y4],[yi,yr,y3,y2,y4],[yt,yi,y0,y3,y2,y4],[ym,yi,y1,y3,y2,y4],[yi,y1,y0,y2,y4,yG],[yk,yi,y1,y0,y2,y4],[yi,y1,y0,y3,y2,y4,yM],[y1q,y1,y0,y3,y4],[y2c,y1,y0,y3,y2,y4],[y1,y0,yr,y2,y4,yG],[y1,y0,yr,y3,y2,y4,yM],[y1,y0,y0D,y2,y4],[y1,y0,y3,y0z,y4],[y1,y0,y3,y2,y4,y0o],[y1,y0,y3,y2,y0o],[ym,yB,y1,y3,y2,y4],[yB,y1,y0,y2,y4,yG],[yB,y1,y0,y3,y2,y4,yM],[y1,y0y,y0,y2,y4],[y1,y0,y3,yT,y4],[y1,y0,y3,y2,y4,y0m],[y1,y0,y3,y2,y0m],[yt,yo,y0,y3,y2,y4],[yo,y1,y0,y2,y4,yG],[yo,y1,y0,y3,y2,y4,yM],[y1,y0,y3,y2,y4,y3Q],[y1,y0,y3,y2,y4,y3R],[yE,y1,y0,y3,y4],[y0b,y1,y0,y3,y4],[yt,yQ,y1,y0,y3,y4],[ym,yQ,y1,y0,y3,y4],[yQ,y1,y0,y4,yG],[yk,yQ,y1,y0,y4],[y1,yC,y0,y3,y2,y4],[yE,y1,yC,y0,y3,y4],[y1,yC,y0,y3,y4],[yE,y0,y3,y4,y1r],[yt,yE,y1,y0,y3,y4],[yt,yE,y0,y3,y4],[ym,yE,y1,y0,y3,y4],[yE,y1,y0,y4,yG],[yk,yE,y1,y0,y4],[y3S,y1,y0,y3,y4],[yt,y1,y00,y0,y3,y2,y4],[y1,y00,y0,y3,y2,y4],[yt,y1,y9,y0,y3,y4],[yt,yb,y1,y0,y3,y4],[yt,yk,y1,y0,y2],[y1,y0,y3,y2,y4,y3T],[y1,y0,y3,y2,y4,y3U],[y0c,y1,y0,y3,y4],[yb,y1,y0,y3,y4],[ym,y1,y9,y0,y3,y4],[y1,y9,y0,y4,yG],[yk,y1,y9,y0,y4],[yD,y1,y0,y3,y2,y4],[yb,yD,y1,y0,y3,y4],[yD,y1,y0,y3,y4],[yb,y1,y3,y4,y1s],[ym,yb,y1,y0,y3,y4],[ym,yb,y1,y3,y4],[yb,y1,y0,y4,yG],[yk,yb,y1,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 72) (nx := s21_x_5) (decHints s21_P 2187 [0x42421e45e0200200,0x26c26c9e042423e0,0x772244100136b6b3,0x3224ab8b78b74422,0x3534242422422324,0x3bb223232230e20e,0x1c4d4d530c535353,0x4c4242141414db4f,0x5144100200e24455,0xc8b58b548b2240e2,0x44337c3232131412,0x70e26144100200e2,0x2e45c8b78b778b22,0xb43b18b411004011,0x1e43b8b2e40c0e46,0x5338553835843b8b,0x810080118338840e,0xe8385831ab8b8811,72440821865171122,0x312e01033001c10,0x330302e34341e030,0x13310030031e0324,0x2233100135531441,0x53ad34422331e2bb,0x110040118e40c445,0x11c3346b4c4f1ad4,0x221e323432430310,0x2422324332323223,0x53ac535353424242,0x21e402fd4fbc02f5,0xe01042425e020424,0xe232327272e206f,0xe67cc3c674131424,0xd3c6b5633bdc6b30,0x4720e401013c42ff,0x772727227221e727,0x7674272422422724,0xfa0f42f66790f676,0x2e2441e32adb0f42,0x3c0e7221122120e0,0x40e140e0411e4667,0x443b6b441144cc3c,0x8493f3c6e400f93f,0xe310011fd10bcbd5,0x2323223223243241,0x553ec53535323433,0xffc22f4242422422,0x3102e343422fe4,0x5e020324330e0303,0x232e23e030030303,0x312124240e231313,0x3b20f530e530dfb5,0x101fb52f5dfb0e53,0x223222e324324330,0x2422422324332323,0xf553c0f535353424,0x442ad40f52f30f52,0x21122120e02e21e3,0xe0411e4553fb3442,0x4411440dfb40e140,0xb4e4e0fa3f443b6b,0xd10fcbd330e4a3ff,0x3532e54456130315,0x355360f34642e644,0x1f4f60f143160f1,0x1e23131333e23301,0x553cd35d0f424244,0xe13301011531cd13,0x4341001300322e00,5387826254516963,0xe12244021030031,0x1f0f32f11bcbcb1b,0x4212414242424424,0x1b7dcb116d224142,0xe355324424e150f,0x141331221e121001,0xb31123321e151313,0xe16d20e101143cbc,0x18d1717114177221,0x1e11e47e17d2e101,0x41d1e11d4cb41d1d,0xe1301f15135114cb,0x2e100e1515382e30,0x35131138381e150f,0x3030e2313118d1e1,0x539d6b3b6b0b31e0,0x2100114330e0112,0xe04024e0eb30342e,0x32311e030eb30040,0x3fdb0bdb0b31e022,0x432231200100153b,0x362f22302e32432,0xf072f3ebc3feb30e,0xb302403243092f82,0x300323e031f321fe,0x120e0132431e1001,0x2001e31030034334,0x10e355324421e100,0x203125251e200201,0xf0e10e0503030413,0x205dbdb541f2205,0x25010e011e062f3e,0xf051e010102012db,0xbdb31123321e0151,0x7220021e011043d,0xe161f07071041702,0x42e010e0121f2e00,5870570430136606,0x35035004db40b1,0xf2e00e10505382e3,0x5003013838100131,0x300161f0e01351f0,0x41001300322e0113,5387826071003971,0x4c21426c41030031,0x3131a2f2125cd41f,0x3b6bb2f326c441e2,0x30e21100153c2f6b,0xffb10f4fb242214,0x9c324423e171ffb1,0x3122d2f12110e39c,0x81f1313141e10113,0x467b7b62442111e0,0x4104122001122e0,0x58c55391f01b1e02,0x71fa2f88ab8c0e13,0x353835335331001,0x35153832c85135,0x191f0081f1351f05,0x12e6443532e54455,0x1a1f13553a1f316b,0x233010115fa1f143,0x141441e23232333e,0x12d135532d3580f4,0x43020e1330101153,0x1f2fe2f139c9c322,0xd2f22311e3234324,0x3b1f9c3124132433,80502810292001823,0x242100142421e410,0x1233211e0111e014,77702628807959358,0x1f1e16161e142e10,0x1149c43d1e11e41b,0x113d49c43d3dbe10,0x830e13d3f1612e36,0x8383c1f130e16163,0x65e1011381f13113,0x6b3b6b0b31431001,5421554685263423,0x1b00400242e00e21,0x20e040e044e07b00,0xb624413e01b07b0,0x2100166f3f7b0b7b,0x3f7b1b2244124e02,0x33f23f013f1b7b0,0x420240424220e424,0x43f7b00d1f224042,0x10011e023e053f1b,0x11e4120e0142421e,0x21100200244211e0,4820276665717316,72625020997747170,0xf2225f0e10e06060,0xf3e020611f11f663,0x11f26010e011e0d1,0x70f061e010102012,0xe010e01e143f2e01,92240276990533186,0x60060047b40b11e,0xf3e060688668860e,0xf0e011e81001e153,405652713247121]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[y3V,y1,y0,y3,y4],[ym,y0a,y1,y0,y3,y2,y4],[y0a,y1,y0,y3,y2,y4],[ym,yk,y1,y0,y2],[yk,y1,y0,y3W,y4],[yk,y1,y0,y3X,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 72) (nx := s21_x_5) (decHints s21_P 217 [5031425621369568,0x4242100142421e41,0x21426c311e011001,0x6c73f63f27c7262d,0xf6b3b6b04f314312,0x23740e2110015335,0xc73c7442276c271e,0x77ab45f71e6714f3,0x82e71001e114f73f,0x6875c86176076676,0x60e061761f078d17,0x53653353533170f0,0x35035350500e15,0xe011e0603503013,0x11015352e3100116,0x1311351311353515,810764757754165]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
set_option maxHeartbeats 0 in
theorem s21_n_6 : 70 = s21_d_6.length := by decide +kernel
def s21_d_7 : List (List Nat) := [[yi,y1,y0,y3,y2,y4],[y1,y0,yr,y3,y2,y4],[yB,y1,y0,y3,y2,y4],[yo,y1,y0,y3,y2,y4],[yI,y1,y0,y3,y2,y4],[y0l,y1,y0,y3,y2,y4],[yQ,y1,y0,y3,y4],[y1,y0,y3,y2,ye,y4],[yE,y1,y0,y3,y2,y4],[yE,y1,y0,y3,y4],[y1,y0,y3,y2,y4,y1r],[yt,y1,y0,y3,y2,y4],[y1,yn,y0,y3,y2,y4],[y04,y1,y0,y3,y2,y4],[y1,y9,y0,y3,y4],[y1,y0,y3,y2,yR,y4],[yb,y1,y0,y3,y2,y4],[yb,y1,y0,y3,y4],[y1,y0,y3,y2,y4,y1s],[ym,y1,y0,y3,y2,y4],[y1,y0,y2,y4,yG],[yk,y1,y0,y3,y2,y4],[yk,y1,y0,y2,y4],[y1,y0,y3,y2,y4,yM]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 70) (nx := s21_x_6) (decHints s21_P 1654 [0xe243b22450e24224,0x241214ab02204910,0x6224240c22414bb2,0x1c224242240e2424,0x24242240e2424524,0x52c3b53b53b544c2,0x2248b55f5c8b8b7c,0x23221e322323240c,0x4223243224323232,0xe235323534242422,0x231213ac02203910,0x553cc53535313bc2,0x4224224ad65fdcad,0x214fd50e244b60e2,0xf221491220490f02,0x24242b10e24b0fa0,0x2424224224240e24,0x24242240e2424524,0x665ec656565400f2,0x32242233c75ffc3c,0x2130d523234b5232,0xd221391220320f02,0x423242b10e23c0f5,0x3232230e20e35322,0x4224223243330f22,0x55340f5353534242,0x253553fb85fe0ffb,0x1503051322365232,0x532362155332f513,0x5353553552353523,0x6262662662352233,0xb60f5534b5353532,0x23242322360f95f0,0x203e1f0221352324,0x3241223f0f213912,0x3223225232323234,0x4224223224233232,0x34b535534b534242,0x6d990b24f0b24f55,0xe195191d17d91291,0x25150f2125251e21,0xd501f1d118d2121d,0x313001212e343419,0xe021324330e030e1,0x310012003032010,0x1030035303035313,0x1e130e033e16d0e0,0x3b0e0b3f0e020e0,0x1e2111e0110e050e,0xe011210091912525,81379292575638801,0x111e010b11e05110,0xf02ab00e90101010,0x1e21e0500b0c3f62,0x92f82f72f202525,0x1f0b0021f2020b25,0x11e3234324041f53,0x322121372f020032,0x2112002132431131,0x1303242323241224,0x1532323531532b53,0xb251f2001303923e,0xf61f1e2bb6c0e122,0x11553b6c3bcd55a2,0x30f0e21c1e2111e0,0xf082f0e050f12525,0x12cd25121220e192,0x212b2211c2f00b2f,0x1f2b552bcd511001,0x2352235323532e17,0x3535535523320e35,0x1503051322365535,0x30e5221553d2f513,0x3535326262662662,0xba5f0ba1f5534b5,0x1352322423232323,0xf213912203e1f022,0x3323324324122381,0x2423323232232232,0xb53424242242250e,0xb34f5534b535534,0x1e2191f92910b34f,0xe2f991b2f2123d26,0x2126261e196193d1,0x41c1f6b1f3d11f2f,0xe02010e02142421e,0x1001214242100122,0x62e050100111e03e,0xe03e1e2f0e011e01,0xe1d3f0e020e0111,0xe0110e050e03b0e0,0x1e09120b261e2111,0x91912626100121,0xb11e06111e01121,0xab00101010111e01,0x600b00e9f3fe3f02,0xc2f2020b261e21e0,0x23f13f03f2026260,0x44240d1f633f0b00,0x2421120021424242,0x2142422424242412,0xe122121103f020e0,0x424521662b611003,0xf2001100923e1622,0x3f1e2bbb5f22b243,0xb2d3b2d560e163f5,0x24c1e2111e011563,0xf008d122d26200f2,0xf12626212b221121,0x20e123f013f0e0f2,0x662b2d6110011212,0xfeccc2c2e170f2b,0x2b2b1131f0001f14,0xf00b1f14b3b3b4b1,0xb3b3b4b12b2b1133,0x3534b2b4b0102e14,0x1136523255353232,0x55915103e1f05013,0x515353535335353b,0x6565533553513503,85883270226534739,0x1514b4b551311030,0xf1073f016562e52e,0x9d15657c0e4b04,0xf1171f2b52b1141f,0xf2b62b11d1f00c1,0xd0be0ffcdc5c2e17,0x10105e101e10bbdb,0x5e101e10bbdbd0b1,0xce1010ce1010]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 24 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 24) (nx := s21_x_7) (decHints s21_P 46 [0x2c4b4b4c1c0cbbab,0xdccc2b9bcac5c7c9,0xfa0f990f4b4bfd2b,0x2b0dfc2b9ec00fb0,0x5d20f4b2b9e1f4b9,47910621592591]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T := 0x6a6a6a6a6a6a6a6a
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64]
def s22_QM : List Nat := [1,4,16,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4]]
def s22_d_1 : List (List Nat) := [[y1,yn]]
set_option maxHeartbeats 0 in
theorem s22_l_1 : LevelN true s22_T 1 s22_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1 := toC16 s22_d_1
theorem s22_n_1 : 1 = s22_d_1.length := rfl
def s22_d_2 : List (List Nat) := [[y1,yn,y0],[y1,yn,y3],[y1,yn],[yJ,y1,y0],[y04,y1,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 1) (nx := s22_x_1) (decHints s22_P 2 [0]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 5 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 5) (nx := s22_x_2) (decHints s22_P 5 [274960]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T := 0x1890189018901890
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (255,4,[2,0,1],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(65280,5,[0,1,2],false),(255,4,[2,0,1],false),(61680,4,[3,0,1],true)]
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(2,[]),(3,[]),(0,[(2,0,2)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(3,[(0,1,0)]),(0,[(0,0,1)]),(3,[(0,2,0)]),(1,[(0,0,1)]),(2,[(0,0,2),(3,3,1)]),(4,[(0,1,0),(3,3,2)]),(2,[(0,1,2),(2,0,3)]),(1,[(0,0,2)]),(4,[(0,2,0),(2,1,3)]),(4,[]),(2,[(0,0,1)]),(1,[]),(0,[]),(2,[(0,0,2)]),(4,[(0,1,0)]),(2,[(0,1,2)]),(4,[(0,2,0)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,7,11,12],[0,1,2,3,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,128,2048,4096]
def s23_QM : List Nat := [1,2,4,8,32,64,256,512,1024,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 24 24 4095 4 12 4096 68736258049 0xffffffffffff s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,3,4,5,16,18,19,7,9,24,6,8,10,25,14,0],[1,17,27,28,26,30,31,33,35,11,12,13,15,29,20,32],[21,34,22,36,23]]
def s23_d_3 : List (List Nat) := [[y0b,yI,y0,y3],[y0c,y1,yn,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [23371]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[y20,y1,y0,y3,y2],[y1t,y1,y0,y3,y2],[y3Y,yi,y1,y0,y3],[yi,yI,y0,y3,y2],[yi,y1,yn,y3,y2],[y0T,y1,y0,y3,y2],[yI,yQ,y0,y3],[yI,y1,y9,y0,y3],[y0b,y1,y0,y3],[yQ,y1,yn,y0,y3],[y0V,y1,y0,y3,y2],[y1,yn,y9,y3],[y0c,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 62 [0x1b3830b272a32010,0x74b4b77973300eb3,0x1b8fba393311000b,0x8822005b5b2b80c2,610350204583953]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[yi,y1,y0,y3,y2],[yI,y1,y0,y3,y2],[yQ,y1,y0,y3],[y1,yn,y0,y3,y2],[y1,y9,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (decHints s23_P 126 [0x6b0119b2b4493322,0x8b6b557b32523100,5403834054896486,0xb75ab75344357b1,0xe14c2e10e03cbb0b,0xcacb5353ab53a351,0xcb1b1b68b36c39a5,0x862442100122447c,0xb3b22618c1e186db,0xdb61e10e03b9c3bb,25186]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 5 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 5) (nx := s23_x_5) (decHints s23_P 20 [0xb1e09b05442b5659,403872703559]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T := 0x1990199019901990
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (42405,5,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (255,4,[2,0,1],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (50115,5,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s24_B s17_B s17_L (by decide +kernel)
def s24_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,4,[3,0,1],false),(42405,5,[0,1,3],false),(255,4,[2,0,1],false),(43605,5,[0,1,2],false),(50115,5,[0,1,3],false),(52275,5,[0,1,2],false),(61680,4,[3,0,1],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,7,8,11,12],[0,1,2,3,5,6,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,128,256,2048,4096]
def s24_QM : List Nat := [1,2,4,8,32,64,512,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,4,3,5,9,6,7,8]]
def s24_d_5 : List (List Nat) := [[yi,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 15 [0x11e0355324420100]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 1 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 1) (nx := s24_x_5) (decHints s24_P 24 [0x702151314121006,848431107]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T := 0x3c2c38203c2c382
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (16711935,6,[1,2,0,4],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (255,4,[0,1,2],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (2852170240,4,[4,1,2],true) := mkSlice (w := 9) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (16711680,4,[1,2,0],false) := mkSlice (w := 16) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (2863267840,4,[3,1,2],true) := mkSlice (w := 17) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (1431633920,5,[1,2,3],false) := mkSlice (w := 16) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (2863289685,7,[1,2,0,3],false) := mkEqSlice (src := 0) (dst := 4) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(16711935,6,[1,2,0,4],false),(255,4,[0,1,2],false),(3233857728,4,[0,3,4],false),(2852170240,4,[4,1,2],true),(16711680,4,[1,2,0],false),(1431655765,7,[1,2,3,4],false),(2863267840,4,[3,1,2],true),(21845,4,[3,1,2],false),(1431633920,5,[1,2,3],false),(2863289685,7,[1,2,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,3),(3,4,1),(1,2,5)]),(0,[(2,1,3),(3,4,0),(1,2,5)]),(0,[(0,1,3),(2,0,4)]),(1,[]),(2,[(1,0,1)]),(3,[(0,2,0),(2,1,3)]),(3,[(0,1,0),(3,3,2)]),(4,[]),(5,[(2,0,3),(3,4,1)]),(5,[(2,1,3),(3,4,0)]),(5,[(0,0,1),(1,0,1)]),(0,[(0,0,1),(1,0,1)]),(3,[]),(1,[(0,1,0)]),(1,[(0,2,0)]),(5,[(2,0,1),(3,4,2)]),(0,[(2,0,1),(3,4,2)]),(5,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(3,4,2)]),(2,[(2,0,1)]),(5,[(0,0,3)]),(3,[(0,1,0)]),(3,[(2,1,0)]),(5,[(0,1,3)]),(3,[(0,2,0)]),(3,[(2,2,0)]),(1,[(3,1,0)]),(5,[(0,0,3),(3,4,1)]),(6,[]),(0,[(3,1,2),(0,1,3)]),(1,[(3,2,0)]),(5,[(0,1,3),(2,0,4)]),(2,[]),(2,[(1,0,2)]),(7,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(5,[(0,0,2)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(8,[(0,0,1),(1,0,1)]),(5,[(2,0,2),(3,4,1)]),(5,[(2,1,2),(3,4,0)]),(0,[]),(5,[(0,0,1)]),(8,[]),(8,[(0,0,1)]),(5,[(1,0,1)]),(8,[(1,0,1)]),(5,[(2,0,1)]),(8,[(2,0,1)]),(5,[(3,0,1)]),(8,[(3,0,1)]),(9,[]),(5,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,7,8,9,14,15,17,22,23,24,25],[0,2,3,4,5,6,10,11,12,13,16,18,19,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,128,256,512,16384,32768,131072,4194304,8388608,16777216,33554432]
def s25_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,65536,262144,524288,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 57 57 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[3,4,12,32,7,2,8,28,20,23,47,9,10,21,24,33],[27,31,13,14,58,22,25,45,15,17,57,61,59,60,63,64],[67,71,72,5,6,65,66,69,70,34,73,74,56,0,1,11],[62,68,76,88,89,19,26,35,36,37,38,75,80,83,84,86],[87,95,96,97,101,46,49,51,53,78,79,81,82,85,90,41],[91,92,93,94,98,100,105,77,39,99,102,103,104,106,55,16],[18,29,30,40,42,43,44,107,108,109,110,48,50,52,54]]
def s25_d_3 : List (List Nat) := [[y1w,y2f,y0,y3],[y1x,y2g,y0,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [15661]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[yn,y2h,y2,ye,y4],[yl,yn,yL,ye,y4],[yl,y0,y3,y1y,y4],[yl,y0,y1z,y3,y4],[yb,y0d,y3,ye],[y01,y0u,y3,y2,ye],[y01,y0,y3,y0Y,ye],[yx,y01,y0,ye],[y1w,y0,y0p,y3,ye],[y2f,y0,y0p,y3,y2],[y0d,y0,y0v,y2,ye],[y0d,y0,y3,y2i,ye],[y1x,y0q,y0,y3,ye],[y2g,y0q,y0,y3,y2],[y3Z,y0,y0p,y3,y2],[y40,y0q,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 29 [0x9c110e09c18c1105,0x9b0b408cfb6fb641,67332960262923]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 16 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[y41,y0,y3,y2,ye,y4],[yn,yL,y2,ye,y4],[yn,y0u,y3,y2,ye,y4],[yn,y0,y0v,y2,ye,y4],[yl,yn,y0,y3,ye,y4],[y0,y3,y2h,y2,ye,y4],[yl,y0,y3,yL,ye,y4],[y0,y3,y1y,y2,ye,y4],[y0,y3,y1y,y2,y4],[yJ,y0,y0v,y2,ye,y4],[yl,yJ,y0,y3,ye,y4],[y0,y1z,y3,y2,ye,y4],[y0,y1z,y3,y2,y4],[y04,y0u,y3,y2,ye,y4],[yl,y04,y0,y3,ye,y4],[y0,y2j,y3,ye,y4],[yb,y7,y0,y3,ye],[ym,yb,y0,y3,ye],[yb,y0,yV,y3,ye],[yk,yb,y0,y3,ye],[y42,y0,y3,y2,ye,y4],[y0u,y7,y0,y3,y2,ye],[y0u,y7,y3,y2,ye],[y0u,y0,yV,y3,y2,ye],[y2k,y7,y3,y2,ye],[y01,y0,y3,y2,ye],[yx,y7,y0,y3,ye],[y7,y0,y0v,y3,y2,ye],[y0,y0p,y3,y2,ye],[ym,yx,y0,y3,ye],[y2l,y0,y3,ye,y4],[yx,y0,yV,y3,ye],[yk,yx,y0,y3,ye],[y43,y0,y3,y2,ye,y4],[y0,y0v,yV,y3,y2,ye],[y0,y0v,yV,y2,ye],[y2m,y0,yV,y2,ye],[y0d,y0,y3,y2,ye],[y0q,y0,y3,y2,ye],[yl,y1,yn,yL,y2,y4],[yb,y0d,y1,y3,y2],[y01,y0,y2n,y3,y2],[y01,y1,y0,y3,y2,y0Y],[y1W,y01,y1,y0,y3,y2],[yx,y01,y1,y0,y2],[y0,y0p,y3,y44,y2],[y1,y0,y0p,y3,y2,y45],[y1w,y1,y0,y0p,y3,y2],[y0d,y0,y3,y2o,y2],[y0d,y1,y0,y3,y2,y2i],[y46,y0d,y1,y0,y3,y2],[y0q,y0,y47,y3,y2],[y1,y0q,y0,y3,y2,y48],[y1x,y1,y0q,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 16) (nx := s25_x_4) (decHints s25_P 477 [0x4d1b1b0e1fb5e165,0x40118b20e17b219b,0x65409b4065fb9b40,0xb221c42f6db9e1db,0xb5e1eb65041c2048,0x47b222c52f1e16e,0xe120e121105042c2,0x18111e011002ad0,4800485260263681,0x91100551ab0e1611,0x3b001013b0c01001,0x1bb10b111e011441,0x2b7b4412b7b80152,0x7b112b2e7b5d7b11,0xb0e1bd113b7b952b,0xad1e1bd2b2bbd117,0x15d101103c00112b,0x80011005b04c0100,0x2b12b004c10e0101,0x4141e1502b8018b1,0x10044641711bc7ac,0xd1105121ab16001e,0x90e502e121e1002a,4789557207826689,0x51521bb0e10b0011,0x113b8b5c8b13b8b9,0x713b2e8b113b8b44,0xf3b3b62f3e18b0e1,0x51156d11003bad72,91959947449910549,0xb40e171e1dc7cc40,0x58c58c5138c059b0,0xb4b1e0887751550c,0xc3e09c3c1e04bec4,72141198807793977,0x76c72d2d66771e4b,0xb00997700ac46746,0x58c6d1e04bec4b4,0x3d3d4b4b0b0b7750,0xc40b740b77c74b4b,12]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 54 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[yn,y0,y3,y2,ye,y4],[y0,y3,yL,y2,ye,y4],[yJ,y0,y3,y2,ye,y4],[y04,y0,y3,y2,ye,y4],[yb,y0,y3,ye,y4],[y0u,y0,y3,y2,ye,y4],[y2k,y0,y3,y2,ye,y4],[y7,y0,y3,y2,ye],[ym,y0,y3,y2,ye],[yx,y0,y3,ye,y4],[y0,y0v,y3,y2,ye,y4],[y2m,y0,y3,y2,ye,y4],[y0,yV,y3,y2,ye],[yk,y0,y3,y2,ye],[yl,y0,y3,ye,y4],[y1,y49,y0,y3,y2],[y1,yn,yL,y2,y4],[yl,y1,yn,y0,y3,y2,y4],[y1,y0,y3,y4a,y2],[yl,y1,y0,y3,yL,y2,y4],[y4b,y0,y3,y2,y4],[y1,y0,y3,y4c,y4],[y1,y0,y3,y4d,y2],[yl,yJ,y1,y0,y3,y2,y4],[y4e,y0,y3,y2,y4],[y1,y0,y3,y4f,y4],[y1,y0,y4g,y3,y2],[yl,y04,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y10],[y1,y0,y2j,y3,y2,y4],[yb,y1,y7,y0,y3,y2],[ym,yb,y1,y0,y3,y2],[yb,y1,y0,yV,y3,y2],[yk,yb,y1,y0,y3,y2],[y01,y1,y0,y3,y2,y4],[y7,y0,y2n,y3,y2],[y01,y1,y7,y0,y3,y2],[y01,y1,y0,y3,y2],[yx,y1,y7,y0,y3,y2],[y1,y0,y0p,y3,y2],[ym,yx,y1,y0,y3,y2],[y1,y0,y3,y2,y4h],[y1,y2l,y0,y3,y2,y4],[yx,y1,y0,yV,y3,y2],[yk,yx,y1,y0,y3,y2],[y0d,y1,y0,y3,y2,y4],[y0,yV,y3,y2o,y2],[y0d,y1,y0,yV,y3,y2],[y0d,y1,y0,y3,y2],[y1,y0q,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 54) (nx := s25_x_5) (decHints s25_P 1601 [0x1121fb52211052e1,0x1c1e19b110441100,0xccd1b1b0e12c2e1,0x5d5221105ce19b11,0xd1b1b04411001121,0x11051122151e13cd,4859913004912930,0x5ceddbdb0e1bc7e1,0x12211051122151e1,0x3e100114410cc6d1,0xe06cfdebeb4e1dc,0x4000e21627c21122,0x1fc02121221e1004,0x7d4100f0121200d4,0x1fc1f11fb2204400,0x1c0440115662205d,0xbe0f12211e2d1fdc,0x10f11282f7b7f0f7,0x51122153e127227,0x1222e10011441021,0x27225e101fbd120e,0xe19e011f2e040072,0x2b1f0fe0f0fc1e01,0xb130f020f1e001f1,0x21f411440e080012,0xd41401e12e400e40,0x7040f41401ab1700,0x50f211226441ab1,0xe10044000e21620e,0x2040f4120f012121,0x44009d418d021212,0x241fbc2c131f1fb0,0x6220541f22730f11,0x211e241f04401156,0x7228b761f8b51f12,0x1021051122153e12,0x120e1228e1001144,0xf1e07227221171f7,0xf500f0e051e1081,0x3e051e0540013b11,0x3b161f51f58d0e05,0x60f4114490071f1,0x41401e12e400e41e,0x709d41401bb1707d,0x42e042e00b441bb1,0x26c5c3c0c0e042e0,0xe041e01e2041e01e,0x5e0311331134e042,0xb5e01e11e05b006b,0xb9b0e1b111b1b111,0x331331314d3314e1,0x2f4d1331331314d1,0xf400c401070f4d9,0x1e19e0311331137,0xf3c4017e046e041e,0xe18e211221124070,0x7121217713712121,0xe21122112e217713,0x1213313312121e18,0x331131e213313312,0xe06b1e01e17e0311,0xc0402ec21047e046,0x121e18e211221125,0x7137121217713712,0xe18e21122112e217,0x3121213313312121,0x31e031131e213313,0x5b6e01e1047e0311,0x26c0402ec21046e0,0x5e01e19e02112211,0xa2f60e262e036e04,0x11331015227c0e26,0x104405110e252233,0x2b3e082b2b833122,0x40e0fc02b0e01311,0x41e044010010e030,0x311ab006abab6443,0x1011033440d4ab11,0x113b1e05593b3b91,0x31e000f03b0e013,0x2e4010040501580f,0xb000bbbbb0b44003,0x110447d4bb11311b,0x50041146226110,0x5b5b3e040301005,0x75e0313e031033,0xb82b883e091f2e08,0xe02b4b2bec1e01e4,0x4e031140182b2b87,0x31e05b05b91f05b,0x431e5b00333e010e,0xb0a1fe1f1e00b311,0x1f5b05b115b5b115,0x31013113105b5b1,0xe082b2b8090f3310,0xf02b0e01003112b1,0x10090f30e040e020,0xe6f1f0e611600100,0x310346621f646111,0x1e4131413113116b,8515929152614447,0x311ab6abab64434,0x110114440f4ab110,0xe051e05211221120,0x5031e050051e13,0xf60e260505541e05,78001713064060594,0x2213304405110e25,0x13b93b3b93311331,0xd03b0e010e50e031,0x4501500400130e08,0xbbbbb0b440034004,0x49d4bb1100311bb0,0x4006226011011334,0xe040301005005411,0xe0312e03306b6b3,0xe4b0b1f2e0505031,0x90073e04b3b3bec1,0x3b3b97e093b993e0,0x6b05005311401009,0x30013e06b06bb1f0,0xe01e6b500530e03,0x6b5c2f22f5631143,0x81f6b56b116b6b11,0xf331530e13156b6b,0xbd2f0b0b5315580,0xf0b40b110b0b111e,0x5b311031e40b0b60,0x1430e1314f2fe2f4,1250323]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 50 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[y0,y3,y2,ye,y4],[y1,yn,y0,y3,y2,y4],[y1,y0,y3,yL,y2,y4],[yJ,y1,y0,y3,y2,y4],[y04,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yR,y4],[yb,y1,y0,y3,y2,y4],[y1,y7,y0,y3,y2,y4],[y1,y7,y0,y3,y2],[ym,y1,y0,y3,y2],[y0H,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yh,y4],[yx,y1,y0,y3,y2,y4],[y1,y0,yV,y3,y2,y4],[y1,y0,yV,y3,y2],[yk,y1,y0,y3,y2],[y2p,y1,y0,y3,y2,y4],[yl,y1,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 50) (nx := s25_x_6) (decHints s25_P 1014 [0xc22cb02c1c9bfb,0xb00ac444c03c225d,0x4cc06d225c0bc22c,0x6c0e0cb08820dc4,0x111b23612161b044,0xf1bfba0f1b3111b3,0x31a0f1ba0f1bcda0,0xc03301232100e313,0x31fc33101a433417,0x1313133133131331,0xb0dcd03fcd133133,0x612161b3111b3111,0xddb0f1b9bb0f1b23,0x1fc331b0f1bb0f1b,0x1331331310e31313,0x1031331331310e31,0x4334100f03301232,0x33617ddd13fdd01a,0x31331863db21c1f2,0xcb03321e0f233013,0xdbf0f03341a43301,0xb1cc0fdb311db311,0xc0fdbc0fdbedc0fd,0x331331310e313131,0x23fed13313313131,0xb2101f2336110fed,0xf23301331331863e,0x1a43301cb0332111,0x11eb311eb20f0334,0xbfdd0feb2cd0feb3,0xe313131d0febd0fe,0x3313131331331310,0x1230ffd33ffd1331,0x1216201e20211221,0x220301e10440226,0x131022130034133e,0xe00e203413031212,0x6200a4244121f022,0xf0e230e20e062e2,0x205e2001e4000e24,0x1e3044020220c0e,0x8d4450f0030220,0x5e031f449d0300e2,0xe05e800806032f02,0xf0e030e041e08086,0xa0032e01e38e051,0x8861f88e0a036e0a,0xc00ea0884c805e80,0x1e31e081f71f037,0xa6474060f30050f3,0x6761e470fa43a48a,0x41e34a6ac7476767,0xe020e0480f3448d3,0x8e030e030e040060,0x1e17e0711371138,0x1221122e036e036e,0x2261216201e2021,0x21310221301e1044,0x220300341303121,0xf022e00e2034133e,0x62e26200a4244191,0xe20e0e1f0e230e2,0xbc0e205e2001e400,0xe201e304402022,0x220e080f4460f03,0xe92e090f44a1f003,0x900806032f020e01,0xf1f032e09096e01e,0x41e0a034e01e300,0x901e97e0a0a003de,0x99cc901e909902f,0x301e30b1f12f37c0,0x740a1f32e00ea09d,0xe49aa22fa43a40b4,0xc7470b70b70b70b1,0x34431f341e34a0bd,0x30e060e020e0490f,0x3711398e040030e0,0x7e035e01e17e0711,0xe040e040e045e03,0x5e23e040e040e04,0xf10f7d0d5e06c020,0x5e046e045e030]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 18 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 18) (nx := s25_x_7) (decHints s25_P 46 [0xb1d81d81d81d81d8,0x2c1c9ba8a8cb1d8f,0xaaac4ccb3c5dcb0c,0x6cdccbcc6dcb5cbc,0xdcbacbfc7caa]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T := 0x28cc28cc28cc28cc
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(61680,4,[0,1,3],false)]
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
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,64,128,2048,8192]
def s26_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2]]
def s26_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 9 [0x7e11e21e018e0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 0x6e6e6e6e6e6e6e6e
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64]
def s27_QM : List Nat := [1,16,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 7 5 3 8 4681 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[y1,y4i],[y4j,y0]]
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[yI,y1,y0],[yP,y1,y0],[y1,yn,y0],[yJ,y1,y0]]
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T := 0x89b089b089b089b0
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(21845,4,[2,3,1],false),(61680,3,[3,1,0],true),(3855,4,[3,0,1],false),(43690,3,[1,2,3],false),(13107,4,[2,0,3],false),(65280,4,[2,0,1],true)]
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
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,2,1)]),(2,[(3,2,0)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,7,8,11,15],[0,1,2,3,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,128,256,2048,32768]
def s28_QM : List Nat := [1,2,4,8,64,512,1024,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3,4,5,8,9,10,11,12,13,14,6,7,15]]
def s28_d_4 : List (List Nat) := [[yv,y1,yr,y3,y2],[y1,y0,y4k,y3,y2],[y0U,y1,y0,y3,y2],[y1,y0,y3,y4l,y2],[y1,y0,y4m,y3,y2],[y1,y0,y3,y2q,y2],[y09,yv,y1,y0,y3],[y1,y0,y4n,y3,y2]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 14 [0x30221310322100]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 8 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[y1,y0,yr,y3,y2],[y1,y0,y3,y08,y2],[y1A,y1,y0,y3,y2],[y1,y0,y3,yL,y2],[yv,y1,y0,y3,y2],[y09,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 8) (nx := s28_x_4) (decHints s28_P 112 [0x37211264003030e0,0x81141010e03035,0x211243a303151921,0x30101200303030e0,0x301510b21e120e12,0x452b464421124503,0x4b101301b544543b,578419169485121]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 6 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 6) (nx := s28_x_5) (decHints s28_P 24 [0x2492805020704060,2991760468]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T := 0x899bb000899bb00
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,27,31),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (50529027,4,[3,0,4],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (2290649224,4,[3,4,2],false) := mkSlice (w := 3) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (4294901760,6,[3,2,0,1],true) := mkSlice (w := 16) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (251662080,3,[4,1,0],true) := mkSlice (w := 8) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (15728880,4,[4,0,1],false) := mkSlice (w := 4) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (1347440720,4,[3,4,1],false) := mkSlice (w := 4) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (84215045,4,[3,4,1],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (252641280,4,[3,0,1],true) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(50529027,4,[3,0,4],false),(4042322160,7,[0,1,3,4],false),(2290649224,4,[3,4,2],false),(4294901760,6,[3,2,0,1],true),(251662080,3,[4,1,0],true),(15728880,4,[4,0,1],false),(1347440720,4,[3,4,1],false),(84215045,4,[3,4,1],false),(168430090,3,[1,3,4],false),(252641280,4,[3,0,1],true),(252645135,7,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,2,3),(1,4,0)]),(4,[]),(1,[(3,0,1),(1,4,2)]),(5,[(0,1,0)]),(0,[(0,1,2)]),(6,[(3,2,1)]),(5,[(3,1,0)]),(0,[(2,1,0),(3,3,2)]),(0,[(0,1,2),(1,3,0)]),(0,[(1,0,1)]),(5,[(0,2,0)]),(7,[]),(1,[(3,2,3),(1,4,1),(3,0,5)]),(8,[]),(9,[]),(5,[]),(1,[(1,0,1),(0,1,3)]),(1,[(1,0,1),(2,4,2)]),(10,[(1,0,1),(0,4,3)]),(1,[(1,0,1),(0,4,3)]),(6,[]),(3,[(2,2,3)]),(3,[(3,2,3),(1,4,0)]),(1,[(3,0,1),(3,4,3)]),(3,[(3,2,3)]),(0,[(2,1,0)]),(10,[(1,0,2),(0,4,3)]),(1,[(1,0,2),(0,4,3)]),(3,[(2,2,0)]),(10,[(3,0,2),(3,4,3)]),(3,[(1,2,0)]),(3,[(0,3,0)]),(1,[(0,1,2),(3,1,3)]),(10,[(1,1,2),(0,4,3)]),(1,[(1,1,2),(0,4,3)]),(1,[(2,1,2),(3,4,3)]),(3,[(2,3,0)]),(5,[(3,2,0)]),(10,[(3,1,2),(1,4,0)]),(10,[(3,1,2),(3,4,3)]),(1,[(0,1,3),(1,4,2)]),(3,[(1,3,0)]),(1,[(3,2,3),(1,4,0)]),(1,[(3,2,3),(1,4,1)]),(10,[(3,2,3),(1,4,1)]),(1,[(3,2,3),(3,4,1)]),(10,[]),(3,[(0,2,3)]),(10,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,2,3)]),(3,[]),(1,[(3,0,1)]),(3,[(0,2,0)]),(10,[(1,0,2)]),(1,[(1,0,2)]),(10,[(3,0,2)]),(10,[(3,0,3)]),(1,[(3,0,3)]),(10,[(1,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(10,[(3,1,2)]),(1,[(0,1,3)]),(10,[(3,1,3)]),(1,[(3,1,3)]),(10,[(0,2,3)]),(1,[(3,2,3)]),(10,[(3,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[8,9,11,12,13,15,16,19,20,23,27],[0,1,2,3,4,5,6,7,10,14,17,18,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [256,512,2048,4096,8192,32768,65536,524288,1048576,8388608,134217728]
def s29_QM : List Nat := [1,2,4,8,16,32,64,128,1024,16384,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 72 72 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,0,4,6,18,14,1,8,17,3,54,23,49,19,9,5],[7,12,13,26,82,89,72,73,74,76,77,78,79,81,83,27],[84,88,90,94,31,97,99,101,38,39,102,70,71,21,22,75],[24,80,85,86,87,91,93,29,30,95,34,35,36,37,64,10],[16,25,28,92,96,32,98,100,42,43,103,104,50,51,52,53],[55,57,58,105,62,63,111,66,69,11,15,20,33,40,41,44],[45,46,47,48,56,59,60,61,106,107,108,109,110,65,112,113],[67,68,114,115,116,117]]
def s29_d_5 : List (List Nat) := [[y1,y0,y3,y2,y4o,y4],[y4p,y1,y0,y3,y2,y4],[y1,y0,y4q,y3,y2,y4],[y1,y0,y3,y2,y1h,y4],[y1,y0,y0Z,y3,y8,y2],[y1,y0,y3,y2,y4r,y4],[y4s,y1,y0,y3,y2,y4],[y1,y0,y3,y8,yT,y4],[y1,y0,y3,y2,y2r,y4],[y1,y0,y3,y2r,yT,y4],[yy,y2s,y0,y3,y4],[y1,yK,y0,y3,y8,y2],[yl,y1,yK,y0,y3,y2],[y1,y4t,yK,y0,y3,y2],[y1,yK,y0,y3,y2,y1l],[y0t,y1,yK,y0,y3,y2],[y4u,y1,yK,y0,y3,y2],[yo,y0,y3,y2,y0F,y4],[yo,y0,y3,y2,yZ,y4],[y1,y0,y3,y2,y4v,y4],[y4w,y1,y0,y3,y2,y4],[y1,y0,y4x,y3,y2,y4],[yQ,y1,y0,y3,yU,y4],[y1,y7,y0,y3,y2,y0F],[y1,y0,y4y,y3,y2,y4],[y1,y9,y0,y3,yZ,y4],[y1,y0,y4z,y3,y2,y4],[y2t,yy,y1,y0,y3,y2],[y1,y4A,y0,y3,y2,y4],[yy,y1,y0,y3,y2,y05],[y2u,y7,y3,y2,y4],[yl,y4B,y0,y3,y2,y4],[yl,y4C,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 102 [0x1661209061611661,0x35b334b11614b1,0x711735b1e05b0033,0x7177101077170171,78283162072970161,0x192610240f161e16,0x6b6b1e01260e16,0x50ff1f577b6b7b6b]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 33 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[yi,y1,y0,y3,y8,y2,y4],[yl,yi,y1,y0,y3,y2,y4],[y1,y7,yr,y3,y2,y4],[y1q,y1,y0,y3,y2,y4],[y1,y0,y1k,y3,y2,y4],[y1,y0,yr,y3,y8,y2,y4],[yl,y1,y0,yr,y3,y2,y4],[y1,y0,y3,y2,y0z,y4],[y1,y0,y0Z,y3,y2,y4],[yB,y1,y0,y3,y8,y2,y4],[yl,yB,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yT,y4],[y1,y0,y3,yT,y4],[y1,y2s,y0,y3,y4],[y1,yK,y0,y3,y2,y4],[y1,yK,y0,y3,y2],[yE,yo,y0,y3,y2,y4],[yo,yy,y0,y3,y2,y4],[yo,y1,y0,y3,y8,y2,y4],[yl,yo,y1,y0,y3,y2,y4],[y4D,y1,y0,y3,y2,y4],[y11,yQ,y0,y3,y2,y4],[yQ,y1,y7,y0,y3,y2,y4],[y1,y0,y3,y2,y0G,y4],[y1,y0,y3,y2,y0F,y4],[yE,y1,y7,y0,y3,y2,y4],[y1,y4E,y0,y3,y2,y4],[y1A,yy,y0,y3,y2,y4],[y1,y0,y3,y2,yZ,y4],[yy,y1,y9,y0,y3,y2,y4],[yb,yy,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y1Y,y4],[y2t,y1,y0,y3,y2,y4],[y0H,y1,y9,y3,y2,y4],[y1,y0,y3,y2,y10,y4],[y1,y0,y3,y2,y05,y4],[y2u,y0,y3,y2,y4],[y4F,y0,y3,y2,y4],[y1,y0,y4G,y3,y2,y4],[yv,y1,y7,y3,y2,y4],[y1,y0,y3,y2,yU,y4],[y1,y0,y3,y2,y1Z,y4],[yl,y1,y4H,y0,y3,y2,y4],[yl,y4I,y1,y0,y3,y2,y4],[yl,y1,y0,y4J,y3,y2,y4],[yl,y1,y4K,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 33) (nx := s29_x_5) (decHints s29_P 967 [0x1001711070010138,0xe10100e101421707,0x2b12b19007b0100,77139957973520401,0x2f0e27e0bb9920,0x2d2e01011e01010e,0x2d0032231663d611,0x2b10cb03383d2d3d,0x1013e04212bdb002,0x26161212201012e0,0x1e02994d99000b26,0x61152e01012e0101,0xb50b50032231660b,0xeb830fb0835deb0,0x6e012417020c0711,0x114b1623e14b2de1,0x5e12996d260f21c,0x4b2e14b01fe15e01,0x5e1041e0260f22c,0x4343145e11e09b01,0x12e011e042e108e1,0x8b6e132231618b5e,0x5c4c4c3c8b8b3e1,0x18b5e11e0105e11e,0xe058bce16c9d8d7d,0x3e0434e0ab500550,0x34e0500b50b5070f,0xc55b0e05b008909b,0x5b0b5b1e05b1e057,0x3c831c31ad1830b,0x414b051280f14b15,0x41100170025c8422,0x77553302901150e6,9011254564046149,0x3b1e099003b3b003,0x52b11013bd13b53b,0xe01016e032e038c3,0xd6dd6161cd1ddcd0,0x55ab5000e2923ddc,0x1010b57707033b3b,0xb6161510b59ced0,0x290f11e209030b56,0x427270fed812b101,0x664611a0f10016e0,0x334a0f443e032931,0x33e022350932e050,0x5270e27527c5353,0x52201012ac0b2209,0xf220b26261612122,0xc3117b0f10990212,0x71c0f10bc875033a,0x21e04241cc85770,0x61212201016e021e,0x299529c009c26261,0x2901e16142e17007,0x1e142e1fdbc40e10,0xe011011021010334,0xe0fd100f11900e10,0x20f10f0e010107b7,0xf10f620f616110f1,0x707dc10022191320,0xdc4e122f0e1eccc0,0x1220903dc16dc3e1,0xe3431e0fc0dfe01,0x4343436b332f6b4,0x43535540e3530efe,0xd0f2e01013e04343,0xf440012911664611,0xe1010e0fc00334d0,0x7b10112110e01090,0xe1020728ce0f17b1,0x1623e121e123e122,0x28e0990242f11e0f,0x6121220e010210e0,0x19912ec00ec26261,0x572204250f52f702,0x1ff0f72f62f10242,72671637341216]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 46 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[yi,y1,y0,y3,y2,y4],[y1,y0,yr,y3,y2,y4],[yB,y1,y0,y3,y2,y4],[yo,y1,y0,y3,y2,y4],[yQ,y1,y0,y3,y2,y4],[y1,y0,y3,y2,ye,y4],[yE,y1,y0,y3,y2,y4],[y1A,y1,y0,y3,y2,y4],[yy,y1,y0,y3,y2,y4],[y11,y1,y0,y3,y2,y4],[y1,y9,y0,y3,y2,y4],[y1,y0,y3,y2,yR,y4],[yb,y1,y0,y3,y2,y4],[yv,y1,y0,y3,y2,y4],[y1,y7,y0,y3,y2,y4],[y0H,y1,y0,y3,y2,y4],[y1,y0,y3,y8,y2,y4],[yl,y1,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 46) (nx := s29_x_6) (decHints s29_P 1150 [0x2e162e11b3e1011,0xe10100e100e100e1,0xfe11e050051e0106,0x1f11fbb0b2e10b01,80506108242828465,0xdb101011011018e,0x116600601b101001,0x80e0eb0e04d0e040,0xf131f2b12b21f100,0xf41ffb31f2b12b21,0x6600110e00e10c41,0x40e01c0e01b10160,0x10100116d0e080e0,76579891235069441,0x7510b71751010101,0x10119b5d5d2c0b71,0x15c3c1e11b2e165e,0xd8d1e1a81e17d41e,0x6c1e0102e102e19,0x51f2e10ce11e0ab0,0x57ad4c4c7c51f2e1,0x3631b153151e0135,0xf55385530e013665,0x5740e0530571e080,0x3043055bd0705700,0xe353092f08c00400,0x4be0434343535540,0x1f23e010e0104fe0,0x10601b01071f0e26,0x5071f42461f26060,0x570080e0ed024240,0x62665212151e0125,0xf55285520e01b152,0x70570526c0e05090,0xb7052070741e05,0xe25209c0ac002004,0xe024240b727520b0,0x6066001012e011,0xb0f0e080e05001b1,0xe34300fe0bc04de0,0x5743434353a2f540,0x7671b157151e0175,0x4557c0f55717665,0x57057057ab0e051e,0x70550057800bc070,0x500800a0fc0cc00b,0x88a0b757550b7575,0x66001012e011e0a,0x40e0f0f0e01b1006,0x5be087e0bdae0500,0x858a5c2f0b50bb2f,0x147e15100e1a88aa,0x11b3e10fd0cc0403,0x1f0e180e101e162e,0x142e181f6e145e10,0x11e011001434342e,0x1140e10110100fe0,0x1f21291f101012e0,0xf1606011601b011a,0x24240e1a1f41491,0xe100e10080e0d2f,0xe10111b2e165e15,0x4130f5e1e2f0e18,0xf6e149e10ec0fc02,0xf2e0242430f2e130,0x600110e003f2e0f2,0x80e00e11b101606,0xe011e01100113f0e,0xf1411000e1011017,0x23f14313410010b1,0xe15100e143434313,0xac08c1c1f4e1db1,0x2e162e11b3e1080a,0xb1f8e101140e133f,0x88aa2e1c1f6e1811,0xb101606600118e0a,0xe01e140e043f0e01,76587444805308432,0x8110011001081f11,0xa163f00f100f53f1,0x7c2cfbbba88aa818,0x35404538433d1f8,0x8433d1f8a88a3443,0xa88a344303140413,0x343646313631b413,0x8a448834383a840e,0x3f02073f52448384,0x121a3f02093f1258,0x8821b11d262660d2,0x441d2ad9b0ccb0e4,0x441d2a88a422420d,0xe21d2a88a422420d,0x8488244a828a20d0]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 18 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 18) (nx := s29_x_7) (decHints s29_P 39 [0xeb1e61b64ddbcbbb,0x61b62caa6d1c0cfb,0x9daa8d7d5c3c9b1e,0xbaa6c1e61b2e61b6,10]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T := 0xaecffcc0aecffcc
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
def s30_Z : List SliceD := [(858993459,6,[0,3,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27],[0,1,4,5,16,17,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728]
def s30_QM : List Nat := [1,2,16,32,65536,131072,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 8191 19 13 8192 (ofL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [126944]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T := 0x880b0b00880b0b0
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,19,27),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (15728880,3,[4,1,0],true) := mkSlice (w := 4) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(2863311530,6,[1,2,3,4],false),(2290649224,4,[2,3,4],false),(3435921408,4,[0,2,3],false),(3422604288,4,[0,2,4],false),(15728880,3,[4,1,0],true),(4278255360,6,[0,1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,1,3),(0,2,3)]),(4,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(5,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,7,12,13,15,23,27],[0,1,2,3,6,8,9,10,11,14,16,17,18,19,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,128,4096,8192,32768,8388608,134217728]
def s31_QM : List Nat := [1,2,4,8,64,256,512,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 10 10 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,1,3,0,5,4,6,9,8,10,11,12,7,13,14,15],[16]]
def s31_d_5 : List (List Nat) := [[yi,yn,y3,y2,y4],[y1,yn,y9,y3,y4],[y1,y0,yV,y3,y8]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 24 [0x221122113e03e133,74913860113376]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 3 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[yi,y0,y3,y2,y4],[y1,yn,y0,y3,y2,y4],[yJ,y1,y0,y3,y2,y4],[y1,y9,y0,y3,y4],[y1,y0,yV,y3,y2,y4],[y2p,y1,y0,y3,y2,y4],[y1,y0,y3,y8,y4]]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 3) (nx := s31_x_5) (decHints s31_P 143 [0x1e210be19ce10e3,0xe141e191131317e,79412313502646754,0x1e20e1413311e01,0x3fe11e02e141e11e,0xe05e1a13e01e2120,0x3e0101000e636363,0x4000b0441e044224,0x442240e01101b33,0x454588e04001b40e,0xb01e402fe058858,8928]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 7 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 7) (nx := s31_x_6) (decHints s31_P 32 [0x12b210b1a00fe393,0xb003b72271010172,1912626036]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T := 0x18b818b818b818b8
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,32,128,2048,4096]
def s32_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [45024]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T := 0x2ca02ca02ca02ca
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(43605,5,[1,2,0],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,64,128,512]
def s33_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [480]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T := 0xaee0aee0aee0aee
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s34_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T := 0x2c2caca02c2caca
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,22,30),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (11141290,4,[4,2,1],true) := mkSlice (w := 1) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (2857740885,6,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (255,3,[1,0,2],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3435973836,4,[2,0,3,4],false) := mkSlice (w := 2) s35_B s34_B s34_L (by decide +kernel)
def s35_Z : List SliceD := [(11141290,4,[4,2,1],true),(2857740885,6,[1,2,0,4],false),(4278255360,5,[0,1,2,4],false),(4294901760,5,[0,1,2,3],false),(255,3,[1,0,2],false),(3435973836,4,[2,0,3,4],false)]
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
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,1)]),(2,[(2,0,2)]),(3,[(2,0,2)]),(0,[(0,2,0)]),(4,[]),(5,[]),(2,[(0,1,3)]),(2,[]),(3,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,6,7,9,11,14,15,17,22,23,25],[0,2,4,5,8,10,12,13,16,18,19,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,64,128,512,2048,16384,32768,131072,4194304,8388608,33554432]
def s35_QM : List Nat := [1,4,16,32,256,1024,4096,8192,65536,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 10 10 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,3,10,5,2,4,6,11,12,8,13,14,1,7,9]]
def s35_d_3 : List (List Nat) := [[yP,yn,y7,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 1 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[yP,yn,y0,y2,y4],[yP,yJ,y0,y2,y4],[yP,y7,y0,y3,y2],[y0V,y0,y3,y2,y4],[y1,yn,y7,y3,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 1) (nx := s35_x_3) (decHints s35_P 2 [226]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 5 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[yP,y0,y3,y2,y4],[y1,yn,y0,y3,y2,y4],[yJ,y1,y0,y3,y2,y4],[y1,y7,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 5) (nx := s35_x_4) (decHints s35_P 37 [0x404018407201b00,0x51185357040b402a,11633254579]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 4 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 4) (nx := s35_x_5) (decHints s35_P 30 [0x91e068676e025e0,0x3113091e033b11a3,37600]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T := 0x18ba18ba18ba18ba
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,7,11,12],[0,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,16,32,128,2048,4096]
def s36_QM : List Nat := [1,4,64,256,512,1024,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [36832]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T := 0x2c2cece02c2cece
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,22,30),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (2857740885,6,[1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) s37_B s36_B s36_L (by decide +kernel)
def s37_Z : List SliceD := [(2857740885,6,[1,2,0,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,6,7,9,10,11,14,15,17,22,23,25],[0,4,5,8,12,13,16,18,19,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,4,8,64,128,512,1024,2048,16384,32768,131072,4194304,8388608,33554432]
def s37_QM : List Nat := [1,16,32,256,4096,8192,65536,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 262143 14 18 262144 (ofL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_5 : List (List Nat) := [[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [2528]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def stop_T := 0x4455cc55c870c070
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,11,27),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xc0c00000c0c0000,4,[3,5,0],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3435921408,3,[3,2,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xcccc3333cccc3333,9,[1,3,2,5,0],false) := mkEqSlice (src := 1) (dst := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x8800880088008800,4,[2,4,5],false) := mkSlice (w := 11) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,9,[1,3,2,4,5],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (61680,4,[0,3,1],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x33000000330000,3,[2,5,0],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xc000c000c000c00,4,[5,0,4],false) := mkSlice (w := 10) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xf0000000f000000,4,[1,0,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0x9999999999999999,9,[2,0,3,5,4],false) := mkEqSlice (src := 0) (dst := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,6,[3,5,4,0],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xf0f000000000,3,[0,3,1],true) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[1,3,2,5,0],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,6,[1,3,2,5],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xa5a5a5a5a5a5a5a5,9,[1,3,4,5,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2863311530,6,[1,3,2,4],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xcc000000cc000000,4,[2,0,5],false) := mkSlice (w := 26) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xcc33cc33cc33cc33,7,[1,2,4,5,0],false) := mkEqSlice (src := 1) (dst := 3) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[1,3,5,4,0],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[5,4,1,3],true) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff00ff0000ff00ff,7,[2,1,3,4,0],false) := mkEqSlice (src := 3) (dst := 5) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xcccccccc33333333,6,[2,1,3,4,0],false) := mkEqSlice (src := 1) (dst := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xff0000ffff0000ff,9,[1,3,2,5,0],false) := mkEqSlice (src := 3) (dst := 4) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(0xc0c00000c0c0000,4,[3,5,0],false),(3435921408,3,[3,2,0],false),(0xcccc3333cccc3333,9,[1,3,2,5,0],false),(0x8800880088008800,4,[2,4,5],false),(0xaaaaaaaaaaaaaaaa,9,[1,3,2,4,5],false),(61680,4,[0,3,1],true),(0x33000000330000,3,[2,5,0],false),(0xc000c000c000c00,4,[5,0,4],false),(0xf0000000f000000,4,[1,0,5],false),(0x9999999999999999,9,[2,0,3,5,4],false),(0xc0c0c0c0c0c0c0c,6,[3,5,4,0],false),(0xf0f000000000,3,[0,3,1],true),(0xffff0000ffff0000,9,[1,3,2,5,0],false),(0xaaaa0000aaaa,6,[1,3,2,5],false),(0xa5a5a5a5a5a5a5a5,9,[1,3,4,5,0],false),(2863311530,6,[1,3,2,4],false),(0xcc000000cc000000,4,[2,0,5],false),(0xcc33cc33cc33cc33,7,[1,2,4,5,0],false),(0xf0f0f0f0f0f0f0f,8,[1,3,5,4,0],false),(0xa0a0a0a0a0a0a0a0,6,[5,4,1,3],true),(0xff00ff0000ff00ff,7,[2,1,3,4,0],false),(0xcccccccc33333333,6,[2,1,3,4,0],false),(0xff0000ffff0000ff,9,[1,3,2,5,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1),(3,5,4),(1,2,3)]),(3,[(1,0,2)]),(4,[(0,0,3),(3,5,1),(1,6,4),(1,2,4)]),(5,[(3,1,0)]),(4,[(0,0,3),(3,5,1),(3,6,4),(1,2,4)]),(0,[(0,2,0)]),(6,[]),(7,[]),(2,[(0,0,1),(3,5,0),(1,2,3)]),(8,[]),(4,[(0,0,1),(0,5,3),(3,6,1),(2,5,4)]),(5,[]),(4,[(0,0,3),(3,5,1),(2,1,4)]),(9,[(0,1,2),(1,0,3),(0,5,6)]),(9,[(0,1,2),(1,0,3),(0,2,6)]),(4,[(2,0,1),(1,5,4),(1,2,4)]),(10,[]),(11,[]),(12,[(2,0,1),(1,2,3)]),(12,[(2,0,1),(1,2,3),(0,1,6)]),(12,[(2,0,1),(1,5,3),(1,2,3),(0,1,7)]),(4,[(2,0,1),(1,5,4),(0,0,3),(3,7,1)]),(4,[(2,0,1),(1,5,4),(1,2,4),(0,1,7)]),(12,[(1,2,3),(0,0,5)]),(4,[(3,0,1),(1,5,4),(1,2,4),(0,0,7)]),(12,[(3,0,1),(1,5,3),(1,2,3),(0,0,7)]),(4,[(3,0,1),(1,5,4),(1,2,6),(0,0,7)]),(12,[(3,0,1),(1,5,3),(1,2,6),(0,0,7)]),(4,[(3,0,1),(2,0,4),(1,2,4),(3,5,7)]),(9,[(1,0,3),(0,1,5),(0,2,4)]),(4,[(1,2,4),(0,1,3),(0,1,5)]),(9,[(1,0,3),(0,2,4),(0,2,5)]),(4,[(0,0,3),(3,5,1),(1,6,4)]),(13,[]),(4,[(0,0,3),(3,5,1),(3,6,4)]),(7,[(0,2,1)]),(4,[(0,0,3),(3,5,1),(1,2,4)]),(14,[(0,0,2),(3,5,1),(3,6,4)]),(15,[(0,0,3),(3,4,1)]),(4,[(0,0,3),(3,5,1),(1,2,4),(0,0,7)]),(4,[(0,0,3),(3,5,1),(2,1,4),(3,7,0)]),(12,[(3,0,1),(1,2,3),(0,0,6)]),(9,[(1,0,3),(0,1,5),(3,6,2)]),(4,[(1,2,4),(0,1,3),(2,0,6),(0,1,5)]),(4,[(1,2,4),(0,1,3),(2,0,6),(1,7,4)]),(4,[(1,2,4),(0,1,3),(2,0,6),(3,7,4)]),(4,[(0,1,3),(2,0,5),(3,6,4),(1,2,7)]),(4,[(1,0,2),(2,5,1),(1,6,4)]),(4,[(1,0,2),(2,1,4),(3,6,5)]),(4,[(0,0,1),(3,5,0),(1,6,4)]),(9,[(0,1,2),(0,5,4)]),(4,[(0,0,1),(0,5,3),(3,6,0)]),(4,[(0,0,1),(0,5,3),(3,6,1)]),(4,[(0,0,1),(0,5,3),(2,5,4)]),(4,[(0,0,1),(0,5,3),(2,0,4)]),(16,[(1,0,2)]),(4,[(0,0,1),(0,5,3),(1,2,4)]),(4,[(0,0,1),(0,5,3),(2,2,4)]),(4,[(0,0,1),(0,5,3),(2,1,4)]),(9,[(0,1,2),(0,5,3)]),(4,[(0,0,1),(0,5,4),(3,6,0)]),(15,[(0,0,1)]),(2,[(0,0,1),(0,5,3),(1,6,2)]),(12,[(0,0,3),(3,5,1)]),(9,[(0,1,2),(2,5,3)]),(4,[(0,0,1),(2,5,4),(3,6,0)]),(4,[(0,0,1),(2,5,4),(3,6,1)]),(12,[(0,0,1),(2,5,3),(1,2,3)]),(4,[(2,1,4),(3,5,0)]),(4,[(0,0,1),(2,5,4),(0,0,3)]),(4,[(1,2,4),(2,1,4),(3,6,0)]),(4,[(0,0,1),(2,5,4),(0,1,3)]),(17,[(1,1,3)]),(4,[(0,0,1),(1,0,1),(2,6,4)]),(4,[(0,0,1),(0,0,3),(2,0,4)]),(12,[(0,0,3),(1,5,2)]),(9,[(0,1,2),(1,0,3)]),(18,[(0,0,1)]),(2,[(0,0,1),(2,0,3),(1,2,3)]),(4,[(0,0,1),(2,0,4),(1,6,1)]),(4,[(0,0,1),(2,0,4),(3,6,1)]),(12,[(0,0,1),(2,0,3),(1,2,3)]),(4,[(0,0,1),(2,0,4),(0,1,3)]),(4,[(0,0,1),(1,2,4),(0,5,6)]),(4,[(0,0,1),(1,2,4),(0,0,6)]),(4,[(0,0,1),(1,2,4),(0,1,6)]),(12,[(0,0,1),(1,2,3),(0,5,6)]),(4,[(1,2,4),(0,1,5),(2,0,6)]),(4,[(1,2,4),(0,0,5),(3,6,1)]),(12,[(0,0,1),(1,2,3),(0,0,6)]),(19,[(0,2,3)]),(12,[(1,2,3),(2,1,3)]),(12,[(0,0,1),(1,2,3),(0,1,6)]),(12,[(0,1,3),(1,2,5)]),(15,[(2,0,1)]),(19,[(2,2,3)]),(4,[(1,0,1),(1,2,4),(0,5,6)]),(12,[(1,0,1),(1,2,3),(0,5,6)]),(9,[(0,1,3),(0,2,4)]),(4,[(1,0,1),(0,1,4),(3,6,5)]),(4,[(2,0,1),(3,5,3),(1,5,4)]),(12,[(2,0,1),(1,5,3),(1,2,3)]),(16,[]),(4,[(2,0,1),(1,5,4),(0,0,3)]),(4,[(2,0,1),(1,5,4),(0,1,3)]),(12,[(2,0,1),(3,5,3),(1,2,6)]),(12,[(2,0,1),(3,5,3),(1,2,3)]),(4,[(2,0,1),(0,0,3),(3,6,1)]),(4,[(2,0,1),(2,0,4),(3,6,1)]),(12,[(2,0,1),(1,2,3),(3,5,6)]),(2,[(1,2,3)]),(19,[(1,2,3)]),(4,[(3,0,1),(1,5,2),(2,1,4)]),(4,[(3,0,1),(1,5,4),(1,2,4)]),(12,[(3,0,1),(1,5,3),(1,2,3)]),(4,[(3,0,1),(1,5,4),(0,1,3)]),(4,[(3,0,1),(1,5,4),(0,1,4)]),(4,[(3,0,1),(1,5,4),(1,2,6)]),(12,[(3,0,1),(1,5,3),(1,2,6)]),(4,[(3,0,1),(1,5,4),(0,1,6)]),(4,[(3,0,1),(2,0,4),(1,6,5)]),(4,[(3,0,1),(2,0,4),(1,2,4)]),(4,[(3,0,1),(2,0,4),(0,1,3)]),(4,[(3,0,1),(1,2,4),(3,5,6)]),(12,[(3,0,1),(1,2,3),(3,5,6)]),(19,[(3,2,3)]),(9,[(1,0,3),(0,1,5)]),(9,[(1,0,3),(0,2,4)]),(9,[(1,0,3),(2,2,3)]),(9,[(1,0,3),(0,2,5)]),(4,[(3,0,1),(0,1,3),(2,0,6)]),(4,[(3,0,1),(0,1,4),(2,0,6)]),(9,[(0,2,3),(1,0,5)]),(20,[]),(4,[(3,0,1),(2,1,4),(3,6,0)]),(4,[(0,0,3),(1,5,1),(2,1,4)]),(4,[(0,0,3),(3,5,1)]),(12,[(3,0,1),(2,0,3)]),(4,[(0,0,3),(3,5,1),(2,0,4)]),(4,[(0,0,3),(3,5,1),(2,2,4)]),(4,[(0,0,3),(3,5,1),(1,1,4)]),(4,[(0,0,3),(0,0,4),(1,6,2)]),(4,[(0,0,3),(0,0,4),(3,6,1)]),(4,[(0,0,3),(2,0,4),(3,6,1)]),(4,[(0,0,3),(1,2,4),(0,0,6)]),(4,[(0,0,3),(1,2,4),(0,1,6)]),(4,[(0,0,3),(1,2,4),(3,0,6)]),(4,[(0,0,3),(1,2,4),(2,1,4)]),(4,[(0,0,3),(2,2,4),(2,1,4)]),(4,[(0,0,3),(3,2,4),(3,6,1)]),(4,[(0,0,3),(0,1,4),(1,2,6)]),(4,[(0,0,3),(1,1,4),(3,5,6)]),(4,[(0,0,3),(2,1,4),(3,6,0)]),(4,[(0,0,4),(1,5,2),(0,1,3)]),(4,[(0,0,4),(3,5,1),(0,1,3)]),(4,[(0,0,4),(0,1,3),(2,0,6)]),(12,[(1,0,3),(1,2,3),(0,0,6)]),(18,[(0,1,2)]),(21,[]),(4,[(2,0,4),(2,5,2),(3,6,0)]),(4,[(2,0,4),(0,5,1),(1,5,1)]),(4,[(2,0,4),(1,5,1),(2,1,4)]),(4,[(2,0,4),(2,5,1),(3,5,1)]),(4,[(2,0,4),(3,5,1),(1,2,6)]),(4,[(2,0,4),(3,5,1),(2,2,6)]),(4,[(2,0,4),(3,5,1),(1,2,4)]),(4,[(2,0,4),(3,5,1),(2,2,4)]),(4,[(2,0,4),(3,5,1),(0,1,3)]),(4,[(2,0,4),(3,5,1),(1,1,4)]),(4,[(2,0,4),(1,2,1),(0,5,6)]),(4,[(2,0,4),(1,2,1),(0,0,6)]),(2,[(2,0,3),(1,2,3),(0,0,6)]),(4,[(2,0,4),(1,2,4),(0,0,6)]),(12,[(2,0,3),(1,2,3),(0,0,6)]),(4,[(2,0,4),(1,2,4),(0,1,3)]),(4,[(2,2,4),(0,1,3)]),(4,[(2,0,4),(2,2,4),(0,1,3)]),(4,[(2,0,4),(0,1,3),(2,0,6)]),(4,[(2,0,4),(3,1,4),(1,5,6)]),(4,[(1,2,1),(0,0,5),(2,6,4)]),(4,[(1,2,1),(0,0,5),(2,1,4)]),(4,[(1,2,1),(3,0,5),(2,1,4)]),(4,[(3,2,1),(3,5,0),(1,6,4)]),(4,[(1,2,4),(0,0,5),(0,1,3)]),(4,[(1,2,4),(0,1,3),(2,0,6)]),(18,[(0,1,3),(0,1,2)]),(4,[(1,2,4),(1,1,4),(0,1,5)]),(4,[(1,2,4),(2,1,4),(3,1,5)]),(12,[(1,2,3),(0,0,5),(3,6,1)]),(18,[(2,1,2)]),(15,[(2,1,3)]),(4,[(1,2,4),(0,1,3),(2,1,4)]),(19,[(3,1,3)]),(4,[(1,2,4),(0,1,3),(3,1,5)]),(12,[(1,2,3),(1,1,3),(0,1,5)]),(12,[(1,2,3),(2,1,3),(3,6,0)]),(12,[(1,2,3),(2,1,3),(0,1,5)]),(20,[(2,0,2)]),(4,[(1,2,4),(2,1,4),(0,1,5)]),(12,[(1,2,3),(2,1,3),(3,1,5)]),(12,[(1,2,3),(0,1,5),(2,0,6)]),(12,[(1,2,3),(3,1,5),(1,6,3)]),(4,[(2,2,4),(0,1,3),(2,0,6)]),(4,[(2,2,4),(0,1,3),(2,1,4)]),(4,[(3,2,4),(3,5,0),(0,1,3)]),(4,[(3,2,4),(3,5,1),(0,1,3)]),(4,[(3,2,4),(0,1,3),(2,0,6)]),(4,[(0,1,3),(2,0,5),(1,6,4)]),(4,[(0,1,3),(2,0,5),(3,6,4)]),(4,[(0,1,3),(2,0,5),(0,1,4)]),(4,[(0,1,3),(2,0,5),(2,1,4)]),(4,[(0,1,3),(0,1,4),(2,0,6)]),(4,[(0,1,3),(0,1,4),(1,2,6)]),(4,[(0,1,3),(2,1,4),(3,6,0)]),(14,[(0,1,4)]),(4,[(1,0,2),(0,5,1)]),(19,[]),(12,[(1,0,2),(2,5,3)]),(14,[(0,1,2)]),(4,[(1,0,2),(2,1,4)]),(2,[(2,1,3)]),(4,[(2,0,2),(0,1,3)]),(4,[(2,0,2),(2,1,4)]),(9,[(0,1,2)]),(4,[(0,0,1),(3,5,0)]),(4,[(0,0,1),(0,5,3)]),(12,[(2,0,1)]),(2,[(0,0,1),(0,5,3)]),(4,[(0,0,1),(1,5,4)]),(4,[(0,0,1),(2,5,4)]),(2,[(0,0,1),(2,5,3)]),(4,[(2,0,4),(3,5,1)]),(12,[(0,0,1),(2,5,3)]),(4,[(0,0,1),(1,0,1)]),(17,[]),(4,[(0,0,1),(0,0,3)]),(4,[(0,0,1),(2,0,4)]),(4,[(0,0,1),(1,0,4)]),(2,[(0,0,1),(2,0,3)]),(15,[]),(12,[(0,0,1),(2,0,3)]),(12,[(0,0,1),(1,2,3)]),(4,[(0,0,1),(1,2,4)]),(4,[(0,0,1),(2,2,4)]),(12,[(2,2,3)]),(12,[(0,0,1),(2,2,3)]),(12,[(0,0,1),(3,2,3)]),(4,[(0,0,1),(0,1,3)]),(4,[(0,0,1),(2,1,4)]),(4,[(1,0,1),(1,2,4)]),(12,[(1,0,1),(1,2,3)]),(4,[(1,0,1),(0,1,3)]),(4,[(1,0,1),(0,1,4)]),(4,[(1,0,1),(2,1,4)]),(12,[(1,0,1),(2,1,3)]),(9,[(2,1,3)]),(4,[(1,0,1),(2,5,4)]),(12,[(1,0,1),(2,5,3)]),(4,[(2,0,1),(3,5,3)]),(4,[(2,0,1),(1,5,4)]),(12,[(2,0,1),(1,5,3)]),(4,[(2,0,1),(2,5,4)]),(12,[(2,0,1),(3,5,3)]),(4,[(2,0,1),(0,0,3)]),(4,[(2,0,1),(2,0,4)]),(22,[(2,0,3)]),(4,[(2,0,1),(1,2,4)]),(22,[(1,2,3)]),(4,[(2,0,1),(2,2,4)]),(22,[(2,2,3)]),(4,[(2,0,1),(0,1,3)]),(4,[(2,0,1),(2,1,4)]),(22,[(2,1,3)]),(12,[(3,0,1),(1,5,2)]),(4,[(3,0,1),(1,5,4)]),(12,[(3,0,1),(1,5,3)]),(12,[(3,0,1),(3,5,3)]),(4,[(3,0,1),(2,0,4)]),(9,[(1,0,3)]),(4,[(3,0,1),(1,2,4)]),(12,[(3,0,1),(1,2,3)]),(9,[(0,2,4)]),(18,[(0,1,3)]),(4,[(3,0,1),(0,1,3)]),(9,[(0,2,3)]),(4,[(3,0,1),(0,1,4)]),(4,[(3,0,1),(2,1,4)]),(9,[(2,2,3)]),(22,[(3,0,1),(2,1,3)]),(4,[(0,0,3),(0,0,4)]),(4,[(0,0,3),(2,0,4)]),(14,[(0,0,2)]),(4,[(0,0,3),(3,2,1)]),(4,[(0,0,3),(1,2,4)]),(4,[(0,0,3),(2,2,4)]),(4,[(0,0,3),(3,2,4)]),(4,[(0,0,3),(0,1,4)]),(4,[(0,0,3),(1,1,4)]),(4,[(0,0,3),(2,1,4)]),(4,[(0,0,3),(3,1,4)]),(22,[(0,0,3),(1,5,1)]),(4,[(0,0,4),(0,1,3)]),(12,[(1,0,3),(1,2,3)]),(18,[]),(4,[(1,0,4),(0,1,3)]),(4,[(1,0,4),(0,1,5)]),(4,[(1,0,4),(3,1,5)]),(4,[(2,0,4),(1,5,2)]),(14,[(2,0,3)]),(4,[(2,0,4),(2,5,2)]),(4,[(2,0,4),(0,5,1)]),(4,[(2,0,4),(1,5,1)]),(4,[(2,0,4),(2,5,1)]),(12,[(2,0,3),(3,5,1)]),(4,[(2,0,4),(1,2,1)]),(4,[(2,0,4),(3,2,1)]),(12,[(2,0,3),(1,2,3)]),(12,[(2,0,3),(2,2,3)]),(4,[(2,0,4),(0,1,3)]),(4,[(2,0,4),(1,1,4)]),(12,[(3,0,3),(1,5,2)]),(2,[(1,2,1),(0,0,5)]),(12,[(1,2,1),(0,0,5)]),(12,[(1,2,1),(3,0,5)]),(22,[(3,1,2)]),(4,[(1,2,1),(2,1,4)]),(12,[(1,2,1),(2,5,3)]),(4,[(3,2,1),(2,1,4)]),(4,[(1,2,4),(0,1,3)]),(12,[(1,2,3),(0,1,5)]),(12,[(1,2,3),(3,0,5)]),(12,[(1,2,3),(1,1,3)]),(12,[(1,2,3),(3,1,5)]),(12,[(2,2,3),(2,1,3)]),(12,[(3,2,3),(3,5,0)]),(12,[(3,2,3),(3,5,1)]),(4,[(3,2,4),(0,1,3)]),(4,[(0,1,3),(2,0,5)]),(4,[(0,1,3),(0,1,4)]),(4,[(0,1,3),(1,1,4)]),(22,[(3,1,3)]),(4,[(0,1,3),(2,1,4)]),(4,[(0,1,3),(3,1,4)]),(12,[(1,1,3)]),(12,[(0,1,3),(2,0,5)]),(4,[(1,1,4),(0,0,5)]),(4,[(1,1,4),(2,1,4)]),(4,[(1,1,4),(0,3,5)]),(4,[(2,1,4),(1,5,0)]),(12,[(2,1,3),(3,5,0)]),(4,[(2,1,4),(1,5,2)]),(12,[(2,1,3),(1,5,2)]),(12,[(3,1,3),(1,5,0)]),(2,[(3,1,3),(3,5,0)]),(12,[(3,1,3),(3,5,0)]),(12,[(3,1,3),(1,5,2)]),(2,[]),(12,[(1,0,2)]),(12,[(2,0,2)]),(4,[(0,0,1)]),(12,[(0,0,1)]),(4,[(1,0,1)]),(12,[(1,0,1)]),(4,[(2,0,1)]),(22,[]),(9,[]),(4,[(3,0,1)]),(12,[(3,0,1)]),(4,[(0,0,3)]),(12,[(2,0,3)]),(2,[(0,0,3)]),(12,[(0,0,3)]),(4,[(1,0,4)]),(12,[(1,0,3)]),(4,[(2,0,4)]),(22,[(3,0,3)]),(2,[(1,2,1)]),(22,[(1,2,1)]),(2,[(3,2,1)]),(22,[(3,2,1)]),(4,[(1,2,4)]),(12,[(1,2,3)]),(4,[(2,2,4)]),(2,[(3,2,3)]),(12,[(3,2,3)]),(4,[(0,1,3)]),(12,[(0,1,3)]),(12,[(2,1,3)]),(4,[(1,1,4)]),(4,[(2,1,4)]),(2,[(3,1,3)]),(4,[]),(12,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,14,15,20,21,22,27,30,31,32,34,36,38,42,43,46,47,48,50,52,54,58,62],[0,1,2,3,7,8,9,10,11,12,13,16,17,18,19,23,24,25,26,28,29,33,35,37,39,40,41,44,45,49,51,53,55,56,57,59,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,16384,32768,1048576,2097152,4194304,134217728,1073741824,2147483648,4294967296,17179869184,68719476736,274877906944,4398046511104,8796093022208,70368744177664,0x800000000000,281474976710656,0x4000000000000,4503599627370496,0x40000000000000,0x400000000000000,0x4000000000000000]
def stop_QM : List Nat := [1,2,4,8,128,256,512,1024,2048,4096,8192,65536,131072,262144,524288,8388608,16777216,33554432,67108864,268435456,536870912,8589934592,34359738368,137438953472,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,562949953421312,0x8000000000000,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 395 395 549755813887 25 39 549755813888 (ofL [549755813889,0x200000000040000,68719476736,0x40000000008000,8589934592,0x8000000001000,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,0x200000000040000,68719476736]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,3,9,8,1,13,5,11,18,19,241,218,35,63,20,14],[104,17,96,92,32,135,93,97,70,305,40,21,228,38,57,233],[95,191,85,86,284,361,25,139,159,246,125,56,37,112,127,177],[65,396,2,400,401,402,261,276,90,226,395,399,404,138,330,4],[397,403,408,41,87,146,238,295,398,405,406,411,414,420,424,89],[115,186,243,410,412,415,418,422,430,59,77,216,225,371,407,413],[419,428,429,433,447,457,72,382,409,421,423,434,435,437,446,455],[459,461,79,222,251,267,281,345,363,365,368,389,393,7,34,427],[432,436,439,448,449,450,451,453,458,67,98,113,476,147,545,546],[584,269,274,339,376,391,10,416,417,425,431,441,442,444,445,456],[68,464,467,480,484,491,514,519,520,540,185,235,358,370,387,390],[426,438,440,443,74,103,460,462,463,466,468,471,473,474,475,126],[478,483,485,486,487,488,494,495,496,510,512,515,521,524,525,526],[527,531,537,538,539,542,543,554,168,244,248,277,279,283,362,366],[6,30,36,39,452,55,454,465,469,119,472,123,477,482,490,492],[493,497,498,504,505,507,508,509,511,513,518,522,528,529,530,532],[541,548,549,550,551,167,553,555,556,558,559]]
def stop_d_3 : List (List Nat) := [[yF,y0e,y0r,y2],[y2v,y0r,y0,y2]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[yF,ya,y0,y2,y6],[ya,yf,y2,y06,y6],[ya,yf,y0A,y2,y5],[y4L,ya,y0,y2,y5],[ya,y2w,y0,y5,y6],[ya,y0,y2,y2x,y6],[y4M,ya,y0,y3,y2],[yF,ya,y0,y2y,y2],[yF,y0r,y0,y3,y2],[yF,y2z,y0,y2,y6],[yF,y0r,y0,y2,y6],[yF,ya,yf,y2,y6],[yF,y0e,ya,y2,y6],[y0e,y0r,ya,y2,y5],[y1,yf,y0A,y2,y06],[y2v,y1B,y0,y2,y6],[y0r,y1B,y0,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 9 [0x6d06d0fd0fd0fd]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 17 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[y1,y9,yd,y4,yp,y6],[yq,y1,y9,yd,y5,y6],[yj,y1,y9,yf,y5,y6],[ya,y0,y2,y5,y6],[y2A,y1,y0,yd,y5,y6],[yj,y1,y0,yp,y6],[y1,y7,yf,y2,y0f,y5],[yc,y1,yW,y8,y2,y5],[y1,y0,yW,y8,yd,y5],[y02,y1,yW,y2,y4,y5],[y1,yN,y0,yW,y8,y5],[yF,ya,y7,y0,y2,y6],[ya,y0,y3,y2,y06,y0i],[ya,y0,y2,y06,y6],[yF,ya,y0,y3,y2,y5],[ya,y0,y0B,y3,y2,y0i],[ya,y0,y2B,y2,y5],[ya,y0,y0B,y2,y6],[yF,yj,ya,y0,y2,y6],[ya,y0,y0A,y2,y5,y6],[yj,ya,yf,y2,y5,y6],[ya,y0,y3,y2,y5,y4N],[y2C,ya,y0,y2,y5,y6],[ya,y2w,y0,y3,y5],[ya,y0,y3,y2,y5,y2x],[y2D,ya,y0,y2,y5,y6],[y4O,ya,y3,y2,y5],[y1C,ya,y0,y3,y2,y0i],[y1C,ya,y0,y2,y6],[yF,ya,y0,y3,y2,y0i],[ya,y0,y2,y5,y0i,y6],[yA,ya,y0,y2,y5,y0i],[ya,y0,y3,y2,y5,y0i],[yF,y2E,ya,y0,y3,y2],[yF,ya,y0,y3,y2,y6],[yF,ya,y0,y2,y5,y6],[yF,ya,y0,y2,y6],[yF,yA,ya,y0,y2,y5],[yF,y0j,ya,y0,y3,y2],[ya,y0,y2y,y2,y5],[ya,y0,y4P,y3,y2,y5],[y4Q,ya,y0,y3,y2,y5],[ya,y0,y0n,y2,y5],[y0w,ya,y0,y3,y5],[y0r,ya,y0,y3,y2,y5],[ya,yf,y3,y2,y5],[y2z,ya,y0,y2,y5,y6],[y0r,ya,y0,y2,y5,y6],[ya,yf,y0,y2,y5,y6],[ya,yf,y2,y5,y6],[y0e,ya,y2,y5,y6],[yg,ya,y0,y2,y5,y6],[ya,y0,yd,y2,y5,y6],[ya,y4R,y0,y3,y2,y5],[ya,y0,y3,y2,y4S,y5],[ya,y0,y2,y0g,y5],[y1,y0,y0A,y2,y06,y6],[yj,y1,yf,y2,y06,y6],[yj,y1,yf,y0A,y2,y5],[y4T,y1,yf,y2,y5,y6],[yu,yS,y1,y7,yf,y5],[y1B,y0,y2,y5,y6],[y4U,y1,y0,y4,y5,y6],[y1,y0,y2,y2F,y0x,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 17) (nx := stop_x_4) (decHints stop_P 152 [0xf40111e40e07d7d4,0x40f40040f0e06d40,0x50f5af00440640,0xf4d0f606050f666d,0xe24f3324f24f3124,0xd00f18d024f00f31,0x4462e440f49d1e48,0x460f00ad9d40f046,0x32ff0fe0f10f000e,0x60046ad440f440f,73853028851400974,0x70fe0f4010f0406,0x32f460e01100f0f6,0x6dd2f00460e070f6,0x681f42d2f650fd2f,14704671]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[yq,y1,y0,yd,y0x,y6],[y4V,y1,y0,yd,y5,y6],[y4W,y1,y2,y4,y5,y6]]
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 17) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 67 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[y1,y9,y2,y4,y5,yp,y6],[y1,y9,y2,y4,yp,y6],[y1,y9,y2,y0f,y4,y5,y6],[yb,y1,y9,yd,y4,y5,y6],[yq,y1,y9,y2,y5,y6],[y0h,yj,y1,y0,y3,y5],[yc,yj,y1,y9,y3,y5],[yj,y1,y9,y0,y5,y6],[yc,y1,y03,y9,y2,y5,y6],[y1,y03,yN,y0,y2,y5,y6],[y1,y03,y9,yf,y2,y5,y6],[y1,y03,y9,y0,yd,y5,y6],[yq,y1,y0,y2,y5,y6],[yj,y1,y0,y2,y5,y6],[yg,yj,y1,y0,y3,y5],[y1,y9,yz,y2,y4,y5,y6],[y1,y9,yd,yR,y4,y5,y6],[y0M,y1,y9,y2,y4,y5,y6],[y1,y9,y2,y1D,y4,y5,y6],[yc,y1,y9,y7,y2,y5,y6],[y1,yN,y7,y0,y2,y5,y6],[y1,y9,y7,yf,y2,y5,y6],[y1,y9,y7,y0,yd,y5,y6],[y1,yN,y2,y4,y5,yX,y6],[y1,y9,yd,y4,y5,yX,y6],[yc,y1,yN,y2,y4,y5,y6],[yc,y2G,y1,y2,y4,y5,y6],[yc,y1,y9,y8,y2,y5,y6],[yc,y1,y9,yd,y4,y5,y6],[yc,yu,y1,y9,y4,y5,y6],[y1,y0,y2,y4,yp,y6],[y02,y1,y9,y2,y4,y5,y6],[yS,y1,y9,y0,y4,y5,y6],[y02,y1,yN,y2,y4,y5,y6],[yS,y1,yN,y0,y4,y5,y6],[y1,yN,y0,y8,y2,y5,y6],[y1,y9,yf,y0N,y4,y5,y6],[yS,y1,y9,yf,y4,y5,y6],[y1,y9,yf,y8,y2,y5,y6],[yu,y1,y9,yf,y4,y5],[y1,y9,y0,y8,yd,y5,y6],[y1,y9,yd,y15,y4,y5,y6],[y02,y1,y9,yd,y4,y5,y6],[y2A,y1,y0,y2,y5,y6],[y1,y0,y8,yd,yR,y5,y6],[y1,y0,y8,y2,y1D,y5,y6],[y1,y0,y2,y05,yp,y6],[y1,y0,y2,y05,y0f,y5,y6],[yb,y1,y0,yd,y05,y5,y6],[y1,y0,y2,y0f,y4,yp,y6],[yb,y1,y0,yd,y4,yp,y6],[yj,y1,y0,y3,y5,yp],[y1,y7,y0,y2,yp,y6],[y1,y0,y0n,y2,y4,yp],[y1,yz,y0,y2,y4,yp,y6],[y1,yf,y0,y2,y4,yp,y6],[y1,y0,y8,y2,yp,y6],[y1,y0,yd,y2,y4,yp,y6],[y1,y0,yd,y4,yp,y6],[yu,y1,y0,y4,yp,y6],[y1,y0,y2,y0O,y0f,y4,y6],[yb,y1,y0,yd,y0O,y4,y6],[yb,yj,y1,y0,y5,y6],[y1,y7,y0,y2,y0f,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 274 [0x60e1fd01011fd7e1,0x442216d1e177b5f1,0x43004e4143c00df3,0x400e16e04415e014,0x1410e050f4044011,0x7d0161e16d1e150f,0xe07d7d2e0151e177,0x44050014110010,0x441104e41444b344,0xff00df06150f0e16,0xe016b7e12214010d,0x80e161801020e011,0x162190e156166e10,0x3b1e177102e126d1,0x11601198e160c001,0x9610dffd10419690,0x421e49710df413e4,0x8d1441172e10e48d,0x76e193e100191911,0xf91610df9fd01191,0x610df99810df610d,0xe10169205e194e1,0xd0e0141e0448d410,73]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[yb,y1,y7,yf,y2,y5,y6],[yb,y1,y7,y0,yd,y5,y6],[y1,yf,y0,y2,y0f,y4,y5],[y1,y0,y8,y2,y0f,y5,y6],[yb,yS,y1,y0,y4,y5,y6],[yb,y1,y0,y8,yd,y5,y6],[yb,y1,y0,y4X,y4,y5,y6],[y1,yf,y2,y4,yO,y6],[y1,y0,y8,y2,yO,y6],[y1,y0,yd,y2,y4,yO,y6],[y1,y0,y2,y0g,y4,yO],[y1,yf,y2,y4,yO,y0P],[y1,y0,y8,y2,yO,y0P],[y1,y0,y4Y,y2,y4,yO,y0P],[y1,y0,y2,y16,y4,yO],[yc,y1,yW,y2,y4,y5,y6],[yc,y1,yW,y2,y4,y5],[yc,yv,y1,y8,y2,y5,y6],[y1,y0,yW,y8,y2,y5,y6],[y1,y0,yW,yd,y2,y4,y5],[y1,yN,y0,yW,y2,y4,y5],[yS,y1,y0,yW,y2,y4,y5],[y1,y0,yW,y8,y2,y5],[yg,y1,y0,yW,y2,y4,y5],[yv,y1,yf,y8,y2,y5,y6],[yq,yv,y1,y2,y5,y6],[yv,y1,y0,y8,yd,y5,y6],[yv,y1,yz,y2,y4,y5,y6],[y02,yv,y1,y2,y4,y5,y6],[y1,y0,y4Z,y2,y4,y5],[ya,y7,y0,y3,y2,y5,y0i],[yF,ya,y7,y0,y3,y2,y5],[ya,y7,y0,y2,y5,y6],[y1,y7,y0,y2,y06,y6],[ya,y0,y3,y2,y5,y06],[ya,y0,y0B,y3,y2,y5],[yj,ya,y0,y3,y2,y5,y0i],[yF,yj,ya,y0,y3,y2,y5],[yj,ya,y0,y2,y5,y6],[yg,yj,ya,y0,y3,y5],[y2C,ya,y0,y3,y2,y5],[y2D,ya,y0,y3,y2,y5],[ya,y0,y3,y50,y2,y5],[y1C,ya,y0,y3,y2,y5],[ya,y0,y3,y2,y5,y0i],[yF,ya,y0,y3,y2,y5],[y2E,ya,y0,y3,y2,y5],[ya,y0k,y0,y3,y2,y5],[yc,ya,y0,y3,y2,y5],[ya,y0,y3,y2,y5,y6],[ya,y0,y2,y5,y6],[yA,ya,y0,y2,y5],[y0j,ya,y0,y3,y2,y5],[ya,y0,y3,y07,y2,y5],[yg,ya,y0,y3,y2,y5],[yj,y1,y0,y2,y06,y6],[yg,yj,y1,y0,y3,y06],[y51,yj,y1,y3,y2,y5],[yj,y1,y0,y2B,y2,y5],[yj,y1,y0,y0B,y2,y6],[yg,yj,y1,y0,y0B,y3],[yj,y1,y0,y0n,y2,y5],[y0w,yj,y1,y0,y3,y5],[yj,y1,yf,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 833 [0x169d09619d6966bc,0xa10dfa10df969001,0x3e10811b10df9009,0xe43419000e190019,0xc10dfc10df900410,0x3e10011d10df9009,0x10e4341900190019,0xe6af0046af04004,0x1ad6414ad046af44,0xf60f010f0160f01,0xe1e0fadae102e0f1,0x71696f10df411e00,0x20df9b009e1770e1,0x10f01960f69660c1,0x6010641002e4141,0x600f0f41006f0f60,0xf0e0606060404010,0x50504050040f4040,0x4e0434f14432f0e0,0x4004614343e070f4,0xe042e0481f434f4b,0xb3441441e001f041,0x2f43440091f40e01,0x67af4b64b01081f3,0xf40062e01042f1d,0x2c611f06091f4007,0x4300440a1f0042f4,0xe44b443441b6441b,0x161e08af03003005,0x441130e043c5f431,0xb1332e030e0d5f03,0xe034352f4b1f3314,0xe021f3030e044110,0x646113060667e060,0xe2f440e04434f446,0x41d14400448af640,0xf460e4c1f1e41b34,0x30e431f4c1f44f2,0x1316606057fe5f03,0x66030034431f34f,0x2f31f444f31f3116,0x2f54ff5fd1f72f46,0x403f640400444f48,0x1e462f3e43414004,0x23f04004464f13f,0x3e067f3441d1441e,0x432e044343410404,0x41040e040330e041,0x74f668af72f60660,0x2e06013e077f62e0,0x1f00d5f001613404,0xd1fe5ff2f42c1162,72364316450312031,0x36f06026f87f0404,0xdee016192f433f14,0x54f57f40e1d61e07,0xf484f441d1d45e04,0x40034147d041e08a,0x441b94f4004082f,0x431e4040a4f46004,0x30031b3fb60e414,0xd33f4434b1144066,0xe070f40f0e041141,0xf440f40fb4f04050,0xe43004409af0040,0x4404fb360e04e41,0xfbfb60e001ffb0e,0xe091f5af0e0441e,0x500400e5af406604,0xf10e06e434400440,0xe42e03110010e023,0x467ffb3e4144fb31,0x77f80f0e02e431e,0x32050103230060e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[yj,y1,y0,y0A,y2,y5,y6],[yj,y1,yf,y0,y2,y5,y6],[yj,y1,yf,y2,y5,y6],[yj,y0e,y1,y2,y5,y6],[yj,y1,y0,y5,y6,yw],[yg,yj,y1,y0,y2,y5,y6],[yg,yj,y1,y0,y5,y6],[yj,y1,y0,yd,y2,y5,y6],[yA,yg,yj,y1,y0,y5],[yj,y1,y0,y17,y3,y5],[yj,y1,y0,y2,y0g,y5],[yj,y1,yz,y0,y3,y5],[yS,y1,y7,y0,y2,y5,y6],[y1,yN,y7,yf,y2,y5,y6],[y1,y7,yf,y2,y0N,y5,y6],[y18,y1,y7,yf,y2,y5,y6],[yS,y1,y7,yf,y2,y5,y6],[yu,y1,y7,yf,y2,y5],[y2H,y1,y0,y2,y5,y6],[y1,y7,yz,y0,y2,y5,y6],[y02,y1,y7,y0,y2,y5,y6],[y1,y0,y52,y2,y5,y6],[yq,y1,y0,y0n,y2,y5],[yS,y1,y2,y4,y5,yX,y6],[y1,yf,y19,y2,y4,y5,y6],[y2I,y1,y0,y2,y5,y6],[y1,y0,y19,yd,y4,y5,y6],[y1a,y1,y0,yd,y4,y5,y6],[y53,y1,y0,y2,y4,y5,y6],[y1,y0,y3,y54,y4,y5],[y1,yf,yH,y2,y4,y5,y6],[y1,y0,y8,yH,y2,y5,y6],[yc,yS,y1,y2,y4,y5,y6],[yc,yu,y1,yf,y2,y4,y5],[yc,y1,y2J,y2,y4,y5,y6],[yc,yq,y1,y0,y2,y5,y6],[yc,y1,y2K,y2,y4,y5,y6],[yq,y1,y0,y3,yd,y5],[y1,yN,y0,y0N,y4,y5,y6],[y18,yS,y1,y0,y4,y5,y6],[yu,yS,y1,yf,y0,y4,y5],[yS,y1,y0,y1E,y2,y4,y6],[yS,y1,y0,y8,y2,y5,y6],[yq,y1,yf,y0,y2,y5,y6],[yu,y1,yf,y0,y8,y5],[y55,y1,y0,y2,y4,y5,y6],[y1,yf,y0Q,y2,y4,y5,y6],[yg,yu,y1,yf,y0,y4,y5],[y1,y0,y2,y56,y5,y6],[y57,y1,y0,y2,y4,y5,y6],[y1,y0,y8,y2,y0x,y6],[yq,y1,y0,y2,y5,y0x,y6],[yq,y1,y0,y2,y0x,y6],[yq,y1,y0,y2,y2L,y6],[yq,y1,y0,y2,y2F,y5,y6],[yg,yq,y1,y0,y2,y5,y6],[yq,y1,y0,yd,y2,y5,y6],[yq,y1,y0,yd,y5,y6],[yq,yu,y1,y0,y5,y6],[y1,yz,y0,y8,y2,y5,y6],[y02,y1,y0,y8,y2,y5,y6],[yu,y1,y0,y8,yd,y5],[y1,yN,y0,y8,yd,y5,y6],[y1,y0,y8,yd,y15,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 405 [0xc87f00c4fb4f611f,0xfa1f80f80f050fb,0xfc4f559af6626f8,0xe011550080f580f8,0x4141152e01036f14,0xe45440e1412e4004,0x44fb90e4133f1421,0x6692f24454493e41,0x492e4244fb90e424,0x10e4a4f16e4fb34e,0x33e4000e43441144,0xf6100264e43a20df,0x629d686bc011b20d,0x1051108100143f81,73487229973239358,0x400140500140010e,0xe014110046f01401,0x61100441e010e052,0x6c20df000e133101,0x60e0155e177102e1,0x944211682e490096,0x251366d20df34154,0x1120243f26a2fa2f,0x156121163e153e16,0x165e15191610250e,0xdf7510e0771502e,0x5027575752e759e2,0xd4f750e757e20df7,0x753f77e20dfe20df,0x66577466f20df702,0xd4f60e7577f20df5,0x20dfd20df16d0c07,0x211d20df5553f66d,0x21e150e177161e12,0x127e156170e10612,3169]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[y02,y1,y0,y8,yd,y5,y6],[y1F,y1,y0,y8,yd,y5,y6],[y1,y0Q,y0,yd,y4,y5,y6],[y1,yz,y0,yd,y4,y5,y6],[yu,y1,yz,y0,y4,y5,y6],[y1,yN,y2,y15,y4,y5,y6],[y02,y1F,y1,y2,y4,y5,y6],[y02,y1,y0,y2,y0O,y4,y6],[yq,y1,y0,y2,y58,y5],[yq,y1,y0,y2,y0g,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 38 [0xf6960c120df9b162,76286588018071136,0x11010e7466030df7,4614657046]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 202 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[y1,y0,y3,y2,y4,y5,y59],[y5a,y1,y0,y3,y2,y5],[y1,y0,y3,y5b,y2,y4,y5],[y1,y9,y3,y2,y4,y5,yp],[yb,y1,y9,y2,y4,y5,y6],[yq,y1,y9,y3,y2,y5],[yj,y1,y9,y0,y3,y5],[y0h,y1,y03,y0,y3,y2,y5],[yc,y1,y03,y9,y3,y2,y5],[y1,y03,y9,y0,y2,y5,y6],[yc,y1,y03,y0,y3,y2,y5],[y1,y03,y0,y2,y5,y6],[yA,y1,y03,y0,y2,y5],[yg,y1,y03,y0,y3,y2,y5],[y0R,y1,y9,y3,y2,y4,y5],[y1,y9,y0,y5c,y2,y4,y5],[y0w,y1,y9,y0,y3,y4,y5],[y1,y0,y2,y4,y5,y2M,y6],[y1,y9,yz,y3,y2,y4,y5],[y1,y9,y0,y3,yH,y4,y5],[y0h,y1,y9,y0,y2,y4,y5,y6],[y1,yz,y0,y3,y2,y4,y5],[y1,y0,y3,yH,y2,y4,y5],[y0h,y1,y7,y0,y3,y2,y5],[y0h,y1,y0,y2,y4,y5,y6],[y0h,yA,y1,y0,y2,y4,y5],[y0h,y1,y0,y3,y8,y2,y5],[y1,y9,y2,yR,y4,y5,y6],[y0M,y1,y9,y3,y2,y4,y5],[yc,y1,y9,y7,y3,y2,y5],[y1,y9,y7,y0,y2,y5,y6],[yc,y1,y9,y3,y2,y4,y5],[y1,y9,y0,y0n,y2,y4,y5],[y1,y9,y2,y4,y5,yX,y6],[yc,y1,y9,y0,y2,y4,y5,y6],[yc,y1,y9,y3,y2N,y2,y4,y5],[yc,y1,y9,y3,y0C,y4,y5],[yc,y1,y9,y3,yH,y4,y5],[yc,y1,y9,y3,y2,y4,y5,y6],[yc,y1,y9,y2,y4,y5,y6],[yc,yA,y1,y9,y2,y4,y5],[yc,y1,y9,y3,y8,y2,y5],[y1,yN,y0,y3,y2,y4,y5],[y1,y9,yf,y3,y2,y4,y5],[y1,y9,y0,y3,yd,y4,y5],[yb,y1,y0,y2,y4,y5,y6],[y1,yN,y9,y0,y2,y4,y5,y6],[y1,yN,y0,y2,y4,y5,y6],[y2G,y1,y0,y2,y4,y5,y6],[y1,y9,yf,y0,y2,y4,y5,y6],[y1,y9,yf,y2,y4,y5,y6],[y0e,y1,y9,y2,y4,y5,y6],[y1,y9,y0,y8,y2,y5,y6],[yg,y1,y9,y0,y2,y4,y5,y6],[y1,y9,y0,yd,y2,y4,y5,y6],[y1,y9,y0,yd,y4,y5,y6],[yu,y1,y9,y0,y4,y5,y6],[y1,y9,y0,y2,y4,y5,y6],[y1,y5d,y0,y3,y2,y4,y5],[y1,y1G,y9,y3,y2,y4,y5],[y1,y9,y0,y2,y0g,y4,y5],[y1,y0,y8,y2,yR,y5,y6],[yg,y1,y0,y2,yR,y4,y5,y6],[y1,y0,yd,y2,yR,y4,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 202) (nx := stop_x_6) (decHints stop_P 1826 [0x3031e2191130df75,0xe4114226060250,0x5611771106060203,0x62611e0660260022,0x5161e1061010011e,9112821361017345,0xdf1216620560601,0x300e3230df519123,0x63004256060220,0x330df41142201206,0x1e2330df330df117,0x12200226dfd21011,0xe16dfd2e154e101,0x1173221d0f7e150f,0x2323731213430df7,0x2121e17373731213,0x31530df1530df2e1,0x2231131313221131,0x108fe013130e200f,0x630df01211630df,0x42e0204630df145e,0xad0e09d7e048d321,0x336036aaf1130e0,0x8d1e3aaf31133066,0x61210e30d3112933,0x9d1e30d311311323,0x5f9e1260f61161e3,0x1ad13c00f13c7d1b,0xf3e16110f19161e,0xd113221f0f1e0f6,0x311306600e6336,0x2560061e300330d3,0x566e1a30df515611,0x3b5516151a30df51,0x5515161e15e62c55,0x2651615515165161,0x62e026026060602,0x20026e1f0e565266,0x21e60e027265562e,0xdf11362260206020,0x6066030036036c30,0x334b1e3c30df3116,0x1004d30df3611625,0x43e30df304104004,0x39e13322b4114334,0x40df41456144161,0x130e141141343141,0x2331300340e03110,0x41145d4341e32b23,0x9010ae122b323323,0x10105169919404e1,0x240df3061822193b,0x13211e3130303e4f,0x1133281f12310300,0x30404043456f4323,0x1f8e40440430e414,0xdf130e1540df948,0x406600e3e4f124,0xdb321e3012060063,0x56f23456f1411332,0x404054601e404044,0x43440e00e400431e,0x6006740df1130e41,0x740df31144066033,0xb11911298d3440e3,0x61011600644b2f92,0x911540df992b2b98,0x660229911540df0e,0x2600644292b9fb90,0xf1133e22b92b992e,0x336036066033940d,0x11e32933940df311,0x101f3e197f11007e,0x40df300142f91f1e,0xb40df3200110011b,0x31133291f1133003,0x1141e041214c40df,0x40e0303c40df3004,0x1211f009d3003411,0x14000e17d01056ae,0x10011b5f161a1f49,0x5f1c5f11f10110ad,0x1400412140d3001d,0xb4114330030d0041,0x5610016139e13322,0x1101343141f1f010,0x1e40df5e10130e10,0xe1b1f114140e1001,5261248027513588,0xf441450e4149173f,0x431414041050df11,0x4e4143434150df2e,0x34250df2e433443,0x23223202264e4343,0x2114114415142b2b,0x50df60f441e2b73f,0xdfc1fe2f21f41140,0xb002231ff2f11350,0x6600422440e242b2,0x2422422002e2b0e2,0x32361213450df31e,0x1e3450df3113110e,0xc13111e32c1f6116,91588222898676503,0x1132334004600633,0x23138c8c320e327c,0x326356300166116,0xe328c11023113013,0x3016610e390f2320,0x330233263563060,0x1003e1290f133233,0x116b6b1456103b01,0xb2e1002e13b16154,0xdf10f44f57f60013,0xdf7c17c17c0e1850,0x72f41f62f1e7cf00,0xfa1f1140846006dd,0xdfd1f21fb1f850d,0x2e101002e1221185,0xe17c1408456103b0,0xc51617c223e1e2f6,0x50dfc5f8844f0e1b,0xf88165515e8c11b,0xf1661996b50df56e,0x82f11273f54f11f5,0x2203f8b118bb50df,0x8c1173f0e10101e1,0x116190e1561003e1,0xdb5f1156ae10018b,0x1e161d1f19160e17,0x3c182fc1f2e100f7,0x581f1401922113f1,0xe10c50617c0e1bb,0x50df13fd0f01f57f,0xe90f010df0e90f1e,0x56f0f065510cd0f1,0x64f01661996e50df,0xf52fe50dfd5f023f,72305130477423602,0x190e1568e190f0e1,0x103f8b131f0e160e,0x7d010561009e1221,0xe101101617c49141,0x1300190f0e18c2b0,0x64406600e32b12b,0x2b0e322b33031060,0x304114004121432b,0x7e13322b44330066,0x415c414561161344,0x1e1331e134114431,0x4f113b170000fe10,0x7b0016177f191617,0x74f0ccb01f11bb54,197]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[y0M,y1,y0,y2,y4,y5,y6],[y1,y0,y2,y1D,y4,y5,y6],[y0M,y1,y0,y3,y8,y2,y5],[y1,y0,y2,yR,y0g,y4,y5],[y5e,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y5f,y4,y5],[y1,y0,y3,y2,y05,y5,yp],[yb,y1,y0,y2,y05,y5,y6],[yb,y1,y0,y2,y4,y5,yp,y6],[yb,y1,y0,y2,y4,yp,y6],[y1,y7,y0,y3,y2,y5,yp],[y1,y0k,y0,y3,y2,y4,yp],[yc,y1,y0,y3,y2,y4,yp],[y1,yz,y0,y3,y2,y4,y5,yp],[y1,y0,y3,y2,y4,yp,y6],[y1,y0,y2,y4,y5,yp,y6],[y1,y0,y2,y4,yp,y6],[yA,y1,y0,y2,y4,y5,yp],[y0j,y1,y0,y3,y2,y4,yp],[y1,y0,y3,y8,y2,y5,yp],[y1,y0,y3,y2,y4,y5,yp],[y1b,y1,y0,y2,y4,y5,y6],[yb,y1,y0,y2,y5g,y4,y5],[yb,y1,y0,y2,y0O,y4,y6],[yb,yj,y1,y0,y3,y5],[yb,y1,y7,y0,y2,y5,y6],[yb,y1,y0,y0n,y2,y4,y5],[yb,y0w,y1,y0,y3,y4,y5],[yb,y1,y0,y3,yH,y4,y5],[yc,yb,y1,y0,y2,y4,y5,y6],[y1,y0,y3,y2,y0f,y4,y5],[yb,y1,y0,y3,yd,y4,y5],[y18,y1,y0,y2,y4,y5,y6],[yb,y1,y0,y2,y0f,y4,y5,y6],[y1,y0,y2,y0f,y4,y5,y6],[yb,y1,yf,y0,y2,y4,y5,y6],[yb,y1,y0,y8,y2,y5,y6],[yg,yb,y1,y0,y2,y4,y5,y6],[yb,y1,y0,yd,y2,y4,y5,y6],[yb,y1,y0,yd,y4,y5,y6],[yb,yu,y1,y0,y4,y5,y6],[y5h,y1,y0,y3,y2,y4,y5],[yb,y1,y0,y2,y0g,y4,y5],[y1,y0,y1H,y8,y2,y5],[yg,y1,y0,y1H,y2,y4,y5],[y1,y0,y2,y4,y5,yO,y6],[y1,y0,y2,y4,yO,y6],[y1,y0,y2,y4,y5,yO,y0P],[y1,y0,y3,y8,y2,y5,yO],[y1,y0,y3,y07,y2,y4,yO],[y1,y0,y2,y4,yO,y0P],[y1,y0,y3,y8,y2,yO],[y1,y0,y3,yH,y2,y4,yO],[y1,y0,y1E,y3,y8,y2],[yc,y5i,y1,y3,y2,y4,y5],[yc,yv,y1,y2,y4,y5,y6],[yc,yv,y1,y3,y8,y2,y5],[y1,y0,yW,y2,y4,y5,y6],[y1,y0,yW,y2,y4,y5],[yv,y1,yf,y2,y4,y5,y6],[yv,y1,y0,y8,y2,y5,y6],[yg,yv,y1,y0,y2,y4,y5,y6],[yv,y1,y0,yd,y2,y4,y5,y6],[yq,yv,y1,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 202) (nx := stop_x_6) (decHints stop_P 2148 [0x4004414540044149,0xe491f9449461e0,0xf4f10ef4f0041490,0x6058842f81ef4f1,0x360df77f16150088,0xdf1133e084600611,0x3633606606003460,0x29001e37300611,0x13e414411442e133,0x45c0e450e4643414,0x64040044143002e,0x60df400440044003,0x40df1341432e4345,0x6060330301e37b12,0x60061133030427b,0x2191660df1179012,0x2206f920300e31e,0x6063313061122606,0x61106f9113b78e13,0x22187f9e116f1615,0x6d3e147b119a7ffd,0x7b106f711a7f71e1,77528343300217109,0x227191960df115b9,0xe322060633f244,0x41160602292f9203,0x384f21e37b1e1030,0x3311003300331e13,0x3e3902001411432,0x294f323013003320,0x212116b6b76b16b1,0x2072722112331e21,9589468661613065,0x16b16b16b10e6b01,0x2f1917ba7f997ffd,0x5041917ba7f9090b,0x8221106067970e91,0xb16b716b6b5e1016,0x116b16b16b6b16b6,0x7f7192f997f0e16d,0xf7191a4f19194f1a,0x9af1917b1a7f71b4,0x9797979baf191c4f,0x606b6b0e20219897,0x4e2fb997b7b97960,0x22060602041e2020,0x7b7922116b293311,0x60df117922001e29,0xf920300e31e2191a,0x76067727606022b4,0x16b1176b0e130611,0xb6b20300e31e216b,0x6030411226060226,0x6103b011445e1060,0x2197e181606b6b15,0xdf411cb161443e12,0x440e141945614b60,0xb1443e101e1cb0e1,0x15614c60df4116b7,0x46f2e1442e143f16,0xd60df0e121020221,0xfe042133f242e020,0xa2f7e04d60df1408,78075237018505440,0x4f161541192f9140,0x1a2f10011b5f1e1d,0x4e1001b7f153f100,0x5610f1f01100cb16,0x1000e1541184f914,0x5d40e37b3441101e,0x27b0e37b31004434,0xdf44344343e60df3,0xb0e49415e4004e60,0x7cb1cb1cb1149542,0x5cb60112203031e2,0x60062206032cb410,0x336336633cb34004,0x20c10e3003cb3956,0x10881456103b07e1,0xdf650f227e1cb154,0xc1143f26f16ff60,0x111ecb1cb1cb0110,0xd4f041f07c97f50f,0x7f0615cb63ff60df,0x443f600611f60dfc,0xc7c1512211400285,0xd7f163f55a4f5bc8,0xb4f91e12d75e153f,0xf177e1c7f1615611,0xc05f595bb422166,0xcb10c66fd0f59af5,0xc605fcaf90fd0fcb,0x6f9c4f936f5687f0,0xb7f00cbcb0ccb664,0x564e10151122110c,0xe1000e160e1baf91,0x37b117b225e10c1,0x2060063004066030,0x3e10e27b1e277b01,0x56145c411cb16144,0x1e130e1440e14194,0x15b7156061010010,0x302620e02015162e,0x1060600306010102,0x312e60e062056060,0x6603003270df1131,0x5332335116006440,0x9144914494114332,0x14494904040401e4,0x3e04040404491449,0x1f92e10011e05644,0x51f9151f4151f005,0x80080010119151f4,0x6f98080e7f804040,0xf7f49141470df007,0xe8409090404191,0x401e49144914491e,0x9144914494904040,0xdf5b96e040404044,0x22191460df191570,0x2076f92003060303,0x939300622059600e,0x1400131313137676,0x4044670df4670df,0x431e4040daf42044,0x92e100141430e400,0xf91eaf41eaf00eaf,0x800101191eaf4ea,0x806d1df80404080,0x9141870df0008f98,0xe09090404191faf4,0x1570df3021010011,0x191570df2e15b3c,0x30301010230231e,0x22008f2030103020,0xdf14131393930e0,0x404044970df23497,0x431e404018f4201e,0x610010e41430e400,0x2e15b51560610151,72673484530332166,0x603112e620656001,0x4300432e0601060,0x4a70dfa70df35440,0xe01440bf0e43430e,0x28f0e453e42b1e40,0x15f0bf440e0bf38f,0x300c70df0e300414,0x5b3563365e300113,0xc8fc113300215f23,0x6051fc14efc1fc1f,0xd117c080828f2e80,0xf1bf3e085486006d,0x48f048f13d158f48,0x1fc1fc1800fc11e0,0xfc00fcfc1fc11fc1,0x8108084fcfc1fc41,0x8f48040800800810,0x48f86f11fd1df03,0x1df3c1e00e8448f0,0x442bf14148f001e,0x5f8080df3d0e804,0xe8e7f98568868c8,0xd3db20df2e3d8656,0x1b20df68f0e08113,0x180df0e19b0e1001,0x6f91e156113b71e1,0xdf1bf11561156117,0x15f2e196f78e11e1,0x950e0178f00168f,0x595bb280df2b88f0,0x50380df9b412bf5,0x58f55f7f50c90f7c,0xf7117327378f98f0,0x7373310e0320480d,0x221200200210210,0x1480df1021022022,92339122308247841,85904983449535233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[y0R,yv,y1,y3,y2,y4,y5],[yv,y1,y0,y2,y0g,y4,y5],[yv,y1,yz,y3,y2,y4,y5],[y1,y7,y0,y2,yU,y5,y6],[yg,y1,y7,y0,y3,yU,y5],[y5j,y1,y7,y0,y3,y2,y5],[ya,y7,y0,y3,y2,y5],[y1,y7,y0,y3,y2,y5,y06],[yj,y1,y7,y0,y2,y5,y6],[yg,yj,y1,y7,y0,y3,y5],[yj,ya,y0,y3,y2,y5],[ya,y0,y3,y2,y5],[yj,y1,y0,y3,y2,y5,y06],[yj,y1,y0,y0B,y3,y2,y5],[yj,y1,y0k,y0,y3,y2,y5],[yc,yj,y1,y0,y3,y2,y5],[yj,y1,y0,y3,y2,y5,y6],[yj,y1,y0,y2,y5,y6],[yA,yj,y1,y0,y2,y5],[y0j,yj,y1,y0,y3,y2,y5],[yj,y1,y0,y3,y07,y2,y5],[yj,y1,y0,y3,y5,yw],[yg,yj,y1,y0,y3,y2,y5],[yg,yj,y1,y0,y3,y5],[y1,y7,y0,y5k,y2,y5],[y1,y7,y0,y0n,y2,y5],[y0w,y1,y7,y0,y3,y2,y5],[y1,y7,y0,y3,yH,y2,y5],[yc,y1,y7,y0,y2,y5,y6],[y1p,y1,y0,y3,y2,y5],[y1,yY,y7,y3,y2,y5],[y1,y7,yf,y3,y2,y5],[y1,y7,y0,y3,yd,y2,y5],[y1,y7,yf,y0,y2,y5,y6],[y1,y7,yf,y2,y5,y6],[y0e,y1,y7,y2,y5,y6],[y1,y7,y0,y2,y5,y6,yw],[yg,y1,y7,y0,y2,y5,y6],[y1,y7,y0,yd,y2,y5,y6],[yu,y1,y7,y0,y2,y5,y6],[yA,yg,y1,y7,y0,y2,y5],[y1,y7,y0,y17,y3,y2,y5],[y0R,y1,y7,y0,y3,y2,y5],[y1,y7,y0,y2,y0g,y5],[y2H,y1,y0,y3,y2,y5],[y1,y7,yz,y0,y3,y2,y5],[y1,y0,y5l,y3,y2,y5],[y1,y0S,y7,y3,y2,y5],[y1,y7,y0,y1I,y2,y5],[y1,y0,y0n,y8,y2,y5],[y0w,y1,y0,y3,y8,y2,y5],[yq,y1,y0k,y0,y3,y2,y5],[y1,yf,y2,y4,y5,yX,y6],[y1,y0,y8,y2,y5,yX,y6],[yg,y1,y0,y2,y4,yX,y6],[y1,y0,y19,y2,y4,y5,y6],[y1a,y1,y0,y2,y4,y5,y6],[y1,y0,yd,y2,y4,y5,yX,y6],[y2I,y1,y0,y3,y2,y5],[y1,yz,y3,y2,y4,y5,yX],[yg,y1a,y1,y0,y3,y4,y5],[yc,y1,yf,y3,y2,y4,y5],[yc,y1,yz,y3,y2,y4,y5],[y0h,y1,y0,y3,y0C,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 202) (nx := stop_x_6) (decHints stop_P 2552 [0x353e432e43e04344,0x10e41430e4580df2,0x4410e4680df1442b,0xe45c0e4a8f3d4456,0xe14150e4daf0e450,0x8e300412e4311e40,0xdf23880df0e3ab9,0xe133288f121e0388,0xe010e0141000e100,0x400e401053e02c1,0x61e4980df30e0605,0x41431e44b2e43414,0xe030e030041439e0,0x5e04b2e01b041040,0x43bf9e1df431b4b6,0x1b0e01b0e01b9e0,0x40e0a6f02fe01b0e,0x40500491405431d,0x4343e04bf49e041e,0xa6f2c002c11e0461,0x6054004bf40064e0,0xe02c42c2c100550,0x50e0505040410055,0x5434b34454300440,0x4434436e430e4344,0xb00fe04b004e4343,0x5e0b8f0e05bf0e01,0x8fc8f435b1d4b1b3,0x1d40e06bf02fe04d,0xdf003f1df47bf35b,0xb1b08af5f1df04f1,0x7f1df6f1df20f1d4,0xf01d01d1e09bf8bf,0x1d01d00abf0af1d,0xf8fdbfe8f0cbfbbf,0x5bf34f0e01debf1d,0x34f34f4040e050e0,0x3e0b6f46e0434f14,0x4543241409f4344,0x60e040e0b8f7af2e,0x7af7af47af140040,0x502df043e0cc42e0,0x40e01b34421441e0,0xb0e0c6f434400fbf,0xfb140064e0af1dff,0x441e0d6f04004234,0x104045e019f34421,0x42e0441431e04424,0xc80df2e0421448d3,0x9d30230032e0abf,0xc0e044241040e040,0x2c0514e064e0bbf2,0xcf54e01512c2c52,0x13524042e02013e0,0x6bf2c02c12c0e013,0xe53b0e07d0cbf2c,0x2df050fbf40b6f40,0xc412c112c11001b0,0xad11512c42c2c12,0x39f29f04040a2f1,0x2cf1cf59f1449f05,0xe02c05fe01513cf4,0x5e025e0e8fd80df4,0x4fbfb41e2d80df2,0x4141e0469f0e247e,0x34421442c041e0fb,0x60e0dbffb2e04cf,0x2e40040e0fb42fb0,0xe464404044f8ffb,0xf420440404234fb1,0x1444b31e4040512d,0x422e45b5b45b11e4,0x4121214412521e42,0x2421211e80df1491,0xf244214214244244,0x33024b2211242259,0x44032030034b1130,0x3224e3ebf4b0e311,0x221421cf32234343,0xb34b4b34531b3441,0x53612df3448d34b4,0x47bf4b44b4b41e23,0x3c6f4409f442452e,0x34344b4b42552344,0xe050469f22cf53e4,0x5e04554fb3cfb5b9,0x5645540e050afe05,0x161510011f80df00,0x56060685045142e,0x15060530404d6f01,0xe056461130404010,0x6090df11343140,0x3311044066030036,0x19f3440e3235b300,0x1443411425323323,0x430400e4234190df,0x1e40405460440404,0x41490e41440e0443,0x5461e041490e4004,0x4411f004544944,0x9e02ee054e041454,0xe0502fe045141e1,0x1015b00561e14214,0x20e02615161e106,0x1e01316001106101,0x6060100606201026,0x6a0f005613166205,0x322306603a0f80f3,0x650051e060066556,0x656006060cf0605,0x60680560e0561e38,0x5f1325f363266505,0x3365360606332312,0x6116410536033030,0xfa0f53240046625,0xf580f88a0f1a0f1a,0x660029f5850606a0,0xf1e054712df11a1f,0x506606556853f8c5,0xa0f6a0f0e5600118,0xf80fa0f80fa0f80f,0x6656a0f0e5680fa0,0x39f565567d565565,0xf79f812df56653e6,0x6556585655699f89,72344939814806885,0x565854040101058,0xdf51542e1490df0,0x449f010561615449,99453374728003648,0x5559f1441175e10e,77987659426891030,0x1515224415414101,0x96006590df11960,0xdf556101144a9f0,0x2cf1cf445bb59559,0xf522554114551155,0x25f25f125f125f25,0xf655606060c525f5,0xb7fd5f0b9f0a1f3c,0x1661551140546655,0x15610022df03e122,0x173e15140540e100,0xe150e1e6f52e1516,0xb952662260602260,0x420026006690df9f,0x4422759690df5224,0x13790df3422469f2,0x34430606331790df,0x31044066003034cf,0xe400441434425660,0xe434004400306400,0xdf4456412e43430,0x51416152e1441189,0x6512df414565c544,0x454645341412e464,0x406564431416131e,0x19e02ce0990df2e0,0xe05cf02fe049141e,0x1a90df135b342140,0x3612df3440e30606,0x3230120300406603,0x5e052e0112a9f323,0xbe0209fe045141e1,0x5614414522140e05,0x445142e161215b44,0xe414146434024042,0x131e424142646462,0x4456431442656461,0x5142e1612144115b,0xe424142646462744,0x461122e414146421,0x16151e1421440656,0x15162e1b90df5156,0x162e135f31561613,0x312650e61131e613,0xdf1131312e6f1f5,0xe603606603003c9,0x21e3235b32633110,0xdf36116335d33253,0xdf11e30661e3d90,0x3203335f230331d9,0x5112503203300311,0xdf8080df95e90df,0x66004545fb1f8808,0x8322df95e90df500,0x660e085865565511,0xe19b1e1180df3e10,0x115165500151e162,0x150015153e16cf17,0x6b19115544192e16,0xe195e1280df1e100,0x110e0107e190e194,0x3b010561001322df,0x7cf91e161dc49141,76562363242647553,0x14116b6b1456103b,0x8cf97e1002e1dc16,0xb1f9b380df00771,0xcf959cf00dc0452f,0x30df711770c58cf7,0x2211e02202200224,0x151e1021010011e7,0x2200e2010211e019,0x210e206cf2020100,0x20a0df0024227b91,0x11e0443322330e29,0xdf3292279441e21,0x66334664460e01a,0x3553300343343350,0x439233443430301e,0x32a0df2e39903343,0x6e4941822df434]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[y1,y0,y2,y0C,y4,y5,y6],[yg,y1,y0,y3,y0C,y4,y5],[yc,y1,y0Q,y3,y2,y4,y5],[y1b,y1,y0,y3,yH,y4,y5],[yc,y1,y0,y2,y16,y4,y5],[yc,y1,y0,y3,yH,y4,yw],[y1,y0,y3,yH,y2,y16,y4,y5],[y1,y0,yH,y2,y16,y4,y5],[y5m,y1,y0,yH,y2,y4,y5],[y1,y0,y3,yH,y2,y4,y5,y6],[y1,y0,yH,y2,y4,y5,y6],[yA,y1,y0,yH,y2,y4,y5],[y1,y0,y3,y8,yH,y2,y5],[y1,y0,y3,yH,y4,y5,yw],[y2O,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y5n,y4,y5],[yc,y1,yY,y3,y2,y4,y5],[yc,y1,yf,y0,y2,y4,y5,y6],[yc,y1,yf,y2,y4,y5,y6],[yc,y0e,y1,y2,y4,y5,y6],[yc,y1,y0,y8,y2,y5,y6],[yc,y1,y0,y2,y4,y6,yw],[yc,y1,y0,yd,y2,y4,y5,y6],[yc,yu,y1,y0,y2,y4,y5,y6],[yc,yA,y1,y0,y8,y2,y5],[yc,yq,y1,y0,y3,y2,y5],[yc,y5o,y1,y0,y3,y2,y4],[y1,y0,y2P,y8,y2,y5],[y1,y0,y3,y2,y5p,y5],[y1,y5q,yY,y3,y2,y5],[y2O,y1,yY,y3,y2,y4,y5],[y1,yY,y3,y8,y2,y5],[yg,y1,yY,y3,y2,y4,y5],[y12,y1,y3,y8,y2,y5],[yg,y12,y1,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y5r],[yS,y1,y0,y3,y2,y4,y5],[y1,yf,y0,y3,y8,y2,y5],[yq,y1,y0,y3,y2,y5,y6],[y1,y0,y3,y8,yd,y2,y5],[y1,y0,y3,y8,yd,y5],[yu,y1,y0,y3,y8,y5],[y1,y0,y3,yd,y4,y5,yw],[y1,yz,y0,y3,y2,y4,y5,y6],[yg,yu,y1,y0,y3,y4,y5],[y02,y1,y0,y3,y2,y4,y5],[y1,yN,yf,y0,y2,y4,y5,y6],[y1,yf,y0,y2,y0N,y4,y5,y6],[y1,y0,y2,y0N,y4,y5,y6],[y18,y1,yf,y0,y2,y4,y5,y6],[yS,y1,yf,y0,y2,y4,y5,y6],[yS,y1,y0,y2,y4,y5,y6],[y1,yf,y0,y2,y4,y5,y5s,y6],[y1,yf,y0,y8,y2,y5,y6],[y1,yf,y0,y2,y4,y5,y6,yw],[yg,y1,yf,y0,y2,y4,y5,y6],[yu,y1,yf,y0,y2,y4,y5],[y1,y0,y2,y5t,y4,y5,y6],[y1,y2J,y0,y2,y4,y5,y6],[y0e,y1,y0,y8,y2,y5,y6],[yg,y0e,y1,y0,y2,y4,y5,y6],[y1,y0,y8,y2,y2Q,y5,y6],[yq,y1,y0,y8,y2,y5,y6],[yq,y1,y0,y2,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 202) (nx := stop_x_6) (decHints stop_P 2045 [0x51e41414411440e1,0x4052e41410e4040,0xf324460dc440443b,0xb38e494143443a0d,0x3911411423410102,0xf311332901143303,0x334822df43434a0d,0x341430e41436e494,0x1434e4343454e464,0x1e432e49431e4044,0xa0df142042443422,0x4e45a0df5a0df345,0xe418f4e402431e43,0xf0e4245422e41430,0xa0df2346a0df6a0d,0xe400432e4040446,0x60430e4343440e0,0xacf4acf142004024,0xcf3e40404acf440e,0x61e4081e4004944b,0x6021e414c9f22405,0xd9ffb44224404054,0x4044d9f4d9f2d9f4,0x440e00e400422e40,0x9a0df135b30e4242,0x536033030633231,0x34406362c9f23623,0xf491320e1022361e,0x11334422ce42aa0d,0x64003066066ba0df,0x13325662e3511600,0x400e420e4549141,0x302e4054601e404,0xf113400440044142,0x306606412143ca0d,0x4330335006006311,0x840460113325411,0xea0df94458da0df5,0x6645866bcf946554,0x4ccf21f95ea0df54,0xcf559fa0df50e459,0x641e00e49494455d,0x4554404044d22df4,0xb0df11900414594,0x1211c9f1196770e6,0x1fecf5950b0df556,0x11554455611615fc,0x1255144115112255,0xe1001195e181401,0x1f99484008114419,0x21948409548f2f42,0x5dcf31f0454fcf41,0x62b0df94d9066021,0x50e266001e26770e,0x60061e2592b0df5,0x33b0df112e322550,0xb0df300311303203,0xcf2001e320e30333,0x41430e410e4112e,0x30e4344b0df0040e,0x15b5156061010014,0x10220261e015162e,0x601060600206010,77144922905780310,0x61771561e1061010,0x2202601011e0151,0x6060606010022026,0xe612160e01266205,0x62e16122e15b5152,0xe6231122e6273151,0xe611313162e16131,0xb0df113131662650,0x1600630130660665,0x3e1332561162e351,0x15162e1771561612,0x13162e1231261613,0x27362650e61131e6,0x136b0df1131312e6,0x35116000e6066030,0x101061163325110e,0x1010260220200200,0x2e17715606106020,0x560601060601516,0x902201212e60e062,0x64406607b0df11,0x1140e25752232116,0xe31e21918b0df754,0x322606025110600,0x6dd110e3060603,0x3060063300366303,0x322e3dd232300332,0x3231f6f10e32dd11,0x6336016563066f6f,0x3563166100263113,0x1f70025110e32336,0x2737377202772666,0x21215161f61f5151,0x2202021120303221,0x22131032df53525,0x301e322319b13730,0x1216361053603e30,0xe6330636256bb0df,0x2662322363261020,0x55639b9b369b7756,0x36032df335626636,0x256365650e63261e,0x673665650e6bb0df,0xe21266e16352e603,0x15616121e1612171,0x1261261221516177,0x2e62653e61216122,0x2515330e2cb0df75,0x3326520e6446116,0xdf96623201602066,0x1e2110e6560e2db0,0x341f113251e27544,0x46006300606403,0x133241f112e341f4,0x812df72f132df1cb,0x79f85f5fdd1132df,0x4e10105de101bc51,0x91413b010561105f,0x585bc8b7c2206180,0x286189f232df163f,0x9f54f232df72f815,0x5006dd11dd332df9,0xdf90e2060067c72f,0xdd8886f611054432,0xfd7f44f3eddc20df,0xfccf45feb0df712d,0x23d113deb0df532d,0xf1f6f0065950e052,0x5f6f5f10dff6f1f6,0xdf11d1f6770e6f6f,0x32df5650e1256532,0xc516615568f82f66,0x2122732df5110e5b,0x8932df95832df018,0x981898910012bc51,4794427485583697,0x32df0e155e1082e1,0xe6f50e103f112113,0xe1732df51dcf0e1,72304986001388255,0x5611cb11001e151,0xcb46c91154113b01,0x561001008e100161,99497320090152976,6950138138267152,0x2e15611b32df75e1,0xe152e1564e151615,0x9c32df0e0150060,0x3e167e15115bb09,0x151516151e13b170,0x5f116661f1170016,0x5677d32df576711b,0x156561f517155667,0x275757575751e761,0xe561f61f1161f72,0xe32df73b7117db5f,0xf757042df57f32df,0xf61f161f55e1142d,0xe100f115161f161,0x51632df1ecf1596f,0xdf342df1242df151,0xe2542df151442]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[y1,y0,y8,y2,y5,y6,yw],[yg,y1,y0,y8,y2,y5,y6],[y1,y0,y8,yd,y2,y5,y6],[y1,y0,y8,yd,y5,y6],[yu,y1,y0,y8,y2,y5,y6],[yu,y1,y0,y8,y5,y6],[y1,y0Q,y0,y2,y4,y5,y6],[yg,y1,y0,y2,y4,y6,yw],[y1,y0,yd,y2,y4,y5,y6,yw],[y1,y0,yd,y4,y5,y6,yw],[yu,y1,y0,y4,y5,y6,yw],[y1,y0,y2,y2R,y5,y6,yw],[yg,y1,y0,y2S,y2,y4,y5,y6],[yg,y1,yz,y0,y2,y4,y5,y6],[y1,yz,y0,y2,y4,y5,y6],[yg,y1,y0,yd,y2,y4,y5,y6],[yg,y1,y0,yd,y4,y5,y6],[yg,yu,y1,y0,y2,y4,y5,y6],[yg,yu,y1,y0,y4,y5,y6],[y1,yN,y0,yd,y2,y4,y5,y6],[y1,y0,yd,y2,y15,y4,y5,y6],[y02,y1,y0,yd,y2,y4,y5,y6],[y02,y1,y0,y2,y4,y5,y6],[y1F,y1,y0,yd,y2,y4,y5,y6],[y1,y0,yd,y2,y4,y5,y5u,y6],[yu,y1,y0,yd,y2,y4,y5],[y1,y2K,y0,y2,y4,y5,y6],[yu,y1,y0,y5v,y2,y5,y6],[yu,y1,y0,y2,y4,y5,y5w,y6],[yA,yq,y1,y0,y2,y5],[yA,yg,y1,y0,y8,y2,y5],[yA,yg,y1,yz,y0,y2,y4,y5],[yA,y1,yz,y0,y2,y4,y5],[y5x,y1,y0,y3,y2,y4,y5],[y1,y1G,y0,y3,y8,y2,y5],[y5y,y1,y0,y3,y2,y4,y5],[y1,y0,y17,y3,y8,y2,y5],[yq,y0j,y1,y0,y3,y2,y5],[y5z,y1,y0,y3,y8,y2,y5],[y1,y0,y3,y8,y2,y5,y0x],[yq,y1,y0,y3,y2,y5,y0x],[yq,y1,y0,y3,y2,y2L,y5],[yq,y1,y0,y3,y07,y2,y5],[yg,yq,y1,y0,y3,y2,y5],[y1,y0,y5A,y8,y2,y5],[y0R,y1,y0,y3,y8,y2,y5],[y1,y0,y8,y2,y0g,y5],[y1,yz,y0,y3,y8,y2,y5],[y1,y2T,y3,y8,y2,y5],[y1,y0S,y3,y8,y2,y5],[y1,y0,y1I,y8,y2,y5],[y1,yz,y0,y3,y2U,y2,y4,y5],[y1,yz,y0,y3,y5B,y2,y4,y5],[y1,y5C,y0S,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 202) (nx := stop_x_6) (decHints stop_P 1619 [0x610c0df10e717de1,0x19611515220e1511,0x76642df1191c0df1,0x1c0df55612110e67,0x677bb511242df595,0x19b19b9b52255611,0xd1f342df59b51e9b,0x66f74f13f1742df1,0x50e6770c5767678f,0x55f5166165560e12,0xe9b69b0e561e9b22,0xe56566569b0e561,0xa42df942df6442df,0x656556c42dfb42df,0x656653e655655656,0xf76e1556555f5655,0x7de1516150e12c0d,0x12261155f5115161,0x5f5615152c0df75e,0x613c0df71561e155,0x156161513c0df515,0x32df515161542df7,0x104be1226e615617,0x618091417d01056,0x42df0e1932df92e1,0x5151277151e1221d,0xdf5621192e197e1,0xdf51120c511954c,0x4c0df59cb0df95cb,0x661142459d42df95,0x1611695229655655,0x7be150e145141141,0xfe160e1522115167,0x23b10e70e1511602,0xbb51b2f096115152,0xb2f1b2f919199011,0x60065104991eb2f1,0xf01680116b6b94f4,0x9915c0dfa9f88f81,0x2df115c0df642df1,0x9dc146022f42dfe4,0x97c0df5596c0df51,0x460e5e42df98c0df,0x956c0df596655966,0xc0df4594596c0df5,0xdf5115bb1260e57,0xdf966257c0df119c,0x5121166f42df9db0,0x7c0df414159c0df6,0x19c0df595db0df55,0x2df13d0225a32df1,0x52df942df162f05,0x5a42df0c541f64f0,0x152df62f520c600c,0x1f1141fb42df123f,0x24600651067c62f4,0xfcb60154252df800,0xdfb9f98f57f1e41,0xac0df742dfcbcbac,0xc8b7c380df9b2211,0xdf152df058f5dc50,0x5511265951405c42,0x5f712115ae1dc1e1,0x5610ce17c0df0e15,0xe1607c480417d010,0xb76e1220e18bfcf3,0x15169e1516150e13,0x15bc0df2260e150e,0x220220225115dc40,0xe73b0e2022e02020,0x70e20e0272cc0df2,0xdfcc0df52e20021e,0xe202022020225cc0,0xf94d952662260601,0x220e60762002dc0d,0x9062267727225975,0xfb7bb2f0e2606022,0x62004291e7bfb7b,0x4141e292e2022060,0x340044564040043d,0x43d23440e00e4004,0xdf31ec0df13434e,0x31136336066066ec,0x30025661e30e6300,0x630040660337b11,0xe327b2e37b012060,0x330303731fc0df10,0xe63100e60360660,0xd0df77373663325,0x30d0df115772066,0xdf50031133b2530,0x460df1132050220d,0x3113633606606003,0x1330025001e37300,0x30e751911d0df751,0x6077d32df570600e,0x327260560e757760,0x377571d0df733130,0x1d0df11d0df57537,0xfe32df70300e3771,0x331303707077f32d,0x35357741e62d0df7,0x303037712d0df157,0xf577270352df5703,0xdf0e3031377042d,0xd0df13340e30663d,0x452df32033030313,0x1320e13325233230,0x30034d0df111e30,0x3e34d0df31133032,0x3c3c5b21132242df,0x61e760e75676675b,0x1e760e7567667655,0x650e6776772e6556,0xdf1136772e60e762,0x10363060660665d0,0x425661e35b363013,0x16d0df71563e1334,0xdf3156151616152e,0x53131616132e1452,0x613165161535e65c,0x5b317d0df1312656,0x2631066306066033,0x1e32642df321e301,0x71560610210020e1,0x220261e015162e17,0x606002202601010,0x12e60e0620560601,0x2e17715616122e12,0x2e12312616131516,0x2650e61131e61316,0x16122e1312e62736,0x161215162e177156,0x21e612162e122126,0xe627262650e62112,0x6063232600261212,0x2e1612144115b445,0x4142646462744514,0x132e414146431e42,73754292348001]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 310 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[y1,y0,y3,y2q,y2,y4,y5],[y5D,y1,y0,y3,y2,y4,y5],[y5E,y1,y0,y3,y2,y4,y5],[y1,y0,y3,yL,y8,y2,y5],[yg,y1,y0,y3,yL,y2,y4,y5],[yJ,y1,y0,y3,y8,y2,y5],[yg,yJ,y1,y0,y3,y2,y4,y5],[yb,y1,y9,y3,y2,y4,y5],[y1,y03,y9,y0,y3,y2,y5],[y1,y03,y0,y3,y2,y5],[y1,y5F,y9,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y2M],[y0h,y1,y9,y0,y3,y2,y4,y5],[y0h,y1,y0,y3,y2,y4,y5],[y1,y9,y3,y2,yR,y4,y5],[y1,y9,y7,y0,y3,y2,y5],[y1,y9,y0k,y0,y3,y2,y4,y5],[y1,y9,y3,y2,y4,y5,yX],[yc,y1,y9,y0,y3,y2,y4,y5],[yc,y1,y9,y3,y2,y4,y5],[y1,y9,y0,y3,y2,y4,y5,y6],[y1,y9,y0,y2,y4,y5,y6],[yA,y1,y9,y0,y2,y4,y5],[y0j,y1,y9,y0,y3,y2,y4,y5],[y1,y9,y0,y3,y8,y2,y5],[y1,y9,y0,y3,y07,y2,y4,y5],[yg,y1,y9,y0,y3,y2,y4,y5],[y1,y0,y2,yR,y4,y5,y6],[y1,y0,y3,y8,y2,yR,y5],[y1,y0,y3,y07,y2,yR,y4,y5],[yg,y1,y0,y3,y2,yR,y4,y5],[y0M,y1,y0,y3,y2,y4,y5],[yb,y1,y0,y3,y2,y05,y5],[yb,y1,y0,y3,y2,y4,y5,yp],[y1,y0,y3,y2,y4,y5,yp],[y1b,y1,y0,y3,y2,y4,y5],[yb,y1,y0,y3,y2,y0O,y4,y5],[yb,y1,y7,y0,y3,y2,y5],[yb,y1,y0k,y0,y3,y2,y4,y5],[yc,yb,y1,y0,y3,y2,y4,y5],[yb,y1,y0,y3,y2,y4,y5,y6],[yb,y1,y0,y2,y4,y5,y6],[yA,yb,y1,y0,y2,y4,y5],[yb,y0j,y1,y0,y3,y2,y4,y5],[yb,y1,y0,y3,y8,y2,y5],[yb,y1,y0,y3,y07,y2,y4,y5],[yg,yb,y1,y0,y3,y2,y4,y5],[y1,y0,y1H,y2,y4,y5],[y1,y0,y3,y2,y4,y5,yO],[y1,y0,y3,y2,y4,yO],[y1,y0,y1E,y3,y2,y4],[yc,yv,y1,y3,y2,y4,y5],[yv,y1,y0,y2,y4,y5,y6],[yv,y1,y0,y3,y8,y2,y5],[yv,y1,y0,y3,y07,y2,y4,y5],[yg,yv,y1,y0,y3,y2,y4,y5],[y1,y7,y0,y3,y1o,y2,y5],[y1,y7,y0,y3,y2,yU,y5],[yj,y1,y7,y0,y3,y2,y5],[yj,y1,y0,y3,y2,y5],[y1,y7,y0,y3,y2,y5,y5G],[y5H,y1,y7,y0,y3,y2,y5],[y1,y7,y0k,y0,y3,y2,y5],[yc,y1,y7,y0,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 310) (nx := stop_x_7) (decHints stop_P 5611 [0x212102f102101001,0x9d0df58b112114b1,0x2019d0df1515b00,72075195082478094,0x210e0303020020e,0xb22e0230210230,0xb020e01b5230e022,9888643348247059,0xb121050521315312,9321668441739796,0x3b020212e02122,95175913210230562,0x130df11211021010,9025553016291511,0x2020020e0100102,0x200b22e022021002,0x70721215212001e,0x41e084544b5540b5,0x4ab5005565480505,0x80e0541e054540e2,0x568b220b0660800,0x500805458b5460b0,0x400408005002020,0x4500b5562e06060e,0x452246bd0df00565,0xdf10610100104042,0x5b71569b12020cd0,0x20202022015162e1,9112821361148514,0x6205606010606022,0x21206d726201b526,0xe020562056202120,0x2dd0df1191212e60,0x3002ab230660200,0xdf1160064450f290,0x2e23235b54b22dd0,0x32383f5232232533,0x5641140e25252bb,0x6205622022020562,0x6205620262026207,0xf775606603003205,0x20655632236fd0d,0x603030230262202,0x6062026062056003,0x5636322e60e06205,0xdf38b3563003003,0xe60036563030030e,0xe320e32323236000,0x33251e321e352326,0x822112f0e1216336,0x1231231221221221,0x2e12121e1221d0f2,0x3131ed1ed1731ed7,0x1313131231232211,0x230e200f0e233231,0xdf3373713131231,0x213e0df115b3c13e,0x212113e0df11b121,0x3e0df13e0df2e121,0x3238d25b33b25b31,0x2213c33c39d25b32,0x3215322121232123,0x12122121312321ad,0xf223113160f32132,0xb51e1b513130e210,0x51b221b25521b221,0xb25521c1b1b51b1b,0xf255e21e520f1b1,0xf25532f2f0f53e2e,0x2b23322312b13270,0x81f230d2f33ab0e3,0x311300301f332033,0xdf434563442660e,0x433423241322165e,0x12123e13322b3233,0x2b15b3c16e0df92e,0x4b121216e0df1191,0x21221221222e1212,0x4e21120121012112,0x211e2012101e291f,0x2101212112212212,0xb20221011b2521e9,0x5337e0df1132ab23,0x311f33032042f33,0x37e0df2332231130,0xdf0e3ad1e32321e,0x23e323221221338e,0xbaafab311332a1f3,0xdbab37e0dfab4b34,0x3534cab302535903,0x299232230e253030,0xe0df337e0df93223,0x2e32323aaf992b97,0x3232338e0df33b1f,0x21f252f929332322,0x2233ae0df33e2f39,0x1102101e13939223,0x120012f1b40df112,0x107f107f170007f7,0x23ce0df2211e0310,9060044852367872,0x23221220c1f23e02,0x302002013131200,0xde0df107070f2f32,0xb00de0df34b12121,0x2101200de0df115,0x31de0df1de0df1e1,0x221213b020e01b52,0x1f321532e0232100,72096205833437723,9253627348884768,72112514324759058,0x2231313220e5f203,0x3154332b2312b133,0xe066033241ab332,0x413221465d030563,0x203344f230b0f332,0x300301f3312133,0x322b032033033023,0xdf5b1e102103e13,0x2f112b12b15b00fe,0x1e02102120012f21,0x221212152120022,0x2022062f22e0201,0x2011212120022020,0x220e02005b02b210,0x14ab33b0f1132b0f,0x1430320335342132,0x22300300311f3412,0xe03200e3b0f32233,0x22143cc030e0f330,0x3383033023232413,0x220330f0df0e331f,0xdb0f31133272f20,0x5323a2a33b0fb0f3,0x232f5f33223d1f23,0xd232230e21e354f3,0x3b0fb0f32232b0f0,0x230d2b0d2b0db0f3,0xf0df3360f388323,0x3323223522322533,0x13f203f82f22f0df,0x2332f0df3364f32b,0x28b32f0df32b2232,0x12e8b18b1228b6b2,96305542725509515,0x692663b020562008,0x1e2156326123f8b3,0xe2022073f212173f,0xe203067f8b382f0,0x2b220208b23c2211,0x2213174f8b3222b2,0x6b1e9f10e08b071f,0xdf11e9f16b1e9f1,0x1f3c1e9f71f2e1e4,0x8b1e9f2b1e9f2b17,0xf3c8813b00f118b1,0x3b71f3c3b1f0f510,0x2fa1f91f152b513b,0xf158b5116f06f515,0xf3c8100f1c1f8187,0xf62f12b171f3c1e5,0x18b136f26f103f72,0xb171f3c192f3c33f,0x18b1a4f94f184f12,0xc71f3c71f3c2bb4f,0x220020200e23c8b3,9042392218870272,0x25f0df271f0e2002,0x3e2005f0df2e1f2e,0xf0df005f0df5f0df,0xe2e1f2be1f2be1f5,0xc020e032f5220e00,0x2002221f0e250e2e,0x3f2202020020e00e,0xf0df02b3e2002201,0x142125342b112b07,0xf32b02023c4f32b2,0x2b311371f22bba,0x2b22bfb222b00f9f,0x205620e0660221e,0xe202202249246f9f,0x9f0df10e202b02b0,0x2119f0df19b12121,0x15b719f0df312121,0x2119f0df19f0df2e,0x211b523212321232,0xf32153221213b723,0x23212321312321e2,0xf3213212122118d7,0x92f2231133223164,0x31313737325b30e2,0x61e32b12b1323322,0x4040ab3323154326,0x13221465c4345634,0x340d2f3323032324,0x323043f320323343,0x133113000e322b23,0x3ab33af0df113132,0xf330203353300321,0x23113000e3032042,0x321e3af0df322332,0x2133bb0e370f1e32,0x284f323e32322132,0x1193f110012110e3,0x6b1806b093f1193f,0x93f4193f0093f93f,0x105f105f493f93f1,0x808808081c1f81,0xf783b10808040408,0x4a2f141cf0df0046,0x802d580105f1d4f,0x53f48054503b3b8,0xf0404805850b7f85,72077247907942157,0xdf11771df0df3021,0x20df0df11211df0,0x1df0df1df0df9b12,0x20212210230231e0,0x301030200303220,0x22046f202020202,0x1322173731c2730e,0xdf142063f3205313,0x4ef0df3443234ef0,0xc7f4203e4340404,0xd7f4430e46443404,0x452e4143430e4004,0x3ff0df1132e45c0e,0x366f33440320300,0x3ff0df3223231130,0xf4340e32a2f3227e,0xe383f334114001d,0x4b4101df323233bb,0x541e084201df44b3,0x42324db300535400,0x30030e0541e0545,0xf00201df93223088,0xf2f31e049949201d,0xe040040800808030,0xf348053f82e03020,0x2432243301df0063,0x1df1211b1210404,0x32210e210e212214,0xe15221caf2213b72,0x731401df72e12121,0x3131401df1401df1,0x1312312322121211,0x2e7f0e2332311313,0x373713131231230e,0xf75e2d0f22bd26b2,0x221221caf722601d,0xbd1bd117bd57b27b,0x7f76f20300e33e21,0x71303110e202022f,0x296b26b22bd11070,0xb6bbd77bd96b22bd,0x6bbdbd6b6b96b6b7,0x2d0f2e24b6bbd94b,0x1df72daf9ce0df0e,0x208f926d1df7b260,0x72e202ab902dbfaf,0x5f238f28f18f9272,0x8f7590259021bf91,0x229227b2601df725,0x59797922db90257b,0x214b1210e2075907,0x2212201221701df1,0x723013b023212210,0x72e12121e1bd221b,0x131917b1731701df,0x1312312320e12113,0x286f0e2332311313,0x373713131231230e,0xb2442660e27b2fb2,0x15624801df426bd7,0x77b17b17b2217b24,0x2033220303244211,0x2bf7b1e201e1df7b,0xe170071122031322,0x21901df1214b120,9589618882129154,0x221daf2212e02122,0x100115b00901df35,0x1df1901df1e10210,4506012864676240,0x21e0212e030368f2,0x22096f2030100303,0xb332417b3fb31313,0x60e066033543231d,0xd1df7b3456305d03,0xe37b17b1354336,0x3312133203378f23,0xe300300300388f,0xa34213113327b032,0x3a01df113214ab33,0x398f341214303203,0x33a01df30d300300,0x30cc0330e0320b0f,0xdfa43308f934a3f3,0xa8f2001e30033a01,0x80122cb26b211332,0x3b02600802561562,0x21562218f9265620,0x29e1dfcb2261560e,0x21cb10ecb7cb1cb1,0x11203030e2002121,0x27b27b2202072722,0x707221313bfcb32,0xf16b16b1c01df10e,0x5188171f00f1c01d,0x65f5e7f73b10e3b7,0xf138f28ff7f76f51,0x5cba6f1a52bf7b86,0x1df3b5e15bf4bf51,0xb1c01df7b13b71c0,0xf11cb1cb1c01df7,0xb7196f3b97f81810,0x1cb1b8f1a8f17b13,0x1d8f17b13b71c8f7,0xb3f1df1cb17bf6bf,0xe273b73b73b73,0x2022e02020220022,0xe1f0e23b0e200200,0x220e00e2e01df0e2,0x2f01df72200ec020,0x72e200250e215f0e,0x221e7b7700e01df,0x22020202002021e,0xdf7b224107073e20,0x27b2fb2540e214f1,0x620f9f0260e06602,0xb117b54221bf9245,0x731133b27b30037,0xe20027b7b77b0070,0x1219b1210e207b00,0xe210e21221011df,0x2158f2212212d723,0x1011df312121e152,80485355462254967,0x1212112312313131,0x2231133223131322,0x31373732730e2c8f,0xf332660e37b3fb31,0x7b456345c4364466,0x43030337b17b1343,0x32305f1df3200e34,0x133113000e327b23,0x111df113d7f33132,0x113000e303203003,0x32320e3111df34b3,0x32539375f0e3bb2e,0x10e32d8f4e3111df,0x8b220b0550800821,0x8050b8b550b000b5,0x5080080020280e0,0x55800b52e0202008,0xf252311df006f1df,0x8808008050527f1d,0x9cd00cd951f22cd0,0xd451f4cd951f9cd4,0x1e04b4101df94b9c,0x8400840800800202,0xe02020e084005400,0x8488009bf8bf883,0x5488000baf1df580,0x22bbf420af00abf9,0x424ab9224c424ab9,0x40054000af4000af,0x22cd088080082e05,0xcd51fcd00cdcd51f,9044446586656031,0x2e02020080808008,0xaf00e8f5b880cbf8,0xaf00af2ab2dbf20,0xa055052b2b580080,0xa88055a00a52b22,0x5a5008008002022e,0xe020205005a22580,0xbf42611df00f8f51,0x34001af4341af38e,0x81e0400442324300,0xb0f838008008808,0x80a5840845080080,0xafcc31af221af308,0xa70df4a70dfcc001,0xb6f82e0302041af,0x432243cc0009f348,0x6b00b6b818004042,0x1880811df811df81,0x80803b3b805071f8,0x4809bf8bf84502d5,0xdf88500b50e80a58,0x1800b3f1502df402,0xb3fb3f1b3f11b3f1,0x3fb3f1b3f41b3f00,0x7f81808113d13d4b,0x80b6f48040800809,0xdf00c6f3c8080fbf,0x3d119f4d6f141a11,0x2e03d0a11df04041,0xaf2af21201b9b212,0x206f1df220202202,0x23202d723209c220,0xe8fabf0e202211b5,0xd11df1f8f50e20,0x5b71d11df3021012,0xd11df1211d11df11,0x2320e0201d11df1,0x3221202100cf7232,0x30103020009f320,0x1373730e0220c6f2,0xfe11df442bfb4413,0x40dc244561e4e11d,0xe4345440404c440,0x50e4bbf0e450e45c,0x11df234f11df1443,0xb02df440404434f,0x4029f4201e430e4,0xe41430e400431e4,0x13003ab335d33003,0x39f330e033021df1,0x4b33113003440320,0xe3121df021df33db,0xb2e36c2337f1df21,0xa533ab93383f0e3b,0x23e3233021df2323,0x14221df43432d6f3,0x2e01b1e057e05041,0x5be045541b221b4b,0x5b1e0511fe052e0,0x5240050e050e020e,0xb012111b19e01b04,0x26e041b144b2e01,0x1e049f16fe020f4e,0xf0e050459f321402,0xcf1b1e01b4b3e01c,0xe03cf0e0503fe02,0x21b35e04b2e01b05,0xb1bae041b4b431b2,0xfe01b0e01b021e01,0x4cf35b240e069f04,0xdf20f020f4b20f04,0xe03b0612df20f512,0x712df00e1b1e02d0,0x4b04b0020f812df0,0xb20f2220f20f020f,0xd21e04b20f4b20f4,0x89f079f068f209,0x9f5cf0e6f99f0202,0x45f35f022df2b9fa,0x5045541e1b9e0502,0x1fe053e055e052e0,0x22e05045548e051,0xdfde01b0e04b1e05,0x5b0e020e082e0322,0x45541e1b9e050500,0xe0502fe057e057e0,0x46321df005645540,0x300354321df54b55,0x54455432230660,0xf060561e0850e054,0x5560085400400479,0x32423548050546cf,0xe030350e051e07cf,0x4505606060e05450,0x34b4421df3243224,0x4541e054421df44b,0x24b1f30053540055,0x421df30e08cf423,0x3055030033421df0,0xf31e08cc04994322,0x33e0400489f030e0,0x2051e054803031f,0x2432244809cf503]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[y1,y7,y0,y3,y2,yh,y5],[y09,y1,y7,y0,y3,y2,y5],[y1,y7,y0,y3,y2,y5,y6],[y1,y7,y0,y2,y5,y6],[yA,y1,y7,y0,y2,y5],[y0j,y1,y7,y0,y3,y2,y5],[y1,y7,y0,y3,y07,y2,y5],[y1,y7,y0,y3,y2,y5,yw],[yg,y1,y7,y0,y3,y2,y5],[y1c,y1,y7,y0,y3,y2,y5],[y1,y0,y0n,y2,y4,y5],[y1,y0,y3,y2,y5I,y4,y5],[y0w,y1,y0,y3,y2,y4,y5],[y1,y0k,y0,y3,y8,y2,y5],[y1,y0k,y0,y3,y2,y4,yw],[y1,y0,y2,y4,y5,yX,y6],[y1,y0,y3,y8,y2,y5,yX],[yg,y1,y0,y3,y2,y4,y5,yX],[y1,y0,y3,y19,y2,y4,y5],[y1a,y1,y0,y3,y2,y4,y5],[yc,y1,y0,y3,y2N,y2,y4,y5],[y5J,yc,y1,y0,y3,y2,y4,y5],[y0h,yc,y1,y0,y3,y2,y4,y5],[yc,y1,y0,y3,y2,y0C,y4,y5],[y1,y0,y3,y2,y0C,y4,y5],[y1b,yc,y1,y0,y3,y2,y4,y5],[yc,y1,y0,y3,yH,y2,y4,y5],[y1,y0,y3,yH,y2,y4,y5],[yc,y1,y0,y3,y2,yh,y4,y5],[yc,y09,y1,y0,y3,y2,y4,y5],[yc,y1,y0,y3,y2,y4,y5,y6],[yc,y1,y0,y2,y4,y5,y6],[yc,yA,y1,y0,y2,y4,y5],[yc,y1,y0,y3,y8,y2,y5],[yc,y1,y0,y3,y2,y4,y5,yw],[yc,y1,y0,y3,y2,y4,yw],[yc,yg,y1,y0,y3,y2,y4,y5],[yc,y1c,y1,y0,y3,y2,y4],[y1,y0,y2P,y2,y4,y5],[y1,y0,y3,y2,y5K,y4,y5],[y1,y5L,y0,y3,y2,y4,y5],[y2V,y1,y0,y3,y8,y2,y5],[y1,yY,y0,y3,y2,y4,y5],[y1,yY,y3,y2,y4,y5],[y12,y1,y3,y2,y4,y5],[y1,y0,y3,y8,y2,yh,y5],[yg,y1,y0,y3,y2,yh,y4,y5],[y5M,y1,y0,y3,y2,y4,y5],[y1,y5N,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y5O],[y09,y1,y0,y3,y8,y2,y5],[yg,y09,y1,y0,y3,y2,y4,y5],[y1,yf,y0,y3,y2,y4,y5],[y1,y0,y3,y8,y2,y5,y6],[y1,y0,y3,y2,y4,y5,y6,yw],[yg,y1,y0,y3,y2,y4,y5,y6],[y1,y0,y3,yd,y2,y4,y5],[yu,y1,y0,y3,y2,y4,y5],[y1,yf,y0,y2,y4,y5,y6],[y0e,y1,y0,y2,y4,y5,y6],[y1,y0,y8,y2,y5,y6],[y1,y0,y2,y4,y5,y6,yw],[yg,y1,y0,y2,y4,y5,y6],[y1,y0,yd,y2,y4,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 310) (nx := stop_x_7) (decHints stop_P 6034 [0x10610100115b0056,0x164b12121521df2e,0x562010261e027015,0x6822df20021001b2,0x2210101020020060,0xe020682002100bcf,0x620560226260020,0x562156215612160e,0x26261e056225622,0x5626560e0226231e,0x30036621df005626,0x270655632230660,0x32e06062060261e,0x560200260e030603,0x86c0f00566326620,0x22c0f80565680800,0x521df56c0f0e562c,0x5050508504b55656,0x56060699f0605650,0x280505080e05600,0x5600c9f585050602,0x500568056808500,0xccf5652655656850,0xf2cc0f50e0225626,0xc0f2c88c0f5c0fc0,0xc0f2cc0f52cc0f2c,0x50e3b2c55c0f5c0f,0x5e5e6f69f549ff0f,0xcf59cf85896f8e5f,0xfcf5ecf855d22dfd,0x2df55132df5032df,0x800800505088523,0x821df52d852022e,0x821df80085821df0,0x1dfd80df5d80df22,0xcf02032f58ec0582,0xf250805020205055,0x1df5544b5542332d,0x841e054541e05452,0x32df52422542d556,0x86921df00560e04,0x4fb22921df066080,0x61e08504921df0e5,0x2022e0404a9f0605,0x5005600606004040,0x436a21df44564524,0x21df54b554266234,0x65c544554322354a,0x4645604540454464,0xf4045446431e4b9f,0x55603e434304532d,0x46263548506632df,0x351e2483f5345656,0xe15b3c1b21df5245,0x21df119152e12122,0x1214e2724b12121b,0xb2521e5022df25b2,0x212732df20221011,0x12101211221222e1,0x2101e2fcf0e21120,0x3f0e21212251e201,0xf4b34b4bc21df328,0x3030353c21dfc21d,0x3832df30303b1f35,0xdf30e25530253550,0x2233c21df5b4bc21,0xb3594b5322325523,0x359f370f32353bbb,0x23535345f35f4cf3,0xdf5232232322e323,0x51e2535332df2032,0x424d21df1244b124,0x241b52404932df02,0x4a32df224048024,0x21802624b32df226,0x2144115b44565242,0x464627445142e161,0x14146421e4241426,0x2656461124244244,0x8b2b880b50e21244,0xb0b52b0b2b0b2b55,0xb52b2b55f1ff1f2,0x86cf5878f844f855,0xb50b5a855f1ff1f,0x1fc32df55853b4e5,0x2121e12e5aa550ef,0x4b12121a11211a11,0x1131312b151731a7,0x1230121012112112,0x1210331131313123,0x2210e2a0e2332230,0x1531e21df7232123,0x13b023011b723213,0xa3373701db321532,0x303ab3aa4b34b2b,0x5355302535503db3,0xa5db30e203530303,0x3a22a32552322385,0x32352b2b555d33a5,0x37cf3388f3301f32,0x3232232a3a2335d3,0xd3d32df35a2a5253,0x55223225330e5d35,0x56f21df59b556353,0x21df0e5626623223,0x6a3f53655632236f,0x9c25656c32df5562,0xf326235656767656,0xf33562663226d32d,0x626535221e36e32d,0x5d5365650e62631e,0x2b13263226566566,0x15b31a52e12122e1,0x31123223a232a32e,0x1232e13132a21e32,0x332311301100e123,0x11e2112312321122,0x41a00a52e1001231,0x6b0811df8a14a91a,0x62f1151a0b86b180,0x845840800808010,0xf58050f32df85505,0x91a41031df00042d,0x8080242df14142df,0xa4151442df342df1,0x802d8500031df40,0xe08a405053b83b05,0x101001800e50eb80,0x2e15b3c1231df502,0x20202af22af11915,0x10220221e01b29b1,0x220202250e20102,0x20042df202010202,0x21e50e0202020202,0x542df27220201b25,0xa3f2212020211212,0x42df290e022a1192,0xb231150054402206,0x115b9bd29003002a,0xe2db24b22121df2a,0x5e2142df91e23531,0x42df2232ab234114,86618577444270679,0xb1212112f1021010,0x15b00331df5b1e14,0x2100211e012b12b,0x303020020e010010,0x3001002300210e0,0x230e0220242df22e,0x2153213b020e01b5,0xb321312002321ab3,0x1214b12105b02b1a,9587775787634991,0x3b020212e02122,95175638332323618,0x431df71e1021010,9321665940402544,0x220220200202001,0x342df22e020010e,0x742df221212001e2,0x564801e494907071,0x1df00400442491e0,0xd1f0401e450d4453,0x442430e434001e4,0xd30e04245440040,0x2e34455f33631df3,0x6731df38b30e0300,0x60061e380456406,0x553360061e344350,0xf33831df30d323e3,0x233003440350942d,0x390e3831df3aaf32,0x2e3ab343a42df342,0xe4142e30e95e392,0xe4214a42df344343,0x31df3443233e44c0,0x84040a1e4f5f3449,0x24143434430403e4,0xe4cc040a3f1e4,0x1df11212144120e4,0x2424931df1121193,0xf141744931df74b1,0x421422143434931d,0x44242042404a2242,0x2304240331132e42,0x21422b42df242442,0xc42df32141244232,0x4243b024041b7244,0xd3ab331e42484045,0x20d42df33a31df30,0x3a3f330cc0334403,0x20e3a31df11308f9,0x1e3e42df34214323,0x31133292113e3911,0xab3420e43430e434,0x44c0d4e4e42df344,0x348404050e44c4c3,0x40f42df4505e454f,0x244081e400431e48,0x2344344052df4343,0x4c4b56f4c424c56f,0xc4c34c224c34b44c,0x344c56f456f4c444,0x411f304a40454434,0xb31df448cf4498f3,0xb252df5152df03e4,0x23223548352df020,0x2df452df4b31df44,0x54abab34652df255,0x488dbf454540404,0xb31df44752df3224,0xe424ab3852df2243,0x3620366c31df1191,0x14952df232112056,0x6006a52df242132,0x2335b50d22631df0,0x62282030b52df232,0x12200250e3030600,0x45242cc020a3f521,0x38b3564233234563,0x61e3066066d31df,9904414217404512,0x2e35243322343003,0x6b91e32530306006,0x456556480866a6b,0x5e06006452df2298,0x5a95a58558854563,0x685882f45480d5,0x558588503055f536,0x31df50e485040544,0x4a90e0505232322e,0xf452f9554a46b96b,0x54552df486f9b42d,0xe541e84543b43b4,0xa52ba2ba2b44aeb4,0xf2b55a4a99a45a44,0xcf4b6f4a8f403f72,0x58484544e31df449,0x2df454d52dfc52df,0x5e31df44f52df5e5,0x5162dfa49062df94,0x88545451e4262df5,0xf9e1f4a9000e5400,0x40e2421f9554a4e1,0x51e0541e054652df,0x800202050050050,0xa52b22a8008a8580,0xf2d9f49d9f945a00,0xe054080080802013,0x2f31df00362df551,0x41df30404249224,0xf041df9b39b450df,0x322535523553041d,0x32323e2f35373735,0x255232230e2752df,0x1df5b450df041df3,0x3232359953223304,0x364f33462df33e0f,0x3325351e25309f0e,0x362df2f52df52322,0x235b535b53cccc35,0x12143e25a1192232,0xb23115775852df24,0x91a5b9824213010a,0x3211a531e20d22a1,0xdf92282030d42df2,0x13430e20201e2062,0x20a3f2539394424,0x2a3141df110e3cc2,0x2052df3121232323,0x121e1828210122e3,0xe15b31141df92e12,0x2312320e12113132,0x3323113201101211,0x11e2112312321122,0x30233834ab33231,0xdf3432350e3a34b3,0x30d322e3ab343c42,0x350942df3308033a,0x955e392233003440,0x432562df44334339,0x4241423434325441,0x242404802441412e,0x4412442442212242,0x4315b44a52e12121,0x1342442424142143,0x8008124423244231,0xb000b52b220b0550,9044446598575440,0x2e02020080508008,0xdf00662df55803b5,0x100105052a252241,0x112f12b112110210,0x2b151700a74b1212,0x2100210010011e01,0x10022022020020e0,0xa22e02200210020,0x121521200220e022,0x2213b020e01b70e2,0x12f1070721db2215,0x1021010014b12121,0xb1515b00a52b1121,0x232100211e02112,0x213b020e01b5232e,0x10011e021db32153,0x100a3203020020e0,0x120023220a22e030,0x9b1200505213153,0x2df220202202af12,0xdf726209c2202066,0x2021201b52620762,0x1560610100152621,0x261e015162e15b5,0x6050e20260101022,0x60e0620560601060,0x14b121210b11212e,0x1e102108b120200b,0x22110b1515b000b5,0x31e0212100232100,0x153213b020e01b52,0x20202021952df32,0xbcf520202120212,0x3205320341df7202,0xb22e0301020b52df,0x513131200232200,0x220b25528b220b05,0x50b8b550b770b58b,0x341df72862df55e2,0x527273e2962df252,0xf72a62df7573f20b,0x5752b62df252441d,0x202080080080807,0x20b0550508080080,0xb8b550b000b58b2,0xf75800b52e020205,0xdf252541df00c62d,0x616121e105052d62,0x2121cd0df3e17715,0x12612612215169b1,0x2121a62df223e122,0x21e61216c62df221,0x262656622626210e,0x2211e6641df27627,0xf119215621561216,0x56362032002741d,0x41df116006dc2966,0xb62df20e3754b227,0xe3230e2d62df2232,0x2375f7261162e250,0x4b5560b525252bb3,0x56560206952df556,0x226db5065565680,0x20b2265606065656,0x7568b220b26628b2,0x666c25658b5660b7,0x266841df72562e25,0xb553e656266c265,0x266841df72565656,0x30b24b2231e62652,0xb73223022030032,0x20022350b8b57700,0x31e02323233e0232,0x2005223e62df2237,0x3020020203023020,0xb22e0320220030,0x707232332002322,0x5660e7562e2662e2,0x62e2662561e25665,0x622022661e2661e2,0x6260b524e60e2620,0x1e26268206226062,0x2e62601e2661e266,0x2563b20626061b27,0x2326232622562256,0x5622326762676226,0x5626623223265626,0x26636556322360e7,0x70e63261e3623326,0x36265661e2623626,0x32335636322e627,0x3941df38b35630,0x36000e6203656303,0x33225e322e323232,0x63363325322e3522,0xb34b30b0b4b8c0b3,0xb53223055038000,0x55350b8c55bc00,0x23f308053f1f50b5,0x31e053f62df32323,0xf38050583e088535,0x800c9f580803067,0x3800b20055f38035,0x72df3580bc52e0,0x230f050523233bc0,0x7569b256569c29b2,0xe569b2230f630f7,0xb55656cd0df5630f,0xf72569c256569c29,0x2df565261e26172d,0x5656565622562607,0x526526569c2569c2,0x652e63b57556569c,0x5272df5652676567,0x72df5225626372df,0x151a95751510e264,0x21212e212126b22a,0x252e272722112020,0xe25268105168205,0x622121572df52626,0x5223b20605263e76,0x6b95260102168252,0x65809672df009a6b,0x3226000e68095655,0xb556c85956326200,0xc556c4b55a95bb52,0x56c56c232322bb56,0x226bb1e56c52522e,0x35772df5232ab536,0x2f3255232232235,0x220b34b30b0b4b9b,0xb9b550b330b530b,0x72df30323f323235,0xcf333bf3374f3038,0x50323233b41df33c,0xb52353dc025c0b5,0xdc20b52733253dc2,0xdc53530303535535,0x72df5272df322038,0x72df2353b41df333,0x214b12135352ab35,0xe2012101012102f1,0xe2122100e210b0,0x20182211b722013b,0x712110b112121e15,0x2212210b1517710b,0x2121221221211211,0xf72e20b6e2121221,0x2df221221221472d,0xb6b8c0b0b1e7177,0x80df880b0b6b8c0b,0xbc0b58c0b8c0b8c0,0x58b50b0b8c0b550e,0xdf16f972df0e58c5,0xa6fc72dfb72dfa72,0x3bbc55e72dfd72df,0x88ebf72df1e53bbc,0x8b8f836f26f0e855,0xbc8d22df5dcf5fbf,0xc52dff32df80e5bc,0xdf5880e5855d52df,0xdf182df550ebc082,0x82df0b50b50b5282,0xb16b06b180886e53,0xf180482df1805500,0x80803b3b8050582d,0xbc885480eb4502d5,0xb000b52e18000b1,0x11518b40b0b10b41,0x800ecf580801033f,0x50880e52df480450,0xc41df00682df5585,0x41510b4782df141,0xdf9b30f1e050504,0x30f30f9b30f59b18,0xb30f59b30f9b30f5,0x59b5530f530f30f9,0x2df982df882dff0f,0x5c6fc8f46f92f5a8,0x82df5f52df042df,0xdf6e50e3b682df55,0xdfd82df5c82dfb82,0x5092dff82df55e82,0x1a51a71a55e19c4d,0xb1a16b1a1151a1a9,0x1d41df71fcf51e16,0x1182df1062df91a5,0x8186f181192df115,0xa51d41df71b82df7,0xdf392df51292df95,0xa0e51592df151492,0xdf5775757d41df57,0xdf3b7513b165f692,0x292dfbb90e23bd41,0x96b2ba9558151eb9,0x898792df52f9aa6b,0x3b92e5992df892df,0xe589a292df9553b9,0xba2b280df2baeb91,0x9a55bbbb2ba52ba2,0x8fa2f84f2b55a5a9,0x550ebb032df5d6fd,0x55282dfa59142df9,0x50ebbc82df5782df,0xa92df5a5292df90e,0x92dfc92df55b92df,0x80df9b0b6c6c6e5d,0xb0b0b6b9b0b0b9b3,0x59b0b0b9b0b0b6b9,0xb9b0b550b0c0c0b,0x6fe92df9b558b50b,0xa2df0a2df8f92df1,0xd4fa4f94f82a2df1,0xc132df519f7bf6bf,0xf442df55b41df0c0,0xc2e50b550b5162d,0xeb3a2df1e53b0c3b,0xf50b4a2df0b558dc,0xdf0c0ce82df5d82d,0x492df392df0e5b41,0xe50b55b92dfa92df,0xdcdc6e54a2df0b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[yu,y1,y0,y2,y4,y5,y6],[yA,y1,y0,y8,y2,y5],[yA,y1,y0,y2,y4,y5,yw],[yA,yg,y1,y0,y2,y4,y5],[y1,y1G,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y5P,y4,y5],[y1,y0,y17,y3,y2,y4,y5],[y0j,y1,y0,y3,y8,y2,y5],[y1,y0,y3,y8,y2,y2Q,y5],[yq,y1,y0,y3,y8,y2,y5],[yq,y1,y0,y3,y2,y5],[y1,y0,y3,y8,y2,y5Q,y5],[y1,y0,y3,y8,y2,y5,y5R],[y5S,y1,y0,y3,y8,y2,y5],[y1,y0,y3,y8,y07,y2,y5],[y1,y0,y3,y8,y2,y5,yw],[yg,y1,y0,y3,y8,y2,y5],[y1c,y1,y0,y3,y8,y2,y5],[y0R,y1,y0,y3,y2,y4,y5],[y1,y0,y2,y0g,y4,y5],[y1,y0,y3,y07,y2,y4,yw],[y1,y0Q,y0,y3,y2,y4,y5],[yg,y1,y0,y3,y2,y4,y5,yw],[yg,y1,y0,y3,y2,y4,yw],[y1,y0,y3,y2,y2R,y5,yw],[yg,y1,y0,y2S,y3,y2,y4,y5],[yg,y1,yz,y0,y3,y2,y4,y5],[y1,yz,y0,y3,y2,y4,y5],[yg,y1,y0,y3,y2U,y2,y4,y5],[y1,y2T,y3,y2,y4,y5],[y1,y0S,y0,y3,y2,y4,y5],[y1,y0S,y3,y2,y4,y5],[y1,y0,y1I,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 310) (nx := stop_x_7) (decHints stop_P 2876 [0xa6f10b16b16b10b1,0x7515515a2df18181,0x2df73b13b3be41df,0x1eb7a2df5165f56a,0xb2e10b4a2df0b558,0xb510b710b510b110,0xb4f11518b10b0b10,0x71232df513f1df11,0xb1262df151e41df,0xf82df710b51382df,0x551e41df71092df5,0xd92dfc92df592df1,0x7550b5514a2df0b1,0x72e25251e2757575,0xd65f9c51e29c729c,0x24d54d774d54d224,0xf7232f554d4d54d2,0x72362df252e28a2d,0x29a2df257575ecec,0xa77e200e202a05fe,0x2e1f2e2a259951e7,0x4e255e200e2001fe,0xe202f01df2721e7,0x5502550226c2ec20,0x26c7252253e25252,0x9e1f2ba9bb6c56c7,0x2df020221f9aae1f,0x5507072e5ba2dfaa,0x7a52b22a2b22a0e2,0x90df59690df955a7,0x41df72332df51e26,0xdf729a2df729252f,0xb3757551e2552f41,0x5030034b30b44b40,0xb450b000b5322305,0x30053540055442b2,0x54ca2df42324c4f,0x5050054841e0541e,0x40800808030baf30,0xb52e0302050405,0x3051df00da2df348,0xe12121e104044324,0x710b74b1212102f3,82156750629442839,0x1212121221220121,0x20b5e2012100e212,0x21215212211e210e,0x52213b022011b70e,0xf332231e701db221,0x5524b30b0b4b2b02,0x2b550b330b532232,0x3ea2df303c4f352b,0xf33432df2e323230,0x253550323233151d,0x2203530303535530,0x2733253252355db3,0xf33fa2df356c20b5,0x635355232533151d,0x2256cd0df5569b55,0x5665f556da2df526,0x2df5262256567676,0xc0df22251df226fa,0xf6251df77562662e,0xf0e56ec0df22251d,0x2df725626626251d,0x62622e65261e260b,0xe60c0df575265626,0x11b3021010016522,0x159b120201b3e177,0x2120237231e011b,0x1030200303220201,0x82df202020202030,0x73731c2730e02208,0x2053131321202021,0x7739b773201b2df3,0x223227377235731b,0x2b2df77373232373,0x71b3277232235773,0x351b1b532231b31e,0x73723231b71b3232,0x73227723232370e3,0x73772982df723223,0x72323771b3771b37,0xe1b85f85f71b85f,0x2df72d7223b72772,0x21b2285f4b2df73b,0x85f1b2285f285f1b,0xf0e28d2e21b85f1b,0x3e2462df2e32df0c,0x8a2df2a82df172df,0x6b2df25b2df0b2df,0x7567265621b221b2,0xb776761b7722760e,0x7725625667265569,0x5262276265b71e26,0x7676267276267266,0x6562260e76765667,0x667262276260e70e,0x676671e1b7656765,0xe75665561e760e75,0x1e760e7567667561,0x62677275665b0e56,0x762667650e67671e,0x77676765761e7626,0x7562677277661e76,0x2627761b7769b776,0x6767b2df776265b7,0x6772627767769c27,0x60e75676671e1b57,0xe756766765561e7,0x6670e65b0e561e76,0x760e767650e67677,0x62322361e7657676,0xb5566451df775626,0x556322356451df59,0x665b2df335626636,0x261e3268b2df3235,0x5269b2df55623e63,0x65650e652653569c,0x67665c5376567656,0x265351e2675f5376,0x771551df712121e1,0x121551df119152e1,0x2e12212212129b12,0x3e21212121122122,0x1212e2b82df0e211,0x651df2721e7271e2,0x3275f0e212122522,0xf9b39b1c0df751df,0x323e2f3751df751d,0x322535523ab2df32,0x2230e25535373735,0x1df77751df325523,0x3232359953223375,0x2323e36b2df3370f,0x2c82df5232233273,0x73773bbbb359a2df,0xf1219b12151e2537,0x21bb2df22121851d,0x2df22621cb2df221,0x1c3f7269c22621db,0x715616121e152622,0x2126161215162e17,0x1221e61221262e12,0x22e627262650e621,0x4a44b34b4a350e21,0x304ab30453540355,0x424540404544c42,0x3223255234435484,0x342be30df45a44a5,0x4b02df434d2f3434,0x4544a51df44532df,0xa2a545442322350e,0x43a51df448b2df34,0x80df2b0b1e424322,0xb558b2b0b2b0b2b6,0x2b2b555c5c2b0b52,0xb29f5f1dfc7f43f5,0x50e5c632df50b550,0x9b2df5dc550b5aa5,0x5853b4e5aa550e5c,0x2e12b1312121e12e,0x312313132e1731a7,0x2a232e1231232e12,0xb321122332311332,0x23123ab2ab21e32a,0x1b51df123111e211,0x1211b51df14b1212,0xb31b51df5b2e1212,0x3210322112b12b15,0x1b52301212121012,0xab32153213b02301,0x2312121121312301,0x131d42df32131231,0xe2192df0e233231,0x35b32b1313123123,0x1e75252e2112a119,0x313224b22a191a79,0x7e2292df90e23231,0xf27373751e21ab53,0x123ab113bb232375,0xb21e32ab32323231,0x1df72e12121e182d,0x232e13132e1731c5,0x12233231132e1231,0x23111e2112312321,0x1d51df72e12121e1,0x121d51df11915177,0x1221222e12121b12,0x1221212121122122,0x21212e2692df4e21,0x221212252212212e,0x113275f23b2721e7,0xb0e3003ab33e51df,0x223113003440320d,0x32323324e3e51df3,0xf23233bb0e383f3e,0x3e4f34114332792d,0xf3ab0e3ab33033db,0xdb4b3224e323eb2d,0x32396e32351e3db3,0xe3aa2df892df391e,0x3dbdb4be4fdb37b2,0x2232dbe4f232234b,0x4fdbe4fdb33dbdb3,0x2df03abab3e4fdbe,0x5d323035302535fb,0x3bdfaf5353030353,0x9f0e342f32323022,0x33f51df33832df33,0x2232942df3642df2,0xf672df2f51df3323,0x2df37bba2df2992d,0x2232233f51df33ab,0x1df98b93f51df37b,0x63ab23eb2df22906,0x1df226770e600e25,0x20e3061df54b5506,0x223551e3161df523,0x6161df0e52253353,0x22a0550880088622,0xe052b2b55a00a52b,0x8808508008002021,0xdf7580a52e020200,0x2ab252261df00bb2,0x4a14b12424a10505,0x44a52e12122b1242,0x3240322442b1415b,0x1b52404212421042,0x4840454243b02404,0x4212421242324232,0xdf72424a32df5242,0x11324a4245424361,0x24423422a2424423,0x25522b22a2e43141,0x2b2b55a77a52b22a,0x61df720c2df55e25,0xa2a527273e2a2523,0x52461df72cb2df75,0x522b220b75752ab2,0x50b770b52b220b25,0x2b32df55e252b2b5,0x7273e2a252561df7,0xf72db2df75823b52,0x75752ab252561d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 161 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[y1,y0,y3,yL,y2,y4,y5],[yJ,y1,y0,y3,y2,y4,y5],[y1,y9,y0,y3,y2,y4,y5],[y1,y0,y3,y2,yR,y4,y5],[yb,y1,y0,y3,y2,y4,y5],[yv,y1,y0,y3,y2,y4,y5],[y1,y7,y0,y3,y2,y5],[y1,y0k,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,yX],[yc,y1,y0,y3,y2,y4,y5],[y2V,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,yh,y4,y5],[y09,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y6],[y1,y0,y2,y4,y5,y6],[yA,y1,y0,y2,y4,y5],[y0j,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y8,y2,y5],[y1,y0,y3,y07,y2,y4,y5],[y1,y0,y3,y2,y4,y5,yw],[yg,y1,y0,y3,y2,y4,y5],[y1c,y1,y0,y3,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 161) (nx := stop_x_8) (decHints stop_P 2231 [0x880800b805508008,0x50b000b58b220b1b,0x880808088050b8b5,0x8008050800800202,0xd25800b52e020208,0x17f1b80806d280f,0xf580a5801c3b808,0x52761df00d0f5805,0x58002f50505200f2,0x2800b2880880801b,0xb5803b0801b0800b,0x5508008800b5800,0xb550b000b58b220b,9051731631558840,0x2800b20080508008,0xdf008d55800b52e0,0xcac050529d252861,0xacac1b12fac21b2a,0xac2aced212f12f22,0xedac5b5bacaced22,0x2821cad2edacedac,0xb60f5b882820b20b,0x2d3b3af5b3b210f1,0xf32ff0f2ae0f1b2,0xf8273f0e273f2a27,0xf5b281f5b82ad2d2,0x11f42f91f201f23a,0xc5fa1f23af25b3e2,0xf5b252f5bb1fd5f2,0x5b3af2e2f221f23a,0xd3f088080085b3af,0xd3f807fd3f22d3f,0x3f00d3fd3f1b8808,0x7fd3f07fd3f07fd,0x8808082d2f821e0,0x802020080808008,0x2880c1f82e080808,0xf2c61df00f2f781c,0x8017f1b802e5f231,0x57f880a8801c3b80,0xf20c61df0c61df80,0x2e3fe3f1b21bede3,0x82820b20b282acad,0xf73b21c3b1c71b28,0x272f62fa24af1b44,0xd2ed22e3faf5fd1f,0x3f1ced22e3f2e3fe,0xde3fede3fed1c77e,0xbce0df8282ad2e2e,0x3f282f21c7254f5,0x3f264f13f27273e2,0x77f21c7274f767f2,0xb0e8071c71c206f2,0x61dff61df0e80ac1,0x808016f88080880f,0x1c3b8080ac82eb8,0xf87f0e8017f1b808,0xf3f836fa0e8026,0x3f22f3ff3f088088,0xcdf3f00f3ff3fcdf,0x80e080cdf3fcdf3f,0x80080ce0df828082,0x2e02020033f88080,0xdf0084f5b88092f8,0x71df2a4f294f2171,0xb1b27f1b0171df01,0x1b81b8827f1b27f1,0x1b27f1b27f8521df,0xf80e2d1b27f1b27f,0xf1b9af10f1b81bb4,0x846f1b43f1bbafc4,0x4f8a2f854f881f1e,0x7f63f8b7f853f88d,0x6fe7fcaf66fd7f8c,0x1b5a2b1b2ba5f7f7,0x52ba2ba85582b88a,0xfaa52b2b55a5d2ba,0xa50b5daf0ba58522,0x8faa56d1dfaa5eb8,0xe851b53b53b51b50,0xa2f5882f801f8550,0x850ea885471df5d8,0x5dfaf55a5a4e5858,0xa5a18fa55571df5d,0x671df088080081e5,0x71df671dffe0df22,0xdfafe0df671df006,0x8f61df8fe0dfafe0,0xac81b88080f61df,0x80080802091f21e,0xe020208808088a88,0x8080808088028f82,0xf2a2771df0038f5b,0xa58f280801bf2215,0x8017f81b00771df0,0x95f822f81c83b080,0x5f95f1b4c1b4c95f,0x86f0bfd1df880ea9,0xf2bf70f1e1df880b,0x2f88f78fd1f96f68,0x1b22f3bcc3bcc1b2,0x1df4c84c8895f0e8,0x22f4c95f4c95f863,0xa4ca4c22fcccc95f,0x803f811f42f1e84c,0x822fcc8d4f22f33f,0xc8a8f898f8a1e8aa,0xf83bf9e1df822f8c,0xa3fcccc4bf22faa6,0x8fac8fb8f5bfaa3f,0x801b880cc22fccad,0x806bf88080880a8,0x1df2807bf280eb88,0x1b80801c3b80803f,0x2a05508008a8517f,0x52b2b55a00a52b2,0x808508008002021e,0x5580a52e02020a0e,0xa252971df004f1df,0xb25528b220b05052,0x2f21b20b8b8b220,0xb8b550b770b51b8b,0xf1df3e20b22eb250,0xb820b2826f1df0b5,0x71df7253f57f1df0,0xb282eb82298f252a,0xb20b5272720b0b20,0xb71df728bf78825e,0x24af1b0b729bf252,0xb2a51b21c3b0b73b,0xf575750b2af1df50,0x820b20b21b51b202,0xb78820b0b2abf282,0xbf20b51b23b73b21,0x25528b220ba20b5b,0xb550b770b58b220b,0x1df72b7f55e250b8,0x820b2822a8f252c7,0xf75eb20b527272eb,0x2e8f252d71df72cb,0xb50b88b880b7575,0xb58b0b8b0b0b80b5,0xb0b8b0b550b3b3b0,0xb8b02f51b50b8b50,0xa1feb80b50b5eb81,0x552d3b863f5813f8,0xb585dbf0b59e1df8,0x50b5eb80b5eb0e80,0x85a850b53b53b5eb,0xf8f50b0b50b5ebeb,0x5b6febf5565f3b3b,0x2df0b0b50b509f0b,0x3b51b53b51b2e540,0xf0b811df0bc2f885,0xbc2fc2f0bc2f0bc2,0xfa0bc2fa0bc2f3b3,0xf64fc1fc5f2e0bc2,0x2d3b3bc7ff71df92,0xb502dfa3bf28fa2d,0x3bc6ff71dffbf0b0,0xa19fd6fa65f65f3b,0xf3bab02df0b0b0cf,0xb0b3bf71df3bf71d,0x2e8eb84d8ebeceb3,0xeebec8ecec8eb8eb,0x1df4d88081dfc2f0,0x1dfec4d081df4d08,0x4da4da4decec4d08,0xec8d7fec823f8d5f,0xec29fec8a6f8a8ec,0xaececaa49f39fa1e,0x50b2b1b51b2b02f5,0xb0b559f0b85880b,0xb0b51cf0b0b5c2f,0x51b53b53b51b52cf,0x2b0b85582b880b88,0xb550b0b2b0b52b0b,0x8b1f855850b2b2b0,0x81dff9f866f5867f,0xb583e58585a8551,0x1dff9ff9f3cf5a85,0xaf1b37f2e5aa5528,0x1b1bcd0df1b9c1b2,0xb37f1b37f1b1b37f,0x1b37f1b37f1b37f1,0x9f10f1b9c8dd0f9c,0x2f52f1b512df4cf6,0x4bf38ffaf84f74ff,0x1b9c612df1b4f1df,0xff8f9ccbf9c8bf9c,0x1b0e1c3cf29f9cc6,0xf79f812df1b712df,0xdc2ba2bae6f99f89,0x1b5a2b1b2ba52b55,0xb55a5c2ba52ba2ba,0xfa8aa5dc55dc52b2,0x94f77f31f21f855c,0xa55481df5c5ccaf5,0xeba85a9fa0b5855a,0xa5a5a4e5dc5dc0b5,0x1b53b53b51b504fa,0x481df5c5c79f5aa5,0x47f1e5a50eab9fa5,0xfa2247f247fa2a22,0x47f2eac3f7747fc3,0x5e21ba47f21b247f,0x218fa2c3f72e7f5b,0x282022df22b8f5bf,0xfebf27272e282d1f,0xb2820b282a39f2d6,0xab9fa2c3f7289f70,0xc3f70ea2a245f35f,0x23b24af322df1b77,0x4f35f1cc3f3b71b,0x1bdb1bdba5fab45f,0xb86cf70faba5fa5f,0xb9cf8ab8cf7cf8a,0xbb1bab0ea86c0bab,0x5f35f1b04f3bbb3b,0xdb121dfdba5fc3f4,0x5fdba5fdba5fdb6c,0x4fbbdba5f04fdba,0xc9d00f6cdbadbadb,0x4fa4f06fe5fe2f6,0x5fa83f83fbbbb76f,0xce8f6c9bf6cac8f1,0x19fb6f6c04fbbbb6,0xbbbb99f04fa49f6c,0xab45f35faa75f75f,0x1b2ba2bb04fbba0e,0x822df8a2a2a2b1b2,0xba282c9fbcfa282,0xc3fa2eb8a20b2ccf,0x1ba73b21c3ba71b2,0xa25522b220ea54af,0x52b2b55a77a52b22,0x52881df72f7f55e2,0x2a527273e2d8fa2a,0xa52651df72e6f75a,504475069346]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[y1,y0,y3,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 68 [0xacebacf61dfac14f,0xfac14fac14feb14f,0x4fac14f1c1c14f14,0xeb6dfdebac14fac1,0xa81df8d00fd0f50f,0xfad17f17f1c1c9d,0x2febf0febe0f10f6,0xfeba81df1c1ceb3,0x81df01f81febd2f7,0x2f4af4af1c1c91fa,0xca81dfc5fa1f11f4,480779761]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4924066436406624368
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 40) (p2 := 42) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127449__k13

theorem PEqualNP.Outside.V_meta_127449__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4924066436406624368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4924066436406624368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127449__k13.upper, PEqualNP.Outside.V_meta_127449__k13.lower⟩
