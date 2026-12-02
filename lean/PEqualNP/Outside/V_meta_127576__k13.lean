import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127576__k13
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
def w1 := 13889313184910721216
def w2 := 14757395258967641292
def w3 := 17361641481138401520
def w4 := 868082074056920076
def w5 := 3472328296227680304
def w6 := 14178673876263027908
def w7 := 11719107999768421026
def w8 := 11574427654092267680
def w9 := 723401728380766730
def w10 := 12731870419501494448
def w11 := 16927600444109941482
def w12 := 17216961135462248174
def w13 := 4919131752989213764
def w14 := 17506321826814554866
def w15 := 14902075604643794638
def w16 := 2459565876494606882
def w17 := 18085043209519168250
def w18 := 9838263505978427528
def w19 := 15046755950319947984
def w20 := 17651002172490708212
def w21 := 17072280789786094828
def w22 := 5497853135693827148
def w23 := 14468034567615334600
def w24 := 3617008641903833650
def w25 := 5787213827046133840
def w26 := 3038287259199220266
def w27 := 12153149036796881064
def w28 := 6076574518398440532
def w29 := 18229723555195321596
def w30 := 18374966859414961920
def w31 := 3684563667122271010
def w32 := 17316604797659443280
def w33 := 18422818335611355050
def w34 := 47851476196393130
def w35 := 16204198715729174752
def w36 := 15914838024376868060
def w37 := 14699973487531969536
def w38 := 18432388630850633676
def w39 := 2497847057451721386
def w40 := 14719114078010526788
def w41 := 3526372316402430192
def w42 := 9259542123273814144
def w43 := 8102099357864587376
def w44 := 57421771435671756
def w45 := 17294086455919964160
def w46 := 4957412933946328268
def w47 := 5832250510525092080
def w48 := 17197820544983690922
def w49 := 18226345803934399728
def w50 := 768438411859724970
def w51 := 922126094231669964
def w52 := 12249977906276641280
def w53 := 1012762419733073422
def w54 := 10127624197330734220
def w55 := 9982943851654580874
def w56 := 13455272147882261178
def w57 := 1075813776603614958
def w58 := 17447774138291909154
def w59 := 3674993371882992384
def w60 := 4539697694678990592
def w61 := 14916149568230969088
def w62 := 13902824189954408688
def w63 := 18062524867779689130
def w64 := 18216212550151634124
def w65 := 12587190073825341102
def w66 := 18442521884633399280
def w67 := 12295014589755599520
def w68 := 3688504376926679856
def w69 := 11596945995831746800
def w70 := 6845575888801652480
def w71 := 6124988953138320640
def w72 := 9799982325021313024
def w73 := 15010726603536781392
def w74 := 12749885092893077744
def w75 := 12610271374108307200
def w76 := 4899991162510656512
def w77 := 13835269164735971328
def w78 := 3472540227093983472
def w79 := 17216886076613765802
def w80 := 18446462603027742720
def w81 := 2459715994191571626
def w82 := 57646071807790284
def w83 := 18422724877122972330
def w84 := 48038393173158570
def w85 := 6148820867675914240
def w86 := 14757170082422194176
def w87 := 13889101254044418048
def w88 := 4557361348983324672
def w89 := 14974187289516638208
def w90 := 14699749187159851008
def w91 := 3675217672255110912
def w92 := 13889366167627297008
def w93 := 17293822573129236480
def w94 := 1152640029898506240
def w95 := 18374686483949813760
def w96 := 67818908009165040
def w97 := 3689292520605548544
def w98 := 17361376567555522560
def w99 := 1080880403494997760
def w100 := 17654379923751630080
def w101 := 17721934948970067440
def w102 := 18374403900871474942
def w103 := 18230849472282295552
def w104 := 12322036599842974464
def w105 := 11577242446809702570
def w106 := 18158790778715962368
def w107 := 18014673391583296000
def w108 := 18082228416801733360
def w109 := 144680345676153346
def w110 := 216176080698999552
def w111 := 18378908608601456640
def w112 := 13775712468136176
def w113 := 67555025218437360
def w114 := 18432107379212156928
def w115 := 18446463633819894000
def w116 := 71776119077928960
def w117 := 18442520853841248000
def w118 := 3689345503322124336
def w119 := 18374950366740541440
def w120 := 71777149870080240
def w121 := 18379188984066604800
def w122 := 280375465148160
def w123 := 1085086035472220160
def w124 := 18442505391958978800
def w125 := 18446727516610621680
def w126 := 264913582878960
def w127 := 18446742978492890880
def w128 := 70369817935872250
def w129 := 6147507294877799760
def w130 := 16915778314696714944
def w131 := 13416428008381659696
def w132 := 11529390970613309440
def w133 := 17207390840222969548
def w134 := 17149969068787297792
def w135 := 12320347724212513530
def w136 := 66992066674950382
def w137 := 17339123139398922400
def w138 := 6144129543616877892
def w139 := 17348130476094714048
def w140 := 13522827173100698538
def w141 := 70644695842880250
def w142 := 1080863910820577280
def w143 := 9838338564826909900
def w144 := 12297641735351828480
def w145 := 13527593556008217258
def w146 := 13527405908887011328
def w147 := 13474957005206628864
def w148 := 4900009854208333056
def w149 := 13474770088229863424
def w150 := 13474975696904305408
def w151 := 4900196771185098496
def w152 := 3746713415867891712
def w153 := 14700029562624999168
def w154 := 18393901841219077188
def w155 := 8589208916325498880
def w156 := 9857404096456984780
def w157 := 17294102948594384640
def w158 := 17197839236681367466
def w159 := 9857478863247690956
def w160 := 12317044739742297838
def w161 := 12321567108377804800
def w162 := 12250071364765024000
def w163 := 6124895494649937920
def w164 := 18398611856975790080
def w165 := 15982393049595305420
def w166 := 12288259087233755784
def w167 := 9847833801217706154
def w168 := 4294954188
def w169 := 723401728212336640
def w170 := 12297829379609722880
def w171 := 1012762419497271296
def w172 := 17216961131453612032
def w173 := 1085102592318504960
def w174 := 1229764177543810252
def w175 := 262705969688302
def w176 := 17216961134889585868
def w177 := 18446744069414584320
def w178 := 4008636142
def w179 := 18446687779573189836
def w180 := 6124988955990490880
def w181 := 6148895929387699404
def w182 := 67253750442421998
def w183 := 12297829379609731618
def w184 := 18441940234376577024
def w185 := 18374967589559402410
def w186 := 12297829379611951138
def w187 := 281105609588650
def w188 := 17699416607399018410
def w189 := 1083695195960115200
def w190 := 18441958925232032972
def w191 := 14766965554206919918
def w192 := 12297829379620864170
def w193 := 17723248521936612010
def w194 := 12297829379609766570
def w195 := 11574427654260697770
def w196 := 4966983231465114828
def w197 := 11574427654125953698
def w198 := 67253750440185036
def w199 := 5642533483492199628
def w200 := 4919131755279862988
def w201 := 18422818335600213760
def w202 := 18398611856986931200
def w203 := 14766965554204691660
def w204 := 18446463333172183040
def w205 := 14757432788391873740
def w206 := 18374967589559402240
def w207 := 17723342344065559210
def w208 := 71777214289019050
def w209 := 6144129546477961164
def w210 := 4291624908
def w211 := 17723342345480503040
def w212 := 17723342345497149440
def w213 := 18446744073709486080
def w214 := 17216961134891814126
def w215 := 723401728212467714
def w216 := 17216961134889594606
def w217 := 723401728212337154
def w218 := 17216961135462239436
def w219 := 6148820870539182080
def w220 := 18446744072850558156
def w221 := 18379752002755231744
def w222 := 18374966855136706560
def w223 := 1224997794620702464
def w224 := 1229764177543757824
def w225 := 4278255360
def w226 := 18446462598732840960
def w227 := 4294901760
def w228 := 17149969064794259456
def w229 := 17216698425483984896
def w230 := 17361641481374203646
def w231 := 18374966855421923584
def w232 := 16204198715964976878
def w233 := 66992070667988718
def w234 := 17216961131469209838
def w235 := 17216961131453673198
def w236 := 72057589742960640
def w237 := 17723342341202247680
def w238 := 281470681743360
def w239 := 18446744069425725610
def w240 := 18398892593229332480
def w241 := 18446744069414628010
def w242 := 18446556422293422080
def w243 := 187647121205930
def w244 := 2863311530
def w245 := 18432388626559008768
def w246 := 18446687775278235648
def w247 := 18446463698244403200
def w248 := 6124988956001632170
def w249 := 17339123139651239850
def w250 := 18422818331321958400
def w251 := 6148914689804861440
def w252 := 18398892597513093120
def w253 := 12297829382472990720
def w254 := 48132216733696170
def w255 := 18446650250148948650
def w256 := 6148820870539225770
def w257 := 71776849222369450
def w258 := 17361553176863419050
def w259 := 18374967220208926720
def w260 := 18374967585281146880
def w261 := 18374779942438196480
def w262 := 71964131254643370
def w263 := 18374966859426103210
def w264 := 12249977903424471040
def w265 := 12297641732488560640
def w266 := 572662306
def w267 := 18446744072277895850
def w268 := 1012762419699387404
def w269 := 2459565875921944576
def w270 := 47851476185251840
def w271 := 18446650250148904960
def w272 := 187647121162240
def w273 := 18446744073692839680
def w274 := 47851479048563370
def w275 := 12249977906287782570
def w276 := 12297641735351872170
def w277 := 18374779942438240000
def w278 := 12288259084372672512
def w279 := 12297791850185490432
def w280 := 18422724877111787520
def w281 := 48038393161973760
def w282 := 18446744073692774400
def w283 := 12297922838098149120
def w284 := 12297642462633000960
def w285 := 12297642465496268970
def w286 := 12321754752646840320
def w287 := 12249978633568911360
def w288 := 12249978636421081770
def w289 := 6148914694083116800
def w290 := 18374686483966525440
def w291 := 71777214277877760
def w292 := 6148914694099763200
def w293 := 72057589754145450
def w294 := 71777217141189290
def w295 := 17361641481306831610
def w296 := 18374686483960954880
def w297 := 18432388627989550404
def w298 := 18374686483960998570
def w299 := 71776121930099370
def w300 := 18398892597507587840
def w301 := 18446556426588323840
def w302 := 18398705680530800640
def w303 := 9570298100361898
def w304 := 12297791853048793224
def w305 := 18374967074180038656
def w306 := 12297829381900372104
def w307 := 71777214291247308
def w308 := 72057589756382412
def w309 := 18420003542894575530
def w310 := 12297829382461893120
def w311 := 14771750701823216844
def w312 := 18398705676252610560
def w313 := 12297829382461849600
def w314 := 12249790989311060650
def w315 := 12297829379609766400
def w316 := 12297829379620864000
def w317 := 47850748904123050
def w318 := 71777218556133120
def w319 := 2459565875924172834
def w320 := 2459565875921953314
def w321 := 3689348813882916864
def w322 := 18446744072266754560
def w323 := 6196766165990113280
def w324 := 18422537230001766400
def w325 := 4289396650
def w326 := 18446744070840669440
def w327 := 12321755117702348800
def w328 := 18446744072277852160
def w329 := 6149102336926023680
def w330 := 18446650245854003200
def w331 := 4294945450
def w332 := 14757432788391882478
def w333 := 18446744070846218240
def w334 := 12297923203170304000
def w335 := 14757395259540303598
def w336 := 18374966856562791680
def w337 := 12297641736783462400
def w338 := 18446744073706209228
def w339 := 71776995251257548
def w340 := 1085102592520621068
def w341 := 9838263506551089834
def w342 := 18389322302270537472
def w343 := 18446744069414649600
def w344 := 18446463693949501440
def w345 := 18446744069431296000
def w346 := 18374967950353367040
def w347 := 3689348814738567936
def w348 := 1085102592570167040
def w349 := 12297829383899119530
def w350 := 187649984473770
def w351 := 3689348814741897216
def w352 := 71777214294589440
def w353 := 12297829383904668330
def w354 := 14757451553103989964
def w355 := 18374967954631622400
def s0_T := 7668058320836127338
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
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
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w0,w1,w3],[w0,w1],[w4,w0,w2],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_d_1 : List (List Nat) := [[w0,w6],[w7,w2]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w0,w2],[w9,w0,w2],[w0,w1,w2],[w4,w0,w2]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w10],[w11,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w12,w3],[w13,w0,w3],[w0,w1,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w2,w14],[w15,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w12,w3],[w16,w2,w3],[w2,w3,w17],[w9,w2,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 1736164148113840152
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16]
def s5_QM : List Nat := [1,2,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s5_d_2 : List (List Nat) := [[w18,w12,w3],[w0,w2,w14],[w0,w2,w19],[w0,w2,w20],[w0,w10,w2],[w0,w21,w3],[w22,w0,w3],[w0,w23,w3],[w24,w0,w3],[w9,w25,w2],[w2,w11,w3],[w26,w2,w3],[w27,w2,w3],[w28,w2,w3],[w4,w5,w0]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 15 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w18,w0,w2,w3],[w0,w2,w12,w3],[w16,w0,w2,w3],[w13,w0,w2,w3],[w8,w0,w2,w3],[w0,w2,w3,w17],[w9,w0,w2,w3],[w25,w0,w2,w3],[w0,w1,w2,w3],[w0,w2,w3,w29],[w4,w0,w2,w3],[w5,w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 15) (nx := s5_x_2) (decHints s5_P 18 [12734510242861429248,28423090]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 12 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 12) (nx := s5_x_3) (decHints s5_P 12 [204618808509216]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T := 273034893591184330
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,256,512]
def s6_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [45024]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T := 10995706271387654296
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,128]
def s8_QM : List Nat := [1,2,4,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w24,w0],[w28,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w2,w17],[w25,w0,w2],[w0,w2,w29],[w5,w0,w2]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w3]]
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
def s9_d_1 : List (List Nat) := [[w9,w18],[w16,w8]]
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w18,w0,w3],[w16,w0,w3],[w8,w0,w2],[w9,w0,w2]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [272]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T := 12166660041840568536
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (255,3,[1,2,0],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,1)]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64,128,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,32,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,4,5,3,6]]
def s10_d_3 : List (List Nat) := [[w31,w0,w3,w30],[w0,w2,w32,w30]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w16,w0,w3,w30],[w0,w2,w3,w30,w33],[w34,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [1093669120]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 20 [6774931518086197728,1188130]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T := 7705213584706267886
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (52428,4,[3,0,2],true) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(52428,4,[3,0,2],true),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14],[0,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384]
def s11_QM : List Nat := [1,16,256,1024,4096,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 12 [16222421063691014624,1]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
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
def s12_d_1 : List (List Nat) := [[w2,w35],[w36,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w2,w12,w3],[w16,w2,w3],[w8,w2,w3],[w25,w2,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T := 4389950722111454444
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (52275,4,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s13_QM : List Nat := [1,2,16,256,512,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s13_d_4 : List (List Nat) := [[w0,w37,w2,w3,w30],[w0,w2,w3,w30,w38]]
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 5 [132128]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 18 [5899999589615804896,4068150]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T := 9764515936781633410
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (255,4,[0,1,2],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(65280,4,[2,0,1],true),(255,4,[0,1,2],false),(52428,4,[0,2,3],false),(39321,4,[0,2,3],false),(3855,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,0,1),(2,0,2)]),(2,[]),(1,[(0,0,1)]),(3,[]),(1,[(2,0,2)]),(4,[]),(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,128,256,512,1024,32768]
def s14_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,9,10,6,7,8,1,4,5,11]]
def s14_d_3 : List (List Nat) := [[w18,w3,w17,w30],[w9,w18,w3,w30]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [2048]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w18,w0,w3,w30],[w0,w2,w3,w17,w30],[w9,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 20 [113469745482899473,672258]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 25 [8216257115829952817,125370129973985]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T := 3234759790876175588
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (255,3,[2,1,0],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (61455,5,[0,2,1],false) := mkEqSlice (src := 2) (dst := 3) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(43690,4,[2,1,3],false),(52428,4,[2,3,0],true),(65280,4,[0,1,2],false),(255,3,[2,1,0],false),(61680,3,[0,1,3],false),(61455,5,[0,2,1],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(2,2,0)]),(2,[(0,0,2)]),(3,[]),(2,[(2,0,1)]),(0,[(2,1,2)]),(4,[]),(0,[]),(1,[]),(5,[(0,0,1)]),(2,[]),(5,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,32,64,128,1024,2048,8192]
def s15_QM : List Nat := [1,2,8,16,256,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,3,2,6,8,10,7,12,5,13,4,14,15,16,17],[18,19,20,9,21,22,23,24,25,26,27,28,29,30,31,32],[33,34,35,36,37,38,39,40,41,42,11]]
def s15_d_3 : List (List Nat) := [[w22,w0,w37,w3],[w0,w6,w37,w3],[w39,w37,w40,w3],[w39,w41,w2,w3]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w42,w0,w2,w3,w30],[w43,w0,w2,w3,w30],[w18,w8,w2,w3,w30],[w22,w0,w2,w3,w30],[w8,w0,w1,w2,w30],[w4,w8,w0,w2,w30],[w8,w0,w37,w2,w3],[w44,w8,w0,w2,w3],[w8,w0,w2,w45,w30],[w0,w6,w2,w3,w30],[w9,w0,w1,w2,w30],[w9,w0,w37,w2,w3],[w44,w9,w0,w2,w3],[w9,w0,w2,w45,w30],[w46,w0,w2,w3,w30],[w47,w0,w2,w3,w30],[w1,w2,w11,w3,w30],[w26,w0,w2,w3,w30],[w26,w1,w2,w3,w30],[w26,w2,w3,w30],[w7,w0,w2,w3,w30],[w39,w0,w2,w3,w30],[w39,w2,w3,w30],[w41,w0,w2,w3,w30],[w37,w2,w48,w3],[w39,w0,w37,w2,w3],[w39,w37,w2,w3],[w0,w37,w2,w3,w49],[w41,w0,w37,w2,w3],[w50,w0,w2,w3,w30],[w51,w0,w2,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 45 [1198250052586375185,2355980787456741394,12829385050003415307,2173730]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 31 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w18,w0,w2,w3,w30],[w8,w0,w2,w3,w30],[w9,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w0,w1,w2,w3,w30],[w4,w0,w2,w3,w30],[w0,w37,w2,w3,w30],[w0,w37,w2,w3],[w44,w0,w2,w3],[w0,w2,w45,w3,w30]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 31) (nx := s15_x_4) (decHints s15_P 235 [76599894076817425,3602927056129971995,13020947967539354403,43647619250501301,13525623872334930738,18096640540730936764,8124644027506307296,2383612238402169884,6074230295132115507,2689793862463074833,3485822259843942176,7067895149262283811,72146296328946214,14712066283713267120,6212211445582730517,13844436175623207185,3900658315991677709,36913699]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 10 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 10) (nx := s15_x_5) (decHints s15_P 26 [4284738226255197560,7617130020290122933,4038]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T := 9693583160302274182
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,7],[0,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,128]
def s16_QM : List Nat := [1,8,16,32,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,6,4,5,7,8,9,10,11]]
def s16_d_1 : List (List Nat) := [[w53,w18],[w9,w54],[w4,w55]]
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 3 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w18,w12,w3],[w0,w2,w35],[w53,w0,w2],[w9,w25,w2],[w0,w36,w3],[w54,w0,w3],[w4,w5,w0],[w56,w2,w3],[w55,w2,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 3) (nx := s16_x_1) (decHints s16_P 6 [2232576]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 9 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w18,w0,w2,w3],[w0,w2,w12,w3],[w16,w0,w2,w3],[w13,w0,w2,w3],[w8,w0,w2,w3],[w0,w2,w3,w17],[w9,w0,w2,w3],[w25,w0,w2,w3],[w0,w1,w2,w3],[w0,w2,w3,w29],[w4,w0,w2,w3],[w5,w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 9) (nx := s16_x_2) (decHints s16_P 12 [79663964823808]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 12 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 12) (nx := s16_x_3) (decHints s16_P 12 [205163950584336]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T := 7699021040727911128
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (61680,5,[0,3,1],true) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(65280,4,[0,1,2],false),(13107,4,[0,3,2],false),(52428,4,[0,2,3],false),(61680,5,[0,3,1],true),(43690,4,[1,3,2],false)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(4,[]),(2,[(0,0,2)]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,6,7,9,11,13,14],[0,1,2,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,64,128,512,2048,8192,16384]
def s17_QM : List Nat := [1,2,4,32,256,1024,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 7 7 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2,4,6,5,7]]
def s17_d_5 : List (List Nat) := [[w52,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 16 [6936071474681950720,1]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 1) (nx := s17_x_5) (decHints s17_P 24 [3617023850632782642,268775426]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T := 4462009415677787628
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (50115,4,[1,0,3],false) := mkEqSlice (src := 1) (dst := 2) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,3,2],false),(65280,4,[1,2,0],true),(61680,4,[0,1,3],false),(13107,3,[2,3,0],false),(50115,4,[1,0,3],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(1,0,1)]),(2,[(1,2,0)]),(3,[(2,0,1)]),(2,[(2,2,0)]),(1,[(0,0,2)]),(5,[]),(0,[(0,0,2)]),(1,[(0,2,1)]),(0,[(0,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,256,1024,2048,4096,8192]
def s18_QM : List Nat := [1,2,16,512,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,4,3,14,15,5,16,7,17,18,19,10,6,8],[20,22,25,9,21,11,23,24,26,27,12,13,28]]
def s18_d_3 : List (List Nat) := [[w57,w2,w3,w30],[w2,w3,w58,w30]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w5,w2,w12,w3,w30],[w59,w2,w12,w3,w30],[w2,w12,w45,w3,w30],[w16,w5,w2,w3,w30],[w16,w59,w2,w3,w30],[w16,w2,w45,w3,w30],[w60,w0,w2,w3,w30],[w0,w2,w61,w3,w30],[w5,w0,w2,w45,w30],[w41,w0,w2,w3,w30],[w0,w62,w2,w3,w30],[w59,w0,w2,w45,w3],[w2,w45,w3,w63,w30],[w50,w2,w45,w3,w30],[w0,w2,w3,w64,w30]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 10 [68740585040]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 15 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w2,w12,w3,w30],[w16,w2,w3,w30],[w0,w1,w2,w3,w30],[w5,w0,w2,w3,w30],[w0,w37,w2,w3,w30],[w59,w0,w2,w3,w30],[w0,w2,w45,w3,w30]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 15) (nx := s18_x_4) (decHints s18_P 143 [9790934695850487824,12944351923651244983,3531668271060945716,6566868591257006849,2462135580893458660,1166454753522328987,4302137360224825363,14646879313413091810,1276814135022106147,3513458277150166448,16303637248291812124,65]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 7 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 7) (nx := s18_x_5) (decHints s18_P 26 [5188429349531292929,1163674599426980]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T := 9114861777597660798
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64]
def s19_QM : List Nat := [1,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 3 6 2 4 1365 4095 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s19_d_2 : List (List Nat) := [[w18,w12,w3],[w0,w2,w14],[w0,w2,w19],[w0,w2,w20],[w0,w10,w2],[w8,w2,w17],[w0,w15,w3],[w0,w6,w3],[w0,w36,w3],[w54,w0,w3],[w0,w1,w29],[w65,w2,w3],[w7,w2,w3],[w56,w2,w3],[w55,w2,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 15 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w18,w0,w2,w3],[w0,w2,w12,w3],[w16,w0,w2,w3],[w13,w0,w2,w3],[w8,w0,w2,w3],[w0,w2,w3,w17],[w9,w0,w2,w3],[w25,w0,w2,w3],[w0,w1,w2,w3],[w0,w2,w3,w29],[w4,w0,w2,w3],[w5,w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 15) (nx := s19_x_2) (decHints s19_P 18 [802390081202897664,3877659]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 12 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 12) (nx := s19_x_3) (decHints s19_P 12 [196441185604656]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T := 1997376912291797944
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (61455,5,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (39321,5,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (255,3,[0,2,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(13107,4,[2,3,0],false),(43690,4,[1,2,3],false),(3855,3,[0,3,1],false),(65280,3,[2,1,0],true),(61455,5,[0,1,2],false),(39321,5,[0,2,3],false),(255,3,[0,2,1],false),(61680,3,[3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,0)]),(1,[]),(2,[]),(0,[(0,2,1)]),(3,[]),(4,[(2,0,2)]),(5,[]),(4,[(3,1,2)]),(6,[]),(7,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(4,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,256,512,2048,4096]
def s20_QM : List Nat := [1,2,4,64,1024,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 14 14 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,3,5,7,9,10,6,13,1,8,14,15,16,17,18],[19,20,21,4,22,23,11,12,24,25]]
def s20_d_4 : List (List Nat) := [[w8,w0,w2,w29,w30],[w8,w0,w2,w30,w66],[w9,w5,w0,w2,w30],[w52,w0,w2,w3,w38],[w52,w0,w2,w3,w66],[w34,w59,w0,w2,w3],[w0,w2,w45,w29,w30],[w0,w2,w45,w3,w38],[w50,w0,w2,w3,w30],[w0,w2,w3,w64,w30],[w67,w0,w2,w3,w30],[w68,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 16 [293986534685680016,10]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 12 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w8,w0,w2,w3,w30],[w9,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w34,w0,w2,w3,w30],[w0,w2,w3,w29,w30],[w5,w0,w2,w3,w30],[w0,w2,w3,w30,w38],[w59,w0,w2,w3,w30],[w0,w2,w45,w3,w30],[w0,w2,w3,w30,w66]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 12) (nx := s20_x_4) (decHints s20_P 218 [5922815152218185746,4616789616581808537,7112888133346595076,1330285946020888887,1392937450091714737,12902270946792047424,7007959761812174645,8301654394261343745,194308108867223826,3549754852193738754,7075779206542393649,13042467822779831296,770143784990147333,2486874360950498994,16934380337485887003,9184684082]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 10 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 10) (nx := s20_x_5) (decHints s20_P 24 [1418962712583144464,12365612470534603952,136]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T := 7996826110232522490
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (52428,5,[0,2,3],false) := mkSlice (w := 2) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(42405,4,[0,1,3],false),(43605,4,[0,2,1],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false),(52428,5,[0,2,3],false),(21845,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,2,0)]),(2,[(3,1,0),(0,2,0)]),(0,[]),(3,[]),(3,[(0,0,2)]),(4,[(3,0,1),(3,3,2)]),(4,[(3,0,2),(3,3,1)]),(4,[]),(2,[(3,1,0)]),(4,[(3,0,2)]),(2,[(0,2,0)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(3,[(0,1,2)]),(4,[(0,0,1)]),(5,[]),(4,[(3,0,1)]),(2,[]),(2,[(0,1,0)]),(1,[]),(4,[(0,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14],[0,2,8,12,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384]
def s21_QM : List Nat := [1,4,256,4096,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 22 22 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[4,3,8,0,6,1,9,16,11,22,5,23,18,25,26,24],[10,27,30,31,15,17,2,12,21,28,29,20,38,7,13,14],[19,32,33,34,35,36,37,39]]
def s21_d_2 : List (List Nat) := [[w39,w69,w37]]
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [3]) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w70,w0,w37,w3],[w25,w0,w37,w45],[w69,w0,w37,w3],[w69,w0,w37],[w39,w71,w37,w3],[w72,w48,w3,w30],[w0,w37,w73,w30],[w0,w74,w37,w30],[w41,w0,w37,w45],[w0,w37,w3,w63]]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 6 [2612613859]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 10 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w70,w0,w2,w3,w30],[w8,w0,w37,w3,w30],[w0,w75,w2,w3,w30],[w25,w0,w37,w3,w30],[w25,w0,w2,w45,w30],[w47,w0,w2,w3,w30],[w69,w0,w2,w3,w30],[w69,w0,w2,w30],[w71,w0,w37,w3],[w71,w0,w2,w45,w3],[w72,w0,w37,w3,w30],[w0,w37,w48,w3,w30],[w39,w0,w37,w3,w30],[w76,w0,w37,w3,w30],[w0,w77,w37,w3,w30],[w41,w0,w37,w3,w30],[w0,w37,w45,w3],[w0,w2,w3,w63,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 10) (nx := s21_x_3) (decHints s21_P 67 [3531015670010122385,3828159338219581771,13122288319787125589,9489663549607687861,9478805099120479227,9552136782347]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 18 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w8,w0,w2,w3,w30],[w25,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w71,w0,w2,w3,w30],[w0,w37,w3,w30],[w0,w2,w45,w3,w30]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 18) (nx := s21_x_4) (decHints s21_P 131 [7462472354753714961,1923390403593833233,13455263860104692123,8985891475337493170,2163713570746362646,12737898698438820955,8864690798736736190,9275665667904801536,2358910579217662648,4259024039460215808,16148797434268334256,6414433]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 6 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 6) (nx := s21_x_5) (decHints s21_P 21 [3098559054702416354,121604552050062050]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T := 4385935219746535640
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (255,3,[1,2,0],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (1431655765,6,[2,4,1,3],false) := mkSlice (w := 0) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (983055,3,[1,4,0],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (858980352,3,[0,3,2],true) := mkSlice (w := 16) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (4042260480,4,[1,3,0],true) := mkSlice (w := 20) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (4042264335,7,[0,2,1,3],false) := mkEqSlice (src := 2) (dst := 4) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (1431633920,4,[3,1,2],true) := mkSlice (w := 16) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (2779096485,7,[0,1,4,3],false) := mkEqSlice (src := 0) (dst := 2) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (4027576335,7,[0,2,1,4],false) := mkEqSlice (src := 2) (dst := 3) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_16 : SliceProp true s22_R s22_T (3425946675,7,[1,0,2,4],false) := mkEqSlice (src := 1) (dst := 3) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_17 : SliceProp true s22_R s22_T (2857740885,7,[2,1,4,0],false) := mkEqSlice (src := 0) (dst := 3) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(255,3,[1,2,0],false),(1431655765,6,[2,4,1,3],false),(2863267840,4,[1,2,3],false),(3422604288,4,[0,2,4],false),(2694881440,4,[1,3,4],false),(2852170240,4,[1,2,4],false),(983055,3,[1,4,0],false),(858980352,3,[0,3,2],true),(4042260480,4,[1,3,0],true),(1426085120,4,[2,1,4],false),(4278255360,6,[0,2,1,4],false),(4294901760,6,[3,2,1,0],true),(4042264335,7,[0,2,1,3],false),(1431633920,4,[3,1,2],true),(2779096485,7,[0,1,4,3],false),(4027576335,7,[0,2,1,4],false),(3425946675,7,[1,0,2,4],false),(2857740885,7,[2,1,4,0],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_17
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,2,0)]),(2,[]),(1,[(3,2,0)]),(3,[]),(4,[]),(5,[]),(4,[(0,0,2)]),(3,[(1,0,1)]),(6,[]),(7,[]),(1,[(3,2,0),(3,4,1)]),(1,[(0,2,1),(3,4,3)]),(8,[(2,2,0)]),(5,[(0,0,2)]),(1,[(0,0,3)]),(3,[(2,0,1)]),(9,[]),(8,[]),(10,[(0,1,3)]),(10,[(3,1,3)]),(1,[(0,3,1)]),(11,[(0,1,0)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(5,[(2,0,2)]),(12,[(0,3,1),(2,2,4)]),(5,[(2,1,2)]),(10,[(2,1,3)]),(13,[]),(14,[]),(10,[]),(15,[]),(11,[]),(12,[(0,2,1)]),(16,[(0,2,0)]),(17,[]),(16,[(0,0,3)]),(12,[(0,3,1)]),(16,[]),(12,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,6,7,11,12,13,14,15,16,18,19,20,22,23,26,27,28,29],[0,1,2,5,8,9,10,17,21,24,25,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,64,128,2048,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,67108864,134217728,268435456,536870912]
def s22_QM : List Nat := [1,2,4,32,256,512,1024,131072,2097152,16777216,33554432,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 42 42 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,5,3,6,1,10,7,11,2,8,4,19,32,34,18,30],[46,43,42,14,44,16,45,20,47,48,53,9,22,23,31,50],[33,65,12,13,49,51,52,54,55,67,37,15,17,21,24,25],[26,27,28,29,56,57,58,59,35,60,61,62,63,64,36,66],[68,69,70,71,38,72,39,40,41]]
def s22_d_5 : List (List Nat) := [[w78,w2,w79,w3,w30,w80],[w81,w78,w2,w3,w30,w80],[w51,w2,w3,w63,w30,w80],[w50,w51,w2,w3,w30,w80],[w82,w2,w3,w30,w83,w80],[w84,w82,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [992]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 6 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w23,w2,w3,w30,w80],[w85,w0,w86,w2,w3,w30],[w1,w2,w11,w3,w30,w80],[w26,w1,w2,w3,w30,w80],[w0,w77,w2,w3,w30,w80],[w60,w0,w2,w3,w30,w80],[w0,w87,w2,w3,w30,w80],[w88,w0,w2,w3,w30,w80],[w0,w1,w2,w3,w30,w80],[w0,w2,w89,w3,w30,w80],[w0,w2,w89,w3,w30],[w0,w90,w2,w3,w30,w80],[w86,w2,w79,w3,w30,w80],[w2,w79,w3,w30,w80],[w81,w86,w2,w3,w30,w80],[w78,w0,w86,w2,w3,w30,w80],[w78,w0,w2,w3,w30,w80],[w91,w0,w2,w3,w30,w80],[w0,w92,w2,w3,w30,w80],[w2,w45,w3,w63,w30,w80],[w50,w2,w45,w3,w30,w80],[w51,w0,w2,w45,w3,w30,w80],[w51,w0,w2,w3,w30,w80],[w0,w2,w93,w3,w30,w80],[w94,w0,w2,w3,w30,w80],[w0,w2,w45,w3,w95,w80],[w2,w3,w95,w30,w83,w80],[w84,w2,w3,w95,w30,w80],[w82,w0,w2,w3,w95,w30,w80],[w82,w0,w2,w3,w30,w80],[w96,w0,w2,w3,w30,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 6) (nx := s22_x_5) (decHints s22_P 688 [9378790763053458052,2766107518723754564,3317182673016848898,14161625105777566212,9277665311775417648,3996226575005878307,16145422273558356051,72340172888473619,10394380516563419470,2323892631790487296,9511690875912069168,2306142768193635363,35061244504510722,6435086423708205089,1161524618576401120,648537046108934145,8088537507115904517,360602452040417393,16302476154433045022,2176331594741190144,9572219418052192,2315659595058708514,4469453791292324034,484049149571304967,76807664964871182,11028760618743440016,6774824521590637056,4818940666024106177,2449976949135802946,216279001154322704,3521870846496071747,12734804260026537504,11169231504031113219,1161383363848757435,16145687582779574030,12713943270355640353,1170973150446374924,12734548236435568,3918624511196725259,144132784574038064,12957665557566325566,2162396346489898501,12691179079796318274,382810026454876259,1012665259039524176,8133788119951745601,8133519643810865184,1216096235507945837,6401814854044372993,348384]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 31 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w2,w12,w3,w30,w80],[w13,w0,w2,w3,w30,w80],[w0,w2,w3,w17,w30,w80],[w85,w0,w2,w3,w30,w80],[w0,w1,w2,w3,w30,w80],[w0,w2,w3,w29,w30,w80],[w4,w0,w2,w3,w30,w80],[w5,w0,w2,w3,w30,w80],[w0,w37,w2,w3,w30,w80],[w0,w86,w2,w3,w30,w80],[w97,w0,w2,w3,w30,w80],[w0,w2,w45,w3,w30,w80],[w0,w2,w98,w3,w30,w80],[w0,w2,w3,w95,w30,w80]]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 31) (nx := s22_x_6) (decHints s22_P 839 [16440078334144291812,1216588597417893395,4775471598773866722,16289768551780246046,5639190913407640160,6783284369695838995,5639144605945315908,2171269464152809955,1216643572652454116,338368184228924386,432909622335111970,16361087356113258468,229684553453692417,2542284190284571184,9475998253956218011,1013841545121596291,2677367291198182837,5868599199883401671,2176049309379941137,1233478190941413697,823615449283681811,3761123838597865761,3535802007330624707,1372245702032606659,2167108920753077809,11633091605494437655,3017776986113315348,4186688201237274923,16227561522545171002,2324175441966093145,4791926773388209,77406811255083126,74275317615669265,2469063684997054481,2645618807569898700,2306159808992715953,219527395888792107,923255588728330963,63633140510824209,1156809526737899777,1156901814044721408,72340173069815857,2356028160481104561,4787140519002400,3315247464635764257,5382874481360572843,1373706970785136655,17370121370342207536,1081175141399203872,486444838623949059,3472290787806347778,5411934833729520940,3616958446353523890,13740535390527074818,13596458762399091480,1157543855281807372,63668342601482416,4621733708175187459,2325563041238028066,1540272991470952896,1189221945724043531,7782257578397997840,121912475714123061,76598624557083424,1056801]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 14 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 14) (nx := s22_x_7) (decHints s22_P 40 [4734475395530442676,11307372476473980156,14029481174802045772,17488247860577288123,116687363280]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T := 552262331160725418
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,128,256,512,1024]
def s23_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T := 7997952027319496446
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(61680,4,[3,0,1],true),(50115,4,[0,1,3],false),(65280,4,[0,1,2],false),(52275,5,[0,1,2],false),(42405,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,14],[0,8,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,16384]
def s24_QM : List Nat := [1,256,4096,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 6 6 15 12 4 16 18764998447377 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,6,1,3,4,5,7,8,9]]
def s24_d_3 : List (List Nat) := [[w18,w12,w3,w30]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w18,w0,w2,w3,w30],[w0,w2,w12,w3,w30],[w16,w0,w2,w3,w30],[w13,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 10 [417958277154]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 4 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 4) (nx := s24_x_4) (decHints s24_P 14 [2166759315495491698,992]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T := 557320084649672618
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,24,28),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1347440720,4,[3,1,4],false) := mkSlice (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (2857740885,5,[0,2,1,4],false) := mkEqSlice (src := 0) (dst := 3) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(1347440720,4,[3,1,4],false),(808464432,4,[0,3,4],false),(2857740885,5,[0,2,1,4],false),(4294901760,6,[3,2,1,0],true),(202116108,4,[0,3,4],false),(252645135,6,[0,3,4,1],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(3,[(1,3,0)]),(4,[]),(5,[(1,0,1)]),(1,[]),(3,[(3,3,0)]),(5,[(3,0,1)]),(3,[(3,1,0)]),(3,[]),(5,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,24,25,26],[0,2,4,6,18,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,67108864]
def s25_QM : List Nat := [1,4,16,64,262144,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 12 12 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,4,3,1,2,10,6,7,9,5,8,12,13,11,14]]
def s25_d_6 : List (List Nat) := [[w0,w2,w3,w30,w33,w80],[w71,w0,w2,w3,w30,w80],[w99,w0,w2,w30,w80]]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 74 [2455327251085058096,4891487547802357769,8368882203928630320,1720505929779576896,1375340823702438624,744]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 3 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 3) (nx := s25_x_6) (decHints s25_P 43 [5773644412103974928,12777031370959884289,5919225384980381954]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T := 4385447053763558620
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (61680,4,[1,3,0],true) := mkSlice (w := 4) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (52275,4,[1,0,2],false) := mkEqSlice (src := 1) (dst := 3) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[1,3,0],true),(52275,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192]
def s26_QM : List Nat := [1,2,32,256,512,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s26_d_4 : List (List Nat) := [[w0,w37,w2,w3,w30],[w0,w2,w3,w30,w38]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 5 [132128]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 2 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 2) (nx := s26_x_4) (decHints s26_P 18 [5899999589615804896,4068150]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T := 17949269629584580
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (16711935,6,[0,4,1,2],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(16711935,6,[0,4,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,6,7,10,14,15,16,17,18,19,20,21],[0,1,3,4,5,8,9,11,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,64,128,1024,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s27_QM : List Nat := [1,2,8,16,32,256,512,2048,4096,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [135136]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T := 13744632839234567870
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,128]
def s28_QM : List Nat := [1,64]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 3 6 2 4 1365 4095 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3]]
def s28_d_1 : List (List Nat) := [[w25,w12],[w13,w17]]
set_option maxHeartbeats 0 in
theorem s28_l_1 : LevelN true s28_T 1 s28_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 0) rfl rfl (by decide +kernel)
def s28_x_1 := toC16 s28_d_1
theorem s28_n_1 : 2 = s28_d_1.length := rfl
def s28_d_2 : List (List Nat) := [[w0,w12,w3],[w13,w0,w3],[w0,w2,w17],[w25,w0,w2]]
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 2) (nx := s28_x_1) (decHints s28_P 4 [272]) s28_cfg s28_l_1 s28_n_1 rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 4 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 4) (nx := s28_x_2) (decHints s28_P 4 [12816]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T := 695816759749904808
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(65280,4,[2,0,1],true),(3855,4,[0,1,3],false),(42405,4,[0,1,3],false),(13107,5,[0,2,3],false),(43690,3,[1,2,3],false)]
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
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,0),(1,2,0)]),(1,[(3,0,2)]),(2,[(1,1,0)]),(0,[(2,1,0)]),(3,[(2,0,1),(3,3,2)]),(3,[]),(3,[(0,0,2),(1,3,1)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(0,[(1,2,0)]),(3,[(1,1,2)]),(1,[(3,1,2)]),(1,[]),(2,[]),(0,[(1,1,0)]),(4,[]),(0,[]),(3,[(0,0,2)]),(3,[(3,0,2)]),(3,[(3,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,7,8,11],[0,1,2,4,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,128,256,2048]
def s29_QM : List Nat := [1,2,4,16,64,512,1024,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 20 20 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,3,5,12,4,15,2,9,13,16,0,7,20,23,24,8],[21,22,25,29,17,26,27,28,19,14,18,34,6,10,11,30],[31,32,33,35,36,37]]
def s29_d_2 : List (List Nat) := [[w28,w100,w29]]
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [10]) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 1 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w0,w100,w29,w30],[w0,w100,w29],[w9,w28,w29,w30],[w99,w52,w0,w29],[w0,w101,w29,w30],[w27,w3,w102,w30],[w0,w3,w29,w103],[w0,w104,w3,w29],[w105,w0,w29,w30],[w99,w0,w106,w29]]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 8 [694471229674]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 10 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w2,w3,w107,w30],[w0,w2,w3,w100,w30],[w0,w2,w3,w100],[w9,w0,w29,w30],[w9,w99,w0,w2,w30],[w0,w2,w3,w108,w30],[w52,w0,w3,w29,w30],[w99,w52,w0,w2,w3],[w0,w2,w3,w101,w30],[w71,w0,w3,w29,w30],[w27,w0,w3,w29,w30],[w0,w3,w29,w102,w30],[w109,w0,w3,w29,w30],[w28,w0,w3,w29,w30],[w99,w0,w29,w30],[w0,w3,w106,w29,w30],[w110,w0,w3,w29,w30],[w105,w0,w2,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 10) (nx := s29_x_3) (decHints s29_P 63 [2746639077289865472,2022585085910429926,6980644309493099360,13187291176563619766,8698468484906706619,872887913280]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 18 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,w2,w3,w17,w30],[w9,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w71,w0,w2,w3,w30],[w0,w3,w29,w30],[w99,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 18) (nx := s29_x_4) (decHints s29_P 138 [5423657677103171587,810653503960691892,7735919246995850251,3508500591776171648,5802800475584860475,1997798994280255758,5861804749024000833,5477134586075920561,63766690831035484,14220287860686991475,13491429889921506122,17661761961401]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 6 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 6) (nx := s29_x_5) (decHints s29_P 19 [2502196765052842466,8467851912114]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T := 779134624185977552
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,6,7,9,11],[0,1,2,3,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,64,128,512,2048]
def s30_QM : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [53216]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T := 39400492384385674
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (2779096485,7,[0,1,3,4],false) := mkEqSlice (src := 0) (dst := 2) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (3425946675,6,[0,1,2,4],false) := mkEqSlice (src := 1) (dst := 3) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (2863289685,6,[2,1,0,3],false) := mkEqSlice (src := 0) (dst := 4) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(16711680,3,[2,1,0],true),(3233857728,3,[0,3,4],false),(286331153,5,[2,3,4],false),(13107,3,[3,0,2],false),(2779096485,7,[0,1,3,4],false),(3425946675,6,[0,1,2,4],false),(50529027,3,[0,4,3],false),(2863289685,6,[2,1,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,1),(3,3,2)]),(3,[]),(2,[]),(2,[(0,0,1)]),(4,[(1,1,2)]),(5,[]),(4,[(2,0,2)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(2,[(1,0,1)]),(6,[]),(4,[(3,0,3)]),(4,[(1,0,3)]),(2,[(0,1,2)]),(7,[]),(2,[(1,1,2)]),(2,[(2,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,7,9,11,12,13,14,15,16,17,19,23],[0,2,4,5,6,8,10,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,128,512,2048,4096,8192,16384,32768,65536,131072,524288,8388608]
def s31_QM : List Nat := [1,4,16,32,64,256,1024,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 19 19 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,4,2,3,12,19,6,20,7,8,5,24,25,31,18],[21,9,22,23,26,27,28,29,30,10,11,13,14,15,16,32],[33,17]]
def s31_d_4 : List (List Nat) := [[w0,w3,w30,w111,w38],[w112,w0,w30,w38,w80]]
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 2 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w113,w0,w3,w30,w38,w80],[w0,w98,w3,w30,w38,w80],[w0,w3,w30,w114,w38,w80],[w0,w2,w3,w30,w115],[w0,w2,w3,w30,w111],[w113,w0,w2,w3,w95,w80],[w113,w116,w0,w2,w3,w80],[w0,w2,w3,w30,w117,w80],[w118,w0,w3,w30,w80],[w0,w2,w3,w119,w80],[w120,w0,w2,w3,w80],[w0,w2,w3,w30,w121,w80],[w122,w123,w0,w2,w3,w30],[w0,w2,w30,w124,w80],[w96,w0,w2,w30,w80]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 2) (nx := s31_x_4) (decHints s31_P 30 [1441437768342339936,4616436140051873281,0]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 15 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w3,w30,w38,w80],[w0,w2,w45,w3,w30,w80],[w0,w2,w3,w30,w66,w80],[w113,w0,w2,w3,w30,w80],[w99,w0,w2,w3,w30,w80],[w0,w2,w98,w3,w30,w80],[w0,w2,w3,w30,w80,w125],[w126,w0,w2,w3,w30,w80],[w123,w0,w2,w3,w30,w80],[w0,w2,w3,w95,w30,w80],[w0,w2,w3,w30,w80,w127],[w122,w0,w2,w3,w30,w80],[w116,w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 15) (nx := s31_x_5) (decHints s31_P 312 [2306442320395903250,16144878000232531472,9067675348108721,724517348922374401,12820359690838737214,3530894275658133023,8864562978575430519,12745205660420453456,2378060033249968817,4860229651241623568,1013390940184253203,144396736268349696,12889320688062214160,3463321374813789707,1279305135038914624,1446799100000345619,145025595518697488,73216487943311424,3882173363507692876,16145410230451203072,72673359472821430,16157513245845564933,13105492782983692337,7682]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 13 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 13) (nx := s31_x_6) (decHints s31_P 17 [10050727619699167202,4313265075035777819]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T := 2170205185142300190
def s32_R : List Nat := [0,1,2]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16]
def s32_QM : List Nat := [1,32,64,128]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 15 4 4 16 4369 65535 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,3,4]]
def s32_d_1 : List (List Nat) := [[w12,w3]]
set_option maxHeartbeats 0 in
theorem s32_l_1 : LevelN true s32_T 1 s32_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 0) rfl rfl (by decide +kernel)
def s32_x_1 := toC16 s32_d_1
theorem s32_n_1 : 1 = s32_d_1.length := rfl
def s32_d_2 : List (List Nat) := [[w0,w12,w3],[w2,w12,w3],[w12,w3],[w16,w2,w3],[w13,w0,w3]]
set_option maxHeartbeats 0 in
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := levelStep_fast (nl := 1) (nx := s32_x_1) (decHints s32_P 2 [0]) s32_cfg s32_l_1 s32_n_1 rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 5 = s32_d_2.length := rfl
def s32_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 5) (nx := s32_x_2) (decHints s32_P 5 [274960]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T := 574780672900204538
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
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
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s33_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s33_d_4 : List (List Nat) := [[w52,w0,w2,w3,w30],[w0,w2,w3,w30,w33]]
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 5 [132128]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (decHints s33_P 18 [144171698001813984,1970782]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T := 2893606913523066920
def s34_R : List Nat := [0,1,2]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,32]
def s34_QM : List Nat := [1,2,4,16,64,128]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 63 2 6 64 65 4095 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2,3]]
def s34_d_1 : List (List Nat) := [[w18,w8],[w9,w16]]
set_option maxHeartbeats 0 in
theorem s34_l_1 : LevelN true s34_T 1 s34_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 0) rfl rfl (by decide +kernel)
def s34_x_1 := toC16 s34_d_1
theorem s34_n_1 : 2 = s34_d_1.length := rfl
def s34_d_2 : List (List Nat) := [[w18,w0,w3],[w16,w0,w3],[w8,w0,w2],[w9,w0,w2]]
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 2) (nx := s34_x_1) (decHints s34_P 4 [4112]) s34_cfg s34_l_1 s34_n_1 rfl (by decide +kernel)
def s34_x_2 := toC16 s34_d_2
theorem s34_n_2 : 4 = s34_d_2.length := rfl
def s34_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 4) (nx := s34_x_2) (decHints s34_P 4 [12816]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T := 770127287490185904
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s35_B s2_B s2_L (by decide +kernel)
def s35_Z : List SliceD := [(39321,4,[0,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(1,[(1,0,1)]),(3,[]),(1,[(2,0,1)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,128,512,2048]
def s35_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,0,2,4,13,9,10,11,12,3,5,6,7,8,14,15],[16,17,18,19]]
def s35_d_3 : List (List Nat) := [[w128,w0,w2,w3],[w50,w2,w3,w30],[w129,w2,w3,w30],[w113,w99,w0,w2]]
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 4 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w8,w0,w2,w3,w30],[w0,w2,w3,w17,w30],[w9,w0,w2,w3,w30],[w25,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w0,w2,w3,w30,w33],[w0,w2,w45,w3,w30],[w0,w2,w3,w30,w66],[w113,w0,w2,w3,w30],[w99,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 4) (nx := s35_x_3) (decHints s35_P 34 [1301744807430951425,146419932775756208,262722]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 10 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 10) (nx := s35_x_4) (decHints s35_P 25 [3696113101591942400,8893302004944753376,139]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T := 9849522676848167088
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [16,32,128,2048,32768]
def s36_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[2,0,1,3]]
def s36_d_3 : List (List Nat) := [[w18,w2,w3,w30],[w113,w0,w2,w30]]
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 2 = s36_d_3.length := rfl
def s36_d_4 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 2) (nx := s36_x_3) (decHints s36_P 4 [12816]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T := 1932073721247308496
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (13107,4,[3,2,0],false) := mkSlice (w := 0) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s37_B s7_B s7_L (by decide +kernel)
def s37_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[3,2,0],false),(65280,4,[0,1,2],false),(43690,4,[1,3,2],false),(61680,3,[3,0,1],true)]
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
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,2,0)]),(3,[(0,0,2)]),(2,[(0,1,2)]),(3,[(3,0,2)]),(2,[(3,1,2)]),(1,[(3,1,0)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,64,128,512,2048,4096]
def s37_QM : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,2,4,3,13,14,15,16,17,8,10,18,19,22,23],[24,9,25,11,26,5,20,21,6,7,27,28,12]]
def s37_d_3 : List (List Nat) := [[w0,w130,w3,w30],[w0,w131,w3,w30]]
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 2 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w132,w0,w2,w3,w30],[w70,w0,w2,w3,w30],[w8,w52,w2,w3,w30],[w8,w0,w1,w3,w30],[w5,w8,w0,w3,w30],[w0,w2,w3,w100,w30],[w52,w0,w133,w3,w30],[w46,w52,w0,w3,w30],[w47,w0,w2,w3,w30],[w52,w0,w1,w3,w30],[w5,w52,w0,w3,w30],[w52,w0,w2,w45,w3],[w0,w1,w45,w3,w30],[w5,w0,w45,w3,w30],[w50,w0,w2,w3,w30],[w105,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 2) (nx := s37_x_3) (decHints s37_P 12 [70786699235856]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 16 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w8,w0,w2,w3,w30],[w9,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w0,w1,w3,w30],[w5,w0,w3,w30],[w0,w2,w45,w3,w30],[w99,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 16) (nx := s37_x_4) (decHints s37_P 145 [4847107011152707907,4904755208640501831,2464329104900600355,5526819517982704305,16954710372026669890,7756247713680795058,4468533142233353738,13308335569893932545,1322738551477713328,4841899779476140048,3616989816455106756,237183427]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 7 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 7) (nx := s37_x_5) (decHints s37_P 26 [1189304513052610561,47425481933200]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T := 1939392182312639210
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s38_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s38_B s32_B s32_L (by decide +kernel)
def s38_Z : List SliceD := [(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(61680,4,[0,1,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s38_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,2]]
def s38_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 9 [1093043712039904]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 6 := lowSearch s38_B s38_l_5 (by decide +kernel)

def s39_T := 2011450875878972394
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s39_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s39_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s39_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s39_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (43605,4,[1,0,2],false) := mkEqSlice (src := 0) (dst := 3) s39_B s12_B s12_L (by decide +kernel)
def s39_Z : List SliceD := [(61680,4,[0,1,3],false),(52428,3,[0,2,3],false),(21845,4,[2,3,1],false),(42405,4,[0,1,3],false),(13107,4,[0,3,2],false),(65280,3,[2,1,0],true),(43605,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(0,2,0)]),(3,[]),(4,[(0,0,2)]),(0,[(3,0,1)]),(2,[(2,0,1)]),(4,[(0,2,1)]),(2,[]),(4,[]),(0,[]),(5,[]),(6,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,5,6,7,8,9,11,12],[0,2,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,8,32,64,128,256,512,2048,4096]
def s39_QM : List Nat := [1,4,16,1024,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 13 13 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[1,0,2,8,9,4,11,10,3,5,7,14,15,16,6,13],[21,22,23,17,18,19,20,24,26,27,12,31,32,36,41,42],[25,28,29,30,33,34,35,37,38,39,40,43,44]]
def s39_d_3 : List (List Nat) := [[w35,w11,w12,w30],[w0,w35,w134,w30],[w12,w3,w63,w30],[w135,w12,w3,w30]]
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [1]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 4 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w0,w2,w35,w3,w30],[w0,w2,w35,w30],[w0,w2,w134,w3,w30],[w0,w35,w12,w3,w30],[w0,w35,w12,w30],[w53,w0,w12,w30],[w0,w134,w12,w3,w30],[w136,w0,w12,w3,w30],[w0,w12,w45,w3,w30],[w113,w0,w12,w3,w30],[w13,w0,w45,w3,w30],[w113,w13,w0,w3,w30],[w0,w75,w2,w3,w30],[w25,w0,w2,w45,w30],[w0,w2,w45,w3,w33],[w0,w2,w137,w3,w30],[w69,w0,w2,w3,w30],[w69,w0,w2,w30],[w71,w0,w2,w45,w3],[w113,w71,w0,w2,w3],[w0,w56,w2,w3,w30],[w0,w2,w61,w3,w30],[w138,w0,w2,w3,w30],[w0,w2,w45,w3,w38],[w0,w2,w139,w3,w30],[w0,w2,w139,w30],[w0,w140,w2,w3,w30],[w0,w62,w2,w3,w30],[w59,w0,w2,w45,w3],[w113,w59,w0,w2,w3],[w0,w2,w3,w63,w30],[w0,w135,w2,w3,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 4) (nx := s39_x_3) (decHints s39_P 57 [12889583956428718561,10452870197194850836,12948431854840250544,11610291521942847763,535323]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 32 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w2,w12,w3,w30],[w0,w12,w3,w30],[w13,w0,w3,w30],[w25,w0,w2,w3,w30],[w0,w2,w3,w30,w33],[w71,w0,w2,w3,w30],[w5,w0,w2,w3,w30],[w0,w2,w3,w30,w38],[w59,w0,w2,w3,w30],[w0,w2,w45,w3,w30],[w113,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 32) (nx := s39_x_4) (decHints s39_P 254 [77687166674677762,1947543027797984260,12908199569036357728,6560531530843756722,2617810026034828977,9302690357716394793,1302159714750178560,12704749339329902555,9583751687978445934,2536134378811126267,5769428452054713126,2594144857983991904,13892587535361686528,1009385484372152349,14106432936438987793,14897264911605806516,1015389929269645392,1258281128974688615,1606766671089617771,113]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 11 = s39_d_5.length := rfl
def s39_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 11) (nx := s39_x_5) (decHints s39_P 26 [12910473443403674803,13093295946202389304,490358]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T := 12456020733192875228
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s40_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s40_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s40_B s7_B s7_L (by decide +kernel)
def s40_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(65280,3,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,3,4,6,7,10,11,13,15],[0,1,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [4,8,16,64,128,1024,2048,8192,32768]
def s40_QM : List Nat := [1,2,32,256,512,4096,16384]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[1,2,0,3,4]]
def s40_d_4 : List (List Nat) := [[w71,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [2]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 1 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 1) (nx := s40_x_4) (decHints s40_P 18 [16159533462109422082,15893]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T := 543803650767321738
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s41_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (1145324612,4,[3,2,4],false) := mkSlice (w := 2) s41_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (286331153,4,[3,4,2],false) := mkSlice (w := 0) s41_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s41_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s41_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (16711680,3,[2,1,0],true) := mkSlice (w := 16) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (252641280,4,[1,0,3],true) := mkSlice (w := 16) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (1431655765,6,[3,1,4,2],false) := mkSlice (w := 0) s41_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s41_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_10 : SliceProp true s41_R s41_T (2863289685,7,[2,1,0,3],false) := mkEqSlice (src := 0) (dst := 4) s41_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_11 : SliceProp true s41_R s41_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_12 : SliceProp true s41_R s41_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s41_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_13 : SliceProp true s41_R s41_T (252645135,6,[0,4,3,1],false) := mkSlice (w := 0) s41_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_14 : SliceProp true s41_R s41_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_15 : SliceProp true s41_R s41_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s41_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_16 : SliceProp true s41_R s41_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_17 : SliceProp true s41_R s41_T (251662080,4,[0,4,1],false) := mkSlice (w := 8) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_18 : SliceProp true s41_R s41_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s41_B s40_B s40_L (by decide +kernel)
def s41_Z : List SliceD := [(4278255360,6,[0,1,2,4],false),(2694881440,3,[1,3,4],false),(1145324612,4,[3,2,4],false),(286331153,4,[3,4,2],false),(13107,3,[3,0,2],false),(3435921408,4,[0,2,3],false),(16711680,3,[2,1,0],true),(252641280,4,[1,0,3],true),(1431655765,6,[3,1,4,2],false),(2863311530,5,[4,3,2,1],true),(2863289685,7,[2,1,0,3],false),(3435973836,6,[0,2,3,4],false),(2576980377,7,[0,2,3,4],false),(252645135,6,[0,4,3,1],false),(202116108,4,[0,3,4],false),(3422604288,4,[0,2,4],false),(855651072,4,[0,2,4],false),(251662080,4,[0,4,1],false),(4294901760,6,[3,2,1,0],true)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_18
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[]),(2,[(0,1,0)]),(3,[]),(3,[(0,2,0)]),(4,[]),(5,[]),(6,[]),(0,[(2,0,2)]),(7,[]),(8,[]),(9,[]),(2,[]),(10,[]),(11,[]),(12,[]),(13,[(3,0,2)]),(14,[]),(15,[]),(16,[]),(17,[]),(8,[(3,3,0)]),(8,[(3,3,2)]),(8,[(0,0,2)]),(18,[]),(10,[(0,3,2)]),(13,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,3,7,9,11,12,13,14,15,16,17,19,23,24,25,26],[0,2,4,5,6,8,10,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,8,128,512,2048,4096,8192,16384,32768,65536,131072,524288,8388608,16777216,33554432,67108864]
def s41_QM : List Nat := [1,4,16,32,64,256,1024,262144,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 29 29 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[5,3,0,8,7,11,1,9,13,4,12,16,20,26,14,19],[21,32,28,29,15,30,33,17,31,22,25,34,35,36,2,6],[10,18,23,24,27]]
def s41_d_5 : List (List Nat) := [[w141,w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 1 [2]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 1 = s41_d_5.length := rfl
def s41_d_6 : List (List Nat) := [[w0,w2,w3,w107,w30,w80],[w0,w2,w3,w17,w95,w30,w80],[w0,w2,w3,w101,w30,w80],[w142,w0,w2,w3,w30,w80],[w123,w0,w2,w3,w95,w30],[w0,w2,w3,w95,w30,w83,w80],[w0,w2,w3,w95,w30,w124,w80],[w0,w2,w3,w30,w124,w80]]
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 1) (nx := s41_x_5) (decHints s41_P 132 [10419377793939934818,3694659653253614736,16231860468979865204,103979788238135584,8133784136657748258,2612336561773416769,2563696302882098754,10452887798627518228,1302123244752593265,35]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 8 = s41_d_6.length := rfl
def s41_d_7 : List (List Nat) := [[w0,w2,w3,w17,w30,w80],[w71,w0,w2,w3,w30,w80],[w4,w0,w2,w3,w30,w80],[w0,w37,w2,w3,w30,w80],[w0,w86,w2,w3,w30,w80],[w99,w0,w2,w3,w30,w80],[w123,w0,w2,w3,w30,w80],[w0,w2,w3,w95,w30,w80]]
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 8) (nx := s41_x_6) (decHints s41_P 487 [6130824150140387744,13047967163292393056,5781326711879831555,13264531463417631664,9310402348730966632,1203455063551792811,2672919026263066627,16213250815919882528,2571854523382243362,2409826152323510302,1369408751357985054,12682470807763554816,72340180891078660,6115900389953900545,16347508315585069393,5827687664775732737,2440980745029550594,2608501049356640318,16154658364165464862,3459659529173606432,3694558198269752032,12686666641930728260,8552657978675376436,16297986853484327699,16292705253702703041,1663286374447936945,1387126380848746978,4995075100256702531,1449791345686418517,5859715503050789907,4923344462818776385,18122696307346461747,3790978839176161344,12988911513349915700,7729675327642907713,2534317345174839890,140126]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 8 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 8) (nx := s41_x_7) (decHints s41_P 40 [12838209652391649466,12735529624415120298,2859982235513172518,3108259734805262530,2]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T := 264266520285863168
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,24,28),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (252645135,7,[0,3,4,1],false) := mkSlice (w := 0) s42_B s15_B s15_L (by decide +kernel)
def s42_Z : List SliceD := [(252645135,7,[0,3,4,1],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[8,10,11,12,14,15,17,19,21,23,24,25],[0,1,2,3,4,5,6,7,9,13,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [256,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def s42_QM : List Nat := [1,2,4,8,16,32,64,128,512,8192,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_7 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [126944]) s42_cfg (LevelN_nil true s42_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T := 168791304239033036
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (252645135,7,[0,3,1,4],false) := mkSlice (w := 0) s43_B s20_B s20_L (by decide +kernel)
def s43_Z : List SliceD := [(252645135,7,[0,3,1,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,3,6,7,9,11,13,15,16,17,18,20,22,25],[0,1,4,5,8,10,12,14,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [4,8,64,128,512,2048,8192,32768,65536,131072,262144,1048576,4194304,33554432]
def s43_QM : List Nat := [1,2,16,32,256,1024,4096,16384,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_7 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [118752]) s43_cfg (LevelN_nil true s43_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 8 := lowSearch s43_B s43_l_7 (by decide +kernel)

def s44_T := 552460243253771178
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,24,28),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (858980352,3,[0,3,2],false) := mkSlice (w := 16) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (4278255360,6,[4,2,1,0],true) := mkSlice (w := 8) s44_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s44_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (2779096485,6,[1,0,3,4],false) := mkEqSlice (src := 0) (dst := 2) s44_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (1426085120,3,[2,1,4],true) := mkSlice (w := 8) s44_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s44_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (2863289685,5,[0,2,1,3],false) := mkEqSlice (src := 0) (dst := 4) s44_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (252641280,4,[0,3,1],false) := mkSlice (w := 16) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SliceProp true s44_R s44_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) s44_B s11_B s11_L (by decide +kernel)
def s44_Z : List SliceD := [(858980352,3,[0,3,2],false),(4278255360,6,[4,2,1,0],true),(202116108,4,[0,3,4],false),(2779096485,6,[1,0,3,4],false),(1426085120,3,[2,1,4],true),(3435921408,4,[0,2,3],false),(2863289685,5,[0,2,1,3],false),(252641280,4,[0,3,1],false),(252645135,6,[0,3,4,1],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,3,0),(3,4,2)]),(1,[(3,2,3)]),(2,[]),(3,[]),(1,[(0,3,2)]),(1,[(3,3,2)]),(1,[(0,3,0)]),(4,[]),(1,[(3,3,0)]),(5,[]),(6,[]),(7,[]),(1,[(3,1,0)]),(8,[]),(1,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,3,5,7,8,9,11,12,13,15,17,19,21,23,24,25,26],[0,2,4,6,10,14,16,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [2,8,32,128,256,512,2048,4096,8192,32768,131072,524288,2097152,8388608,16777216,33554432,67108864]
def s44_QM : List Nat := [1,4,16,64,1024,16384,65536,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 16 16 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0,3,10,12,1,2,7,9,15,13,8,5,6,4,14,11],[16,17,18,19,20]]
def s44_d_5 : List (List Nat) := [[w143,w0,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 8 [17180803296]) s44_cfg (LevelN_nil true s44_T 4) rfl rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 1 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[w18,w0,w2,w3,w30,w80],[w13,w0,w2,w3,w30,w80],[w144,w0,w2,w3,w30,w80],[w85,w0,w2,w3,w30,w80],[w123,w0,w2,w30,w80]]
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 1) (nx := s44_x_5) (decHints s44_P 148 [12700169641605062736,4515741734870528,1157671463569850545,79687110558330944,1233425203400343568,47189133728885520,12745504568593489514,12008642184790235908,1225510674434519200,2202278913258699056,658053452937568258,544]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 5 = s44_d_6.length := rfl
def s44_d_7 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 5) (nx := s44_x_6) (decHints s44_P 46 [9608450367979983195,2888312050886058619,1313670359420703009,23661676979]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 8 := lowSearch s44_B s44_l_7 (by decide +kernel)

def s45_T := 7787471494163114
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,17,21),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s45_B s23_B s23_L (by decide +kernel)
def s45_Z : List SliceD := [(858993459,5,[0,2,3,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,19,20],[0,2,4,6,8,10,12,14,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,524288,1048576]
def s45_QM : List Nat := [1,4,16,64,256,1024,4096,16384,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_5 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 2 [3040]) s45_cfg (LevelN_nil true s45_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 6 := lowSearch s45_B s45_l_5 (by decide +kernel)

def s46_T := 1941081057943100144
def s46_R : List Nat := [0,1,2,3]
def s46_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s46_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s46_B s2_B s2_L (by decide +kernel)
def s46_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[0,1,2],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [16,32,64,128,512,2048,4096]
def s46_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s46_d_3 : List (List Nat) := [[w0,w2,w3,w107]]
set_option maxHeartbeats 0 in
theorem s46_l_3 : LevelN true s46_T 3 s46_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 1 [4]) s46_cfg (LevelN_nil true s46_T 2) rfl rfl (by decide +kernel)
def s46_x_3 := toC16 s46_d_3
theorem s46_n_3 : 1 = s46_d_3.length := rfl
def s46_d_4 : List (List Nat) := [[w8,w0,w2,w3,w30],[w0,w2,w3,w17,w30],[w9,w0,w2,w3,w30],[w25,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := levelStep_fast (nl := 1) (nx := s46_x_3) (decHints s46_P 12 [2619949983008]) s46_cfg s46_l_3 s46_n_3 rfl (by decide +kernel)
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 4 = s46_d_4.length := rfl
def s46_d_5 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := levelStep_fast (nl := 4) (nx := s46_x_4) (decHints s46_P 18 [3315216543158313696,31530498]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 6 := lowSearch s46_B s46_l_5 (by decide +kernel)

def s47_T := 557301392951996074
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,24,28),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (4294901760,6,[3,2,1,0],true) := mkSlice (w := 16) s47_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_1 : SliceProp true s47_R s47_T (252645135,7,[0,3,4,1],false) := mkSlice (w := 0) s47_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_2 : SliceProp true s47_R s47_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s47_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_3 : SliceProp true s47_R s47_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) s47_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_4 : SliceProp true s47_R s47_T (1347440720,5,[1,3,4],false) := mkSlice (w := 4) s47_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_5 : SliceProp true s47_R s47_T (251662080,5,[0,1,4],false) := mkSlice (w := 8) s47_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_6 : SliceProp true s47_R s47_T (808464432,3,[0,4,3],false) := mkSlice (w := 4) s47_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_7 : SliceProp true s47_R s47_T (2857740885,5,[0,2,1,4],false) := mkEqSlice (src := 0) (dst := 3) s47_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_8 : SliceProp true s47_R s47_T (2863289685,6,[1,2,0,3],false) := mkEqSlice (src := 0) (dst := 4) s47_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_9 : SliceProp true s47_R s47_T (1426085120,3,[1,4,2],false) := mkSlice (w := 8) s47_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_10 : SliceProp true s47_R s47_T (1431633920,3,[2,1,3],true) := mkSlice (w := 16) s47_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_11 : SliceProp true s47_R s47_T (252641280,4,[1,0,3],true) := mkSlice (w := 16) s47_B s9_B s9_L (by decide +kernel)
def s47_Z : List SliceD := [(4294901760,6,[3,2,1,0],true),(252645135,7,[0,3,4,1],false),(3435921408,4,[0,2,3],false),(855651072,3,[0,4,2],false),(1347440720,5,[1,3,4],false),(251662080,5,[0,1,4],false),(808464432,3,[0,4,3],false),(2857740885,5,[0,2,1,4],false),(2863289685,6,[1,2,0,3],false),(1426085120,3,[1,4,2],false),(1431633920,3,[2,1,3],true),(252641280,4,[1,0,3],true)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_11
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,3,0),(3,4,2)]),(0,[(3,3,2),(0,2,0)]),(1,[(3,0,3),(3,4,2),(0,3,1)]),(1,[(0,3,1),(3,3,2),(1,5,0),(0,1,2)]),(2,[(0,1,2)]),(2,[]),(3,[]),(4,[]),(1,[(3,0,3),(3,3,2),(3,5,1)]),(1,[(0,3,1),(3,3,2),(1,5,0)]),(5,[(3,1,2),(1,3,0)]),(5,[(1,1,2)]),(1,[(0,3,1),(3,3,2),(0,1,2)]),(4,[(0,0,1)]),(6,[]),(1,[(0,3,1),(0,1,2),(2,3,5)]),(0,[(3,1,0)]),(4,[(3,0,2)]),(7,[]),(4,[(0,1,2),(3,3,0)]),(1,[(0,1,2),(3,0,4),(3,5,3)]),(5,[(2,0,1)]),(1,[(1,0,3),(0,3,1)]),(1,[(1,0,3),(0,4,1)]),(8,[]),(1,[(3,0,3),(0,4,1)]),(1,[(3,0,3),(3,4,1)]),(4,[(3,0,1)]),(1,[(3,0,3),(3,4,2)]),(1,[(3,0,3),(0,3,1)]),(4,[(1,0,2)]),(1,[(3,0,3),(3,3,2)]),(4,[(3,1,0)]),(1,[(3,0,1),(3,4,3)]),(1,[(3,0,1),(3,4,2)]),(4,[(3,1,2)]),(5,[(0,0,2)]),(9,[]),(4,[(0,1,2)]),(0,[(3,3,0)]),(5,[]),(4,[(3,2,1)]),(1,[(3,0,2),(3,4,1)]),(0,[(0,3,0)]),(10,[]),(1,[(3,0,2),(0,3,1)]),(8,[(0,3,2)]),(5,[(3,0,2)]),(1,[(0,3,1),(1,0,4)]),(5,[(1,0,1)]),(1,[(0,3,1),(3,4,2)]),(5,[(3,1,2)]),(1,[(0,3,1),(0,3,2)]),(1,[(0,3,1),(3,3,2)]),(4,[(0,0,2)]),(1,[(3,3,2),(1,4,0)]),(1,[(3,3,2),(3,4,1)]),(2,[(3,1,2)]),(11,[]),(1,[(0,1,2),(1,0,4)]),(1,[(0,1,2),(0,3,4)]),(1,[(0,1,2),(2,3,4)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(3,0,2)]),(0,[]),(1,[(0,3,1)]),(1,[(0,3,2)]),(1,[(3,3,2)]),(1,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,16,17,19,20,21,23,24,25,26],[0,2,4,6,8,12,18,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [2,8,32,128,512,1024,2048,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,67108864]
def s47_QM : List Nat := [1,4,16,64,256,4096,262144,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 70 70 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[5,7,6,4,11,0,40,2,38,13,1,17,10,24,18,16],[51,70,14,9,65,72,71,78,77,80,73,75,76,79,37,74],[47,22,39,89,92,96,27,84,85,86,88,52,95,97,98,104],[105,58,59,3,8,28,31,82,83,36,87,41,43,44,48,90],[91,93,94,99,54,100,101,57,107,108,23,25,29,81,34,35],[42,46,50,55,102,103,106,109,110,63,64,69,12,15,19,20],[21,26,30,32,33,45,49,53,56,60,61,62,66,67,68,111],[112,113]]
def s47_d_3 : List (List Nat) := [[w142,w145,w37,w95]]
set_option maxHeartbeats 0 in
theorem s47_l_3 : LevelN true s47_T 3 s47_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 0 []) s47_cfg (LevelN_nil true s47_T 2) rfl rfl (by decide +kernel)
def s47_x_3 := toC16 s47_d_3
theorem s47_n_3 : 1 = s47_d_3.length := rfl
def s47_d_4 : List (List Nat) := [[w97,w76,w0,w3,w95],[w0,w146,w37,w3,w95],[w71,w145,w2,w3,w95],[w85,w2,w48,w3,w95],[w97,w0,w48,w3,w95],[w0,w145,w37,w3,w95],[w147,w145,w37,w3,w80],[w145,w37,w3,w95],[w142,w97,w0,w37,w95],[w148,w145,w2,w3,w95],[w142,w145,w2,w95,w30]]
set_option maxHeartbeats 0 in
theorem s47_l_4 : LevelN true s47_T 4 s47_d_4 := levelStep_fast (nl := 1) (nx := s47_x_3) (decHints s47_P 8 [117882737973157]) s47_cfg s47_l_3 s47_n_3 rfl (by decide +kernel)
def s47_x_4 := toC16 s47_d_4
theorem s47_n_4 : 11 = s47_d_4.length := rfl
def s47_d_5 : List (List Nat) := [[w97,w76,w0,w3,w30,w80],[w76,w0,w2,w3,w95,w80],[w0,w149,w2,w3,w30,w80],[w97,w0,w150,w3,w30,w80],[w151,w0,w2,w3,w30,w80],[w0,w146,w37,w3,w30,w80],[w0,w146,w2,w3,w95,w30],[w152,w13,w0,w3,w30,w80],[w13,w0,w37,w3,w95,w80],[w13,w0,w153,w3,w30,w80],[w97,w13,w0,w3,w95,w30],[w0,w2,w3,w30,w154,w80],[w13,w2,w3,w30,w83,w80],[w155,w0,w2,w3,w30,w80],[w156,w0,w2,w3,w95,w80],[w71,w145,w2,w3,w30,w80],[w97,w71,w0,w2,w3,w95],[w71,w2,w3,w95,w83,w80],[w85,w2,w48,w3,w30,w80],[w85,w0,w37,w2,w3,w95],[w0,w86,w48,w3,w30,w80],[w97,w0,w48,w3,w30,w80],[w0,w2,w48,w3,w95,w80],[w152,w0,w37,w2,w3,w95],[w0,w145,w37,w3,w30,w80],[w145,w37,w3,w30,w80],[w97,w0,w37,w3,w95],[w0,w37,w2,w157,w80],[w82,w0,w37,w3,w95,w80],[w142,w0,w37,w2,w95,w80],[w0,w147,w2,w3,w30,w80],[w0,w145,w2,w3,w95,w30],[w147,w145,w2,w3,w30,w80],[w148,w145,w2,w3,w30,w80],[w99,w145,w2,w30,w80],[w145,w2,w3,w95,w30],[w0,w2,w158,w3,w30,w80],[w82,w97,w0,w3,w95,w30],[w142,w97,w0,w2,w95,w30],[w159,w0,w3,w95,w30,w80],[w0,w160,w2,w3,w30,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 11) (nx := s47_x_4) (decHints s47_P 126 [13483983406864488117,3697862575577021207,1131929266409525621,12808457999773027579,13448233203256578865,4903872097050876833,3788594993829426368,8227869206363824915,3178429366052631732,15788215959005737867,16948639806087961344,24686437785124020]) s47_cfg s47_l_4 s47_n_4 rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 41 = s47_d_5.length := rfl
def s47_d_6 : List (List Nat) := [[w0,w37,w12,w3,w30,w80],[w0,w2,w134,w3,w30,w80],[w76,w0,w2,w3,w30,w80],[w0,w150,w2,w3,w30,w80],[w13,w0,w146,w2,w3,w30,w80],[w0,w146,w2,w3,w30,w80],[w13,w0,w37,w3,w30,w80],[w59,w13,w0,w3,w30,w80],[w13,w0,w86,w3,w30,w80],[w97,w13,w0,w3,w30,w80],[w13,w0,w2,w3,w95,w30,w80],[w156,w0,w2,w3,w30,w80],[w0,w161,w2,w3,w30,w80],[w71,w0,w86,w2,w3,w30,w80],[w97,w71,w0,w2,w3,w30,w80],[w71,w0,w2,w3,w95,w80],[w143,w0,w2,w3,w30,w80],[w162,w0,w2,w3,w30,w80],[w85,w0,w37,w2,w3,w30,w80],[w85,w0,w2,w3,w95,w30],[w0,w37,w2,w48,w3,w30,w80],[w0,w2,w48,w3,w30,w80],[w0,w90,w2,w3,w30,w80],[w152,w0,w37,w2,w3,w30,w80],[w152,w0,w2,w3,w30,w80],[w0,w37,w86,w3,w30,w80],[w97,w0,w37,w3,w30,w80],[w123,w0,w37,w2,w30,w80],[w0,w37,w2,w3,w95,w80],[w0,w140,w2,w3,w30,w80],[w99,w0,w86,w2,w30,w80],[w0,w145,w2,w3,w30,w80],[w145,w2,w3,w30,w80],[w0,w153,w2,w3,w30,w80],[w99,w97,w0,w2,w30,w80],[w97,w0,w2,w3,w95,w30],[w0,w2,w157,w30,w80],[w0,w2,w3,w95,w30,w83,w80],[w0,w2,w3,w30,w83,w80],[w163,w0,w2,w3,w95,w30,w80],[w0,w90,w2,w3,w95,w30,w80],[w82,w0,w2,w3,w95,w30,w80],[w82,w0,w2,w3,w30,w80],[w142,w0,w2,w95,w30,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 41) (nx := s47_x_5) (decHints s47_P 1064 [2368949552191308305,2490805095445743872,3706769257308106905,2164435986744411472,2500994101581128338,2531043587368362603,6173065583624663611,10621707294323170,12250816959827018250,5486135798296432651,8849697215453596674,2453421801222308288,1293234246468610593,9572360236637991,3459366152875225090,3472879288420991747,8282366151602872490,7724517974850015456,2371989679167395323,129790770917614111,2464102384124283650,15371383878482792743,8904445655349625597,8228959095027401420,2247845642129184529,2464364955678224884,5675497730998484019,4347447076189948852,9784191994676387793,5125678185139470404,2306409472455934434,13191450347489464322,17662901138805298099,17442706403548798720,633370511012932384,1301296342213148958,6666952289412453919,10512018296194080776,1099145641529522958,17488975657286701429,1347336024429230384,2368932123688051202,1112936673391562754,3968076119645301526,411831979462369285,3625450614635300272,947919774056338691,2540276606890598434,13043870613621378563,13860672671349667256,10449526933952204810,3747845156913844369,16161379241126642144,16155485218912142161,3467780575585532609,16316865819587060254,2385535621136405761,10444438038656824187,3473157443387962850,1953167555208907523,1112695885932437724,9363107802824028714,831762542095171595,11574798262936242955,12263354775834210314,21703857482627251,1954298401219731626,231673079959568443,6601664581621461077,5425483715836580320,5409116770613838065,13092158395949131188,15784840397424053029,13740728894913523205,48513807639514821,16227335003749355355,7220068683592045367,3949909981063418595,9549836967743292995,12746225884315387201,8162729827995165362,17304329661677293953,3712593627542778305,4613151150926930011,15128290381848853762,16155897449903751698,2462908382718207313,9331755600297649152,18162871890928487182,12746395634634110592,17588]) s47_cfg s47_l_5 s47_n_5 rfl (by decide +kernel)
def s47_x_6 := toC16 s47_d_6
theorem s47_n_6 : 44 = s47_d_6.length := rfl
def s47_d_7 : List (List Nat) := [[w0,w2,w12,w3,w30,w80],[w13,w0,w2,w3,w30,w80],[w71,w0,w2,w3,w30,w80],[w85,w0,w2,w3,w30,w80],[w0,w37,w2,w3,w30,w80],[w59,w0,w2,w3,w30,w80],[w0,w86,w2,w3,w30,w80],[w97,w0,w2,w3,w30,w80],[w99,w0,w2,w30,w80],[w123,w0,w2,w30,w80],[w0,w2,w3,w95,w30,w80]]
set_option maxHeartbeats 0 in
theorem s47_l_7 : LevelN true s47_T 7 s47_d_7 := levelStep_fast (nl := 44) (nx := s47_x_6) (decHints s47_P 686 [229787004108288016,217134867941625347,12682998580944888579,1166485287014236219,229930090645819455,12331103311072662046,14177859578027459138,77162493399400736,12691174673997635870,1310018707017222925,4692766965361417998,2446510382291530673,15258260424868739297,8997457884750319132,15880221575889407100,12817292003415312324,3117251865043934914,1157672004992754173,2242531894280306704,12684610112804822830,12331301147463722441,7073265590237948674,4905010716562407433,2814574884101562592,1009317453110501408,5063948279078110380,15234849592676358,220679681098135567,216225765639192640,442122747162974979,234433677436846131,16155256718381809891,216929259049976624,2958598304202345219,1153837261162483154,3521867908503945219,217017414010916912,3675114281640279821,10519017907508424928,13792480068701699,3521878813425532980,918934103862198320,217021244363702323,845844622911472387,1153825100767887437,1109089053030880894,207522599412217018,4472075946557390352,9655888223053992192,16212130830573955840,638495630032641816,11300077373816942747,7206839125619785472,4721571510350360800,452064507504882052,4674806843172756352,4]) s47_cfg s47_l_6 s47_n_6 rfl (by decide +kernel)
def s47_x_7 := toC16 s47_d_7
theorem s47_n_7 : 11 = s47_d_7.length := rfl
def s47_d_8 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s47_l_8 : LevelN true s47_T 8 s47_d_8 := levelStep_fast (nl := 11) (nx := s47_x_7) (decHints s47_P 41 [11176440463525353137,12808455476363751345,17783331812373543353,1859749607989506]) s47_cfg s47_l_7 s47_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 9 := lowSearch s47_B s47_l_8 (by decide +kernel)

def s48_T := 12526953509672234456
def s48_R : List Nat := [0,1,2,3]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (13107,5,[2,3,0],false) := mkSlice (w := 0) s48_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s48_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_2 : SliceProp true s48_R s48_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s48_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_3 : SliceProp true s48_R s48_T (65280,4,[2,1,0],true) := mkSlice (w := 8) s48_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_4 : SliceProp true s48_R s48_T (3855,3,[1,3,0],false) := mkSlice (w := 0) s48_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_5 : SliceProp true s48_R s48_T (255,3,[1,2,0],false) := mkSlice (w := 0) s48_B s7_B s7_L (by decide +kernel)
def s48_Z : List SliceD := [(13107,5,[2,3,0],false),(52428,4,[0,2,3],false),(61680,4,[3,1,0],true),(65280,4,[2,1,0],true),(3855,3,[1,3,0],false),(255,3,[1,2,0],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_5
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(1,1,2)]),(1,[]),(2,[(2,2,1)]),(3,[]),(4,[]),(5,[]),(3,[(2,2,1)]),(0,[(0,2,0)]),(2,[]),(0,[(3,2,0)]),(0,[(0,2,1)]),(0,[(3,2,1)]),(0,[(0,0,1)]),(0,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[3,4,6,7,8,10,11,13,15],[0,1,2,5,9,12,14])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [8,16,64,128,256,1024,2048,8192,32768]
def s48_QM : List Nat := [1,2,4,32,512,4096,16384]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 15 15 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[2,4,0,5,3,6,9,15,16,17,7,18,19,1,20,8],[10,11,12,13,21,14]]
def s48_d_3 : List (List Nat) := [[w0,w3,w58,w30]]
set_option maxHeartbeats 0 in
theorem s48_l_3 : LevelN true s48_T 3 s48_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 0 []) s48_cfg (LevelN_nil true s48_T 2) rfl rfl (by decide +kernel)
def s48_x_3 := toC16 s48_d_3
theorem s48_n_3 : 1 = s48_d_3.length := rfl
def s48_d_4 : List (List Nat) := [[w16,w8,w0,w3,w30],[w16,w25,w0,w3,w30],[w16,w52,w0,w3,w30],[w16,w71,w0,w3,w30],[w16,w0,w45,w3,w30],[w0,w2,w3,w63,w30],[w50,w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := levelStep_fast (nl := 1) (nx := s48_x_3) (decHints s48_P 13 [23433899950502578]) s48_cfg s48_l_3 s48_n_3 rfl (by decide +kernel)
def s48_x_4 := toC16 s48_d_4
theorem s48_n_4 : 7 = s48_d_4.length := rfl
def s48_d_5 : List (List Nat) := [[w16,w0,w3,w30],[w8,w0,w2,w3,w30],[w25,w0,w2,w3,w30],[w52,w0,w2,w3,w30],[w71,w0,w2,w3,w30],[w0,w2,w45,w3,w30]]
set_option maxHeartbeats 0 in
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := levelStep_fast (nl := 7) (nx := s48_x_4) (decHints s48_P 121 [12734677281941618914,5841418443312482881,2525959886693754699,3910887567965359666,7716130999473672547,2472722838941142553,6133362881579004995,2671588522325031089,4675033560793686064]) s48_cfg s48_l_4 s48_n_4 rfl (by decide +kernel)
def s48_x_5 := toC16 s48_d_5
theorem s48_n_5 : 6 = s48_d_5.length := rfl
def s48_d_6 : List (List Nat) := [[w0,w2,w3,w30]]
set_option maxHeartbeats 0 in
theorem s48_l_6 : LevelN true s48_T 6 s48_d_6 := levelStep_fast (nl := 6) (nx := s48_x_5) (decHints s48_P 26 [12758901594266798770,27324719915081761]) s48_cfg s48_l_5 s48_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 7 := lowSearch s48_B s48_l_6 (by decide +kernel)

def s49_T := 547656330922011272
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s49_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_1 : SliceProp true s49_R s49_T (252645135,7,[0,3,4,1],false) := mkSlice (w := 0) s49_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_2 : SliceProp true s49_R s49_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s49_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_3 : SliceProp true s49_R s49_T (4294901760,7,[3,2,0,1],true) := mkSlice (w := 16) s49_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_4 : SliceProp true s49_R s49_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s49_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_5 : SliceProp true s49_R s49_T (808464432,5,[0,3,4],false) := mkSlice (w := 4) s49_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_s_6 : SliceProp true s49_R s49_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) s49_B s2_B s2_L (by decide +kernel)
def s49_Z : List SliceD := [(3422604288,4,[0,2,4],false),(252645135,7,[0,3,4,1],false),(983055,4,[0,1,4],false),(4294901760,7,[3,2,0,1],true),(4042322160,7,[0,1,3,4],false),(808464432,5,[0,3,4],false),(2863267840,4,[1,2,3],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_6
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1),(3,4,2)]),(2,[(3,0,2)]),(3,[(2,2,0)]),(4,[(2,0,2),(3,4,3)]),(1,[(3,0,1),(1,4,3)]),(3,[(3,2,0),(1,4,3)]),(3,[(1,3,0),(0,2,4)]),(4,[(3,1,2),(3,4,0)]),(1,[(3,3,1),(3,4,0)]),(3,[(3,3,0),(3,4,2)]),(5,[]),(3,[(1,2,3)]),(3,[(2,2,3)]),(2,[]),(3,[(0,2,0)]),(5,[(0,0,1)]),(6,[]),(1,[]),(3,[(1,3,0)]),(3,[(3,3,0)]),(3,[]),(4,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[3,7,9,11,13,15,16,19,20,23,24,25,26],[0,1,2,4,5,6,8,10,12,14,17,18,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [8,128,512,2048,8192,32768,65536,524288,1048576,8388608,16777216,33554432,67108864]
def s49_QM : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,131072,262144,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 23 23 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0,11,2,14,3,1,17,4,7,6,18,15,10,8,12,13],[21,5,19,20,9,16,23,24,25,26,27,28,29,30,22]]
def s49_d_6 : List (List Nat) := [[w0,w2,w3,w30,w164],[w0,w165,w3,w30,w80],[w166,w0,w2,w3,w30,w80],[w167,w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 77 [18302879719778832864,174350821007484160,2789612736533883166,4936473332812745067,5620747481800777224,4733811341621359285,13380722374918144436,434]) s49_cfg (LevelN_nil true s49_T 5) rfl rfl (by decide +kernel)
def s49_x_6 := toC16 s49_d_6
theorem s49_n_6 : 4 = s49_d_6.length := rfl
def s49_d_7 : List (List Nat) := [[w0,w2,w12,w3,w30,w80],[w16,w0,w2,w3,w30,w80],[w52,w0,w2,w3,w30,w80],[w0,w2,w3,w30,w33,w80],[w34,w0,w2,w3,w30,w80],[w71,w0,w2,w3,w30,w80],[w0,w2,w3,w30,w38,w80],[w59,w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s49_l_7 : LevelN true s49_T 7 s49_d_7 := levelStep_fast (nl := 4) (nx := s49_x_6) (decHints s49_P 376 [16407141337210806288,16157664249072967169,89511109464547392,5408265210535216958,136429464863118048,2657156854374597006,3626086485315493377,12322036645093454627,2441147951819531058,2306722665772277808,49574995209368355,2188806457681928990,7138331718470115296,3593943835167712822,307617674345675232,7124790771026998302,307727260199165504,1382619036463025668,5274334348267955489,16155013512597758786,10404124586589904992,2316594665859580704,16202594670002176256,1864509901574273890,9777614351578978528,1010973318575948056,16173517986974805508,12834705543822303312,626477229997564594,16154432419816145918,1]) s49_cfg s49_l_6 s49_n_6 rfl (by decide +kernel)
def s49_x_7 := toC16 s49_d_7
theorem s49_n_7 : 8 = s49_d_7.length := rfl
def s49_d_8 : List (List Nat) := [[w0,w2,w3,w30,w80]]
set_option maxHeartbeats 0 in
theorem s49_l_8 : LevelN true s49_T 8 s49_d_8 := levelStep_fast (nl := 8) (nx := s49_x_7) (decHints s49_P 41 [18152844208021224369,3175533485427546892,4947833223433794625,24499303857]) s49_cfg s49_l_7 s49_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 9 := lowSearch s49_B s49_l_8 (by decide +kernel)

def stop_T := 6146955334297596706
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,33,37),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (578721382704613384,4,[5,3,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (9799982325021313024,4,[4,2,5],false) := mkSlice (w := 11) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (9838113388281462784,4,[3,2,5],false) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (2694881440,3,[1,4,3],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (52982716575792,3,[3,0,5],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085086035219578880,4,[1,0,3],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (264913582878960,6,[3,5,1,0],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (5519032976645,3,[5,3,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (720586935663331840,4,[4,5,1],true) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,2,4,3],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1030792151280,5,[1,5,0],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,5,3,4,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119061217280,3,[1,0,2],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757395256390660915,8,[3,4,2,1,0],false) := mkEqSlice (src := 1) (dst := 5) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829381041378645,7,[1,3,4,2,0],false) := mkEqSlice (src := 0) (dst := 5) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,4,1,5,0],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (88304527626320,3,[5,3,1],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (723401728380766730,6,[4,3,5,1],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1095216660480,3,[1,0,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689292519746568192,4,[3,2,0],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14106333703424951235,9,[3,4,1,5,0],false) := mkEqSlice (src := 1) (dst := 2) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12273903644374837845,8,[1,4,2,0,5],false) := mkEqSlice (src := 0) (dst := 3) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18446462598732906495,8,[4,3,2,1,0],false) := mkEqSlice (src := 4) (dst := 5) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9570295239278626,3,[2,4,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,4,2,0,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18374966855153418495,6,[3,1,2,4,0],false) := mkEqSlice (src := 3) (dst := 5) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085086035472220160,6,[1,3,5,0],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (730144440490,3,[2,1,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14757226376558555955,9,[3,1,2,5,0],false) := mkEqSlice (src := 1) (dst := 4) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14714328930390887475,9,[1,4,2,5,0],false) := mkEqSlice (src := 1) (dst := 3) stop_B s49_B s49_L (by decide +kernel)
def stop_Z : List SliceD := [(578721382704613384,4,[5,3,4],false),(217020518463700992,4,[0,3,4],false),(9799982325021313024,4,[4,2,5],false),(9838113388281462784,4,[3,2,5],false),(2694881440,3,[1,4,3],true),(52982716575792,3,[3,0,5],false),(1085086035219578880,4,[1,0,3],false),(264913582878960,6,[3,5,1,0],false),(5519032976645,3,[5,3,1],false),(720586935663331840,4,[4,5,1],true),(2459565876494606882,6,[5,2,4,3],true),(1030792151280,5,[1,5,0],false),(1085102592571150095,9,[1,5,3,4,0],false),(71776119061217280,3,[1,0,2],false),(14757395256390660915,8,[3,4,2,1,0],false),(12297829381041378645,7,[1,3,4,2,0],false),(17361641481138401520,8,[3,4,1,5,0],false),(88304527626320,3,[5,3,1],false),(723401728380766730,6,[4,3,5,1],true),(1095216660480,3,[1,0,2],false),(3689292519746568192,4,[3,2,0],false),(14106333703424951235,9,[3,4,1,5,0],false),(12273903644374837845,8,[1,4,2,0,5],false),(18446462598732906495,8,[4,3,2,1,0],false),(9570295239278626,3,[2,4,5],true),(3689348814741910323,8,[3,4,2,0,5],false),(18374966855153418495,6,[3,1,2,4,0],false),(1085086035472220160,6,[1,3,5,0],false),(730144440490,3,[2,1,5],true),(14757226376558555955,9,[3,1,2,5,0],false),(14714328930390887475,9,[1,4,2,5,0],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,2)]),(4,[]),(5,[]),(6,[]),(2,[(2,2,1)]),(7,[(1,3,2),(0,4,1)]),(8,[]),(9,[]),(10,[(3,1,0)]),(6,[(1,1,0)]),(10,[(2,2,3),(2,0,1)]),(11,[(0,2,1),(1,3,0)]),(10,[(0,1,0)]),(3,[(2,2,1)]),(2,[(0,1,2)]),(11,[(0,2,1),(3,3,0)]),(12,[(0,4,1),(3,5,0),(3,5,2)]),(7,[(3,3,1)]),(12,[(1,0,2),(1,0,3),(0,2,3),(2,6,1)]),(10,[(3,0,3)]),(13,[]),(12,[(1,4,0),(0,4,1),(3,6,3)]),(10,[]),(14,[(2,1,3)]),(14,[(3,2,3)]),(10,[(0,3,0)]),(11,[(1,2,0),(0,3,1)]),(12,[(1,4,0),(0,5,1),(3,6,3)]),(10,[(0,3,2)]),(15,[]),(16,[(1,4,2),(0,5,3)]),(16,[(1,4,2),(2,5,3)]),(7,[(1,3,2)]),(11,[(1,2,0)]),(17,[]),(12,[(2,4,0),(0,4,1),(3,6,2)]),(10,[(2,2,0)]),(7,[]),(3,[(0,1,2)]),(11,[]),(7,[(1,3,1)]),(18,[]),(12,[(0,4,1),(1,5,0)]),(11,[(3,2,1)]),(19,[]),(12,[(2,4,2),(1,3,1),(3,5,6)]),(20,[]),(11,[(0,2,1)]),(20,[(2,2,1)]),(16,[(0,4,3),(1,5,2)]),(21,[(0,4,3),(1,5,2)]),(12,[(0,4,1),(1,5,0),(3,5,2)]),(15,[(1,4,0)]),(14,[(3,0,3)]),(16,[(0,4,3),(3,5,2)]),(12,[(0,4,1),(3,5,0),(1,5,2)]),(10,[(1,0,3)]),(10,[(2,0,3)]),(12,[(0,4,1),(3,5,2)]),(12,[(0,4,1),(3,5,3)]),(15,[(2,4,3)]),(22,[(2,3,4)]),(16,[(0,4,3),(1,5,0)]),(23,[(2,0,4)]),(24,[]),(25,[(3,0,4),(3,5,1)]),(12,[(1,0,2),(1,0,3),(0,2,3)]),(21,[(1,2,0),(3,2,3)]),(12,[(1,0,3),(0,2,3),(2,5,1)]),(12,[(0,2,3),(2,4,5),(1,3,1)]),(26,[]),(11,[(2,2,0)]),(14,[]),(27,[]),(16,[(1,4,2)]),(12,[(0,2,1)]),(22,[(0,3,4)]),(12,[(2,4,0),(0,4,1)]),(22,[(3,2,4)]),(16,[(2,4,2)]),(12,[(2,4,0),(0,2,1)]),(12,[(0,4,1)]),(16,[(2,4,3)]),(16,[(1,2,3)]),(16,[(3,2,3)]),(12,[(1,4,2),(0,2,3)]),(12,[(2,4,2),(3,5,1)]),(28,[]),(12,[(2,4,2),(0,4,1)]),(22,[(1,1,4)]),(12,[(2,4,2),(1,3,1)]),(12,[(2,4,2),(3,3,1)]),(12,[(0,4,3),(3,5,1)]),(29,[(0,4,3)]),(29,[(2,4,3)]),(16,[(0,4,3)]),(12,[(0,4,1),(3,5,0)]),(30,[(0,4,3)]),(12,[(0,4,1),(0,5,2)]),(12,[(0,4,1),(0,5,3)]),(10,[(0,0,2)]),(25,[(3,2,4)]),(25,[(0,0,1)]),(25,[(3,0,1)]),(25,[(0,0,4)]),(25,[(3,0,4)]),(12,[(3,1,4)]),(16,[(1,4,3)]),(12,[(2,4,1),(3,5,2)]),(30,[(2,4,3)]),(16,[(3,4,3)]),(12,[(1,0,2),(0,2,3)]),(12,[(1,0,2),(0,5,1)]),(11,[(0,0,1)]),(21,[(3,2,3)]),(7,[(3,2,1)]),(12,[(2,2,1)]),(12,[(2,3,1)]),(12,[(0,2,3),(2,4,5)]),(12,[(0,2,3),(3,5,1)]),(16,[(1,1,3)]),(12,[(3,2,3),(3,5,1)]),(12,[(0,2,1),(2,4,5)]),(12,[(2,2,1),(3,5,4)]),(12,[(3,2,1),(3,5,3)]),(12,[(2,3,1),(3,5,4)]),(16,[]),(29,[]),(22,[]),(12,[(2,4,0)]),(30,[]),(12,[(0,4,2)]),(12,[(2,4,2)]),(25,[]),(12,[(0,4,3)]),(12,[(1,0,2)]),(12,[(1,0,1)]),(12,[(3,0,1)]),(12,[(0,2,3)]),(12,[(3,2,3)]),(12,[(2,1,2)]),(12,[(1,2,1)]),(12,[(0,3,1)]),(12,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,8,9,12,13,24,25,26,27,28,29,30,31,33,34,35,38,40,41,42,43,44,46,49,50,51,54,56,58,60,62],[0,2,3,4,6,7,10,11,14,15,16,17,18,19,20,21,22,23,32,36,37,39,45,47,48,52,53,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,256,512,4096,8192,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,8589934592,17179869184,34359738368,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,562949953421312,1125899906842624,2251799813685248,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,8,16,64,128,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,4294967296,68719476736,137438953472,549755813888,35184372088832,140737488355328,281474976710656,4503599627370496,9007199254740992,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 148 148 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,7,10,26,41,43,21,37,12,6,8,11],[45,77,24,15,51,4,38,50,79,17,9,46,130,76,32,19],[28,47,137,85,23,33,13,29,36,99,30,132,80,68,148,131],[16,27,34,150,157,158,161,163,175,177,53,86,105,149,166,174],[48,213,82,151,152,153,156,159,160,162,167,172,173,180,199,200],[205,67,208,83,91,271,106,134,154,155,165,40,168,169,171,176],[178,179,181,54,182,183,189,58,191,62,201,202,206,207,211,212],[214,88,234,235,240,343,108,110,127,129,20,164,170,184,60,192],[193,194,196,197,203,204,87,225,226,90,97,260,270,279,280,281],[282,283,302,321,322,109,145,22,185,186,195,198,209,210,75,188],[78,215,224,227,229,230,236,245,246,247,248,253,254,256,259,262],[263,264,265,267,268,269,272,276,277,284,288,289,290,291,292,293],[295,298,299,306,307,313,315,316,320,324,325,326,327,331,334,339],[344,349,354,357,358,360,366,107,144,42,59,65,69,187,190,216],[217,218,219,220,221,222,228,231,233,237,238,239,92,241,242,243],[244,249,93,251,252,255,257,258,261,266,273,274,275,285,286,287],[296,297,300,303,304,305,309,100,310,311,312]]
def stop_d_5 : List (List Nat) := [[w168,w169,w170,w12,w30,w80],[w168,w171,w0,w172,w30,w80],[w173,w174,w0,w172,w30,w80],[w171,w174,w0,w172,w30,w80]]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [16]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 4 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w175,w170,w176,w3,w30,w177],[w178,w170,w176,w3,w30,w80],[w169,w170,w12,w30,w80,w179,w177],[w136,w169,w170,w2,w30,w80,w177],[w175,w169,w170,w2,w30,w177],[w178,w169,w170,w2,w30,w80],[w136,w180,w170,w2,w3,w80,w177],[w181,w170,w12,w3,w30,w80,w177],[w181,w12,w3,w30,w80,w177],[w168,w170,w12,w3,w30,w80],[w136,w173,w170,w2,w30,w80,w177],[w182,w170,w2,w3,w30,w80,w177],[w171,w0,w172,w30,w80,w179,w177],[w173,w0,w172,w30,w80,w179],[w171,w0,w172,w30,w80,w179],[w183,w12,w3,w30,w80,w177],[w0,w2,w3,w30,w184,w80,w177],[w0,w2,w172,w3,w30,w184,w80],[w9,w170,w2,w185,w80,w177],[w9,w186,w2,w30,w80,w177],[w9,w183,w2,w30,w80,w177],[w187,w170,w176,w3,w30,w177],[w170,w2,w188,w30,w80,w177],[w187,w169,w170,w2,w30,w177],[w189,w0,w30,w190,w80,w177],[w169,w170,w2,w191,w30,w80,w177],[w173,w170,w2,w191,w30,w80,w177],[w192,w176,w3,w30,w80,w177],[w170,w2,w193,w30,w80,w177],[w170,w2,w3,w95,w185,w177],[w170,w176,w3,w185,w80,w177],[w169,w170,w2,w185,w80,w177],[w194,w176,w3,w30,w80,w177],[w195,w170,w176,w30,w80,w177],[w195,w0,w176,w30,w80,w177],[w169,w0,w172,w176,w30,w80],[w196,w0,w3,w30,w80,w177],[w197,w170,w176,w30,w80,w177],[w198,w0,w3,w30,w80,w177],[w169,w0,w176,w30,w80,w177],[w199,w170,w0,w30,w80,w177],[w169,w200,w0,w30,w201,w80,w177],[w199,w0,w30,w80,w177],[w173,w200,w0,w30,w201,w80,w177],[w200,w0,w3,w30,w202,w177],[w195,w170,w2,w30,w201,w80,w177],[w169,w0,w203,w30,w80,w177],[w169,w0,w2,w30,w204,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 4) (nx := stop_x_5) (decHints stop_P 357 [1157429837355330354,23929576452260864,1463112701449396292,2501151643365212180,1009879444191518210,1360123303183917058,1085283810204170448,1504307833216414648,13070542606868676642,76562353327318564,288304104116977966,24037640244356174,1170941675623735364,306492311176352480,2172439427267568960,7341542657658916438,4280191306696041148,1288898199517400565,452809735042774542,1009094404496953664,4768942588218838532,10043555154231369220,72448069033255474,4955121833826426369,16069125359376804678,14682492004621087248,3107840058809467579,4505679117296308,996]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w169,w0,w205,w30,w80,w177],[w169,w0,w2,w206,w80,w177],[w170,w2,w207,w30,w80,w177],[w208,w169,w170,w2,w30,w80,w177],[w169,w209,w0,w2,w30,w80,w177],[w210,w169,w170,w0,w2,w30,w80],[w168,w169,w170,w0,w2,w30,w80],[w170,w0,w2,w211,w30,w80,w177],[w170,w0,w2,w212,w30,w80,w177],[w0,w2,w3,w95,w201,w177,w213],[w173,w209,w0,w2,w30,w80,w177],[w84,w170,w2,w3,w30,w177,w213],[w168,w0,w3,w95,w38,w177],[w186,w214,w3,w30,w80,w177],[w215,w186,w2,w30,w80,w177],[w183,w2,w3,w95,w30,w177],[w183,w216,w3,w30,w80,w177],[w217,w183,w2,w30,w80,w177],[w173,w0,w218,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 4) (nx := stop_x_5) (decHints stop_P 120 [1215989581300633604,4268569250194526464,4634560258846494721,6783179900135805184,12830240517767761451,1252002131028742834,2462103551798354272,5263028005448491,16144862261329088006,1042027254034784]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 67 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w170,w176,w12,w3,w30,w80,w177],[w169,w170,w2,w12,w30,w80,w177],[w180,w170,w2,w12,w3,w30,w80,w177],[w219,w170,w2,w12,w3,w30,w80,w177],[w170,w12,w3,w30,w80,w179,w177],[w170,w12,w3,w30,w80,w177,w220],[w136,w170,w2,w3,w30,w80,w177],[w175,w170,w2,w3,w30,w177],[w178,w170,w2,w3,w30,w80],[w173,w170,w2,w12,w30,w80,w177],[w170,w2,w12,w3,w95,w30,w80,w177],[w0,w172,w3,w30,w80,w179,w177],[w0,w172,w3,w30,w80,w179],[w173,w0,w12,w30,w80,w179,w177],[w168,w0,w12,w3,w30,w80,w177],[w173,w0,w12,w30,w80,w177,w220],[w0,w2,w3,w30,w221,w80,w177],[w136,w173,w0,w2,w30,w80,w177],[w175,w173,w0,w2,w30,w177],[w175,w0,w2,w3,w222,w30,w177],[w171,w0,w2,w172,w30,w80,w177],[w223,w0,w2,w172,w3,w30,w80,w177],[w224,w0,w2,w172,w3,w30,w80,w177],[w173,w0,w2,w172,w30,w80,w177],[w173,w0,w2,w172,w30,w80],[w0,w2,w172,w3,w95,w30,w80,w177],[w0,w2,w172,w3,w222,w30,w80],[w225,w0,w2,w172,w3,w30,w80],[w0,w2,w172,w3,w30,w226,w80],[w227,w0,w2,w172,w3,w30,w80],[w171,w0,w2,w172,w30,w80],[w0,w2,w228,w172,w3,w30,w80],[w223,w0,w2,w172,w3,w30,w80],[w0,w2,w229,w172,w3,w30,w80],[w224,w0,w2,w172,w3,w30,w80],[w0,w2,w172,w3,w95,w30,w80],[w178,w173,w0,w2,w30,w80],[w178,w0,w2,w3,w222,w30,w80],[w178,w0,w2,w230,w30,w80],[w178,w0,w2,w3,w231,w30,w80],[w178,w0,w2,w3,w95,w30,w80],[w0,w2,w232,w30,w80,w177],[w182,w0,w2,w3,w30,w80,w177],[w233,w0,w2,w3,w30,w80,w177],[w192,w2,w12,w3,w30,w80,w177],[w0,w2,w234,w3,w30,w80,w177],[w194,w2,w12,w3,w30,w80,w177],[w0,w2,w235,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1702 [1216030037142147329,1085614063613911264,4904666345280373762,12988866022596481457,4704308125870650433,13627694130901590257,10452277149015541687,12749938966142124373,1288049472623878880,2368923107994894749,3593891199454287072,16199995970303762706,3761977749016553249,12336857267200852736,17601483149732260675,12691184296487174288,12344437084900753850,1153218384207567536,76597410944519696,5995552390980366561,72339138003603936,135461001883701505,4819340063625057296,2378659134293730477,1111830625936195824,13671923544328712749,16171601491234132962,3315180519261532319,1432200620200812653,11664370329728042464,5545593252069600,85586054040522753,491189236885213518,26178538685210942,414859003780873729,1297320370474433550,76068888454635540,12975224718233969153,13065698987297976323,12474409877108953410,13453407927536386107,4892504589570409802,771710928109743019,12698829382189009584,12730280544377525251,2609049471048264458,12979409457558588965,3076770719753846785,1171006341718754324,12971523410931833920,13036593485279402817,359139276828131330,5239016509431350305,1154101284917200050,13767749476031058689,94013858802385743,13547133085681779713,5238877413056581649,12988685070054206277,12977984738539802625,16146552640499482897,1949970931186143297,14992500820876312592,13036601250580273947,6035404196339236799,4806338208499823659,63889545783915696,5530985165272203778,4629771756379316260,12403210246744650769,1153229166269763585,3441051459376583442,12974923389720333874,1022373203445822209,1009335386746651652,221152542754712625,1378032358477888785,12758947675753353699,12708036763617178687,5743492792518050225,12698747629828432123,4251874917387082511,4619316495728182192,12952281837103727675,12974905788674876350,4773890381144277505,13898145012623145779,9029647030431099951,3328075735804937396,18177058403274834588,122740888512245810,3817964243517563715,12411833575001875268,5742145716486201393,16379523879842854013,2176641532666525395,1423948930435137460,5414221892472737824,1131525213229544699,2535002402252644276,13249871639099740384,4259849860977397761,72340172905448368,1161966160844820965,3693199088855945248,16216900407955296277,4252436103448043013,1157442765409243216,1013892855189822992,72073056458121250,1445907416007000289,80537165387486500,16103535390724960514,2162346718208000800,5787190408196591633,1157442765425017104,2166759590342955024,2310694191994114533,9581478325275408,16303334253763109667,15873847429194498293,1161947679030100770,154304547282551872,2370068516246003714,1319011673810087442,1307541567269904651,1156882018521964972,9184268140011808,16213206049232204466,1382887505976824096,4183334651564790606,1242365545757750542,207462661721431571,12727695983234855681,1153818719035109928,335436343808014]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w16,w170,w176,w3,w30,w80,w177],[w169,w16,w170,w2,w30,w80,w177],[w16,w180,w170,w2,w3,w30,w80,w177],[w173,w16,w170,w2,w30,w80,w177],[w16,w170,w2,w3,w222,w30,w80,w177],[w236,w16,w0,w2,w3,w30,w80,w177],[w16,w192,w2,w3,w30,w80,w177],[w16,w194,w2,w3,w30,w80,w177],[w0,w2,w237,w30,w80,w177,w213],[w238,w0,w2,w237,w30,w80,w177],[w9,w0,w2,w30,w80,w177,w239],[w9,w0,w2,w30,w240,w80,w177],[w34,w9,w170,w2,w30,w80,w177],[w9,w0,w2,w185,w80,w177],[w9,w0,w2,w30,w80,w177,w241],[w9,w0,w2,w30,w80,w242,w177],[w243,w9,w170,w2,w30,w80,w177],[w244,w9,w170,w2,w30,w80,w177],[w9,w170,w0,w176,w30,w80,w177],[w9,w0,w176,w30,w80,w177],[w9,w0,w2,w30,w245,w80,w177],[w210,w9,w0,w2,w30,w80,w177],[w9,w0,w2,w30,w80,w246,w177],[w168,w9,w0,w2,w30,w80,w177],[w9,w0,w2,w30,w247,w177],[w170,w176,w3,w30,w33,w80,w177],[w169,w170,w2,w30,w33,w80,w177],[w248,w170,w2,w3,w30,w80,w177],[w173,w170,w2,w30,w33,w80,w177],[w170,w2,w3,w95,w33,w80,w177],[w116,w170,w2,w3,w33,w80,w177],[w187,w170,w2,w3,w30,w177],[w0,w2,w249,w30,w80,w177],[w187,w173,w0,w2,w30,w177],[w173,w0,w2,w30,w250,w80,w177],[w0,w3,w30,w250,w190,w80,w177],[w189,w0,w2,w30,w250,w80,w177],[w170,w2,w191,w3,w30,w80,w177],[w173,w0,w2,w191,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w239],[w170,w0,w2,w3,w30,w240,w80],[w244,w0,w2,w3,w30,w240,w80],[w173,w0,w2,w30,w240,w80,w177],[w0,w2,w3,w30,w240,w80,w177,w213],[w170,w192,w2,w3,w30,w80,w177],[w34,w170,w176,w3,w30,w80,w177],[w34,w200,w170,w3,w30,w80,w177],[w34,w169,w170,w2,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1245 [72075199146493792,1010600725609504864,1253502746398628710,13518681150779909654,4819148495488421360,1995405857203663281,295831300488433665,5972386712001063856,3954442363902026082,3319684587297125089,17690442118889606675,12128211457698034153,1014799827618800033,306262372216213012,5863195525482497204,2369210132344160993,1162509315005808817,4901046847439704752,2450241875603489282,148819036294263604,432451143668474654,1017816136355722416,2644938276672335397,2166762523504873390,725939439720794644,1779979642859426049,289413523694629153,2676265183227347780,3459014391532421891,3459647486669369766,3869999798476100369,95479520387359542,4504910177505371,14123587504060825617,16292620492672888320,18303754992284081713,136055909844519939,2451084303432287294,3317465510062531089,3544650807839231745,15997979954954375648,720943190971199970,2387190574583054638,1009112943169646897,16470822958274851106,2594145828897432752,3400464159631597634,16433073529643073794,7233260505664866480,1459694118718737990,4734409254809699121,12746312931554117220,13496076095455233096,7147747182099096763,13128949708518286114,4478325283344229227,1021110324660937509,5922290697485169971,8192086137518765394,5622658527537349712,288793691205927426,1157739574529966149,76649499183001627,1157442765409227009,1289452333958041616,5643016174339183710,4972050129825842516,4635333971915179333,4995623401460611920,75999348558732078,12975909681981822404,16141451773837857859,16437577764690977344,140741946598768129,13009557101968733227,17298450276831638595,3467895821257859089,295845611117285600,1946595040674832400,1171024048792015280,1216553601809326352,292207190025101568,4689971529858023938,292984737448731714,1457760009332195556,7801408031009997115,15930936220398696132,2186693495646938593,16222213467491336210,2383005764623914529,13502321648101123622,2742989471880189543,13502395052312962674,6144142579040216598,13308953059894649110,28423091]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w34,w180,w170,w2,w3,w80,w177],[w34,w173,w170,w2,w30,w80,w177],[w34,w170,w2,w3,w30,w80,w177,w213],[w238,w34,w170,w2,w3,w30,w80,w177],[w34,w173,w251,w2,w30,w80,w177],[w34,w195,w0,w2,w30,w80,w177],[w0,w2,w3,w30,w252,w80,w177],[w34,w253,w2,w3,w30,w80,w177],[w254,w0,w2,w3,w30,w80,w177],[w170,w176,w3,w30,w80,w255,w177],[w169,w170,w2,w30,w80,w255,w177],[w256,w170,w2,w3,w30,w80,w177],[w257,w170,w2,w3,w30,w80,w177],[w0,w2,w258,w30,w80,w177],[w0,w2,w3,w30,w259,w80,w177],[w170,w2,w3,w30,w185,w80,w177],[w0,w2,w3,w95,w185,w177],[w0,w2,w3,w30,w260,w80,w177],[w170,w0,w2,w3,w185,w80,w177],[w170,w2,w3,w185,w80,w177],[w251,w2,w3,w185,w80,w177],[w173,w0,w2,w185,w80,w177],[w0,w2,w3,w260,w185,w80,w177],[w170,w0,w2,w3,w261,w80,w177],[w170,w0,w2,w3,w30,w80,w241],[w0,w2,w3,w95,w30,w177,w241],[w170,w0,w2,w3,w30,w80,w242],[w170,w194,w2,w3,w30,w80,w177],[w243,w170,w176,w3,w30,w80,w177],[w243,w169,w170,w2,w30,w80,w177],[w243,w170,w2,w3,w30,w201,w80,w177],[w243,w219,w170,w2,w3,w30,w177],[w243,w170,w2,w3,w95,w30,w177],[w243,w251,w2,w3,w95,w30,w177],[w262,w0,w2,w3,w30,w80,w177],[w244,w0,w176,w3,w30,w80,w177],[w170,w2,w3,w30,w263,w80,w177],[w244,w170,w176,w3,w30,w80,w177],[w244,w169,w170,w2,w30,w80,w177],[w244,w170,w2,w3,w30,w201,w80,w177],[w169,w170,w0,w2,w176,w30,w80,w177],[w169,w0,w2,w176,w30,w80,w177],[w173,w170,w0,w2,w176,w30,w80,w177],[w169,w170,w0,w176,w30,w80,w177],[w169,w0,w176,w30,w80,w177],[w264,w0,w176,w3,w30,w80,w177],[w180,w170,w0,w176,w3,w30,w80,w177],[w180,w0,w176,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1283 [11250605859209864772,1120004397185349276,2192040376210312116,4268158710285319099,5835458317449763611,12760195142732418578,12773364898267661235,1469672868802466739,4251463172898403905,86416128787309494,1159326369742602241,16384343049525932832,13501827843828683108,4613109954724758326,1450460552408745231,3823363614626145089,2326637261753435407,4674810019890335747,5000214274766023438,2180024872053366801,1311075421501259827,3626842587264341537,265777256465502688,1157707683291529653,6777935100367605776,63716775686967520,72354738129142018,7617217606339212322,2675701395565476642,2676021006247792210,17078210680008606245,16313363407583746530,8887117409004374865,4612038970266748130,4774064374050524736,16558370503310584627,6146887800754378081,5828276061895456034,13597021425967125218,3699621496632581724,13052314826148482597,15412781740486448428,18312572122852119342,16302557736577410308,6188983963979423287,4479363740648487806,3698104361532735013,14078870421716155941,4086624570169499219,3617343653376898606,1238794672260461349,7124976158005857846,11916776828395642707,3339333513046897963,1027722534124500275,231423215357935843,1305786666684846147,3687194006075872862,3522149307794854699,2522069813261853153,3919085026213569839,7364348314871923555,11192926176084600401,6224226547617060399,7305602011912058214,13497607607561900469,13453151372230017894,17525290016236594538,15155142896906265858,7688245886562002222,5994543326994593451,3324592682435261867,12840015022146588197,12970455987570879162,2306444601275320903,2688897818856330254,2166178729570657550,1576281723198578977,6044112253295411474,2383213513549947154,16232116566551953713,3320300888983165761,1162507133218657300,4703518445122162753,72368756903490587,288260088797346718,5776715002471887280,77705648099406848,4674758520499581969,16433081090475062004,452128751522787760,15283880421319132736,13007231558807819007,4252441349017865027,6934140106794098784,13114958962085858992,5110253566967396531,3693585305237922852,1005640023728750118,15936180804458417011,4614136818180300801,1005620069558268770,606505843]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w265,w0,w176,w3,w30,w80,w177],[w219,w0,w176,w3,w30,w80,w177],[w266,w170,w176,w3,w30,w80,w177],[w170,w176,w3,w30,w80,w177,w267],[w268,w170,w0,w176,w30,w80,w177],[w170,w0,w172,w176,w3,w30,w80],[w173,w170,w0,w176,w30,w80,w177],[w225,w170,w0,w176,w3,w30,w80,w177],[w173,w0,w2,w176,w30,w80,w177],[w268,w0,w176,w30,w80,w177],[w173,w0,w176,w30,w80,w177],[w0,w176,w3,w95,w30,w80,w177],[w0,w176,w3,w222,w30,w80,w177],[w225,w0,w176,w3,w30,w80,w177],[w0,w176,w3,w30,w226,w80,w177],[w227,w0,w176,w3,w30,w80,w177],[w170,w0,w176,w3,w30,w80,w177],[w169,w269,w0,w2,w30,w80,w177],[w169,w200,w170,w0,w30,w80,w177],[w169,w200,w0,w30,w80,w177],[w200,w264,w0,w3,w30,w80,w177],[w200,w170,w0,w3,w30,w201,w80,w177],[w200,w0,w3,w30,w201,w80,w177],[w270,w200,w0,w3,w30,w80,w177],[w200,w180,w170,w0,w3,w30,w80,w177],[w200,w180,w0,w3,w30,w80,w177],[w200,w265,w0,w3,w30,w80,w177],[w200,w219,w0,w3,w30,w80,w177],[w173,w200,w170,w0,w30,w80,w177],[w195,w170,w0,w2,w30,w80,w177],[w195,w170,w2,w30,w80,w177],[w169,w170,w0,w2,w30,w201,w80,w177],[w169,w0,w2,w30,w201,w80,w177],[w270,w169,w0,w2,w30,w80,w177],[w169,w0,w2,w30,w80,w271,w177],[w272,w169,w0,w2,w30,w80,w177],[w169,w170,w2,w30,w80,w177,w267],[w169,w170,w0,w2,w30,w38,w80,w177],[w169,w170,w0,w2,w30,w80,w179,w177],[w169,w170,w0,w2,w30,w80,w177,w220],[w169,w170,w0,w2,w30,w80,w177,w273],[w169,w170,w0,w2,w30,w80,w177,w213],[w274,w170,w2,w3,w30,w80,w177],[w264,w0,w2,w3,w201,w80,w177],[w0,w2,w3,w30,w201,w80,w271,w177],[w272,w0,w2,w3,w30,w201,w80,w177],[w173,w170,w0,w2,w30,w201,w80,w177],[w173,w0,w2,w30,w201,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1278 [5238288917270836276,2446404588932450531,2476986734989029377,7545300564541715595,1225032020702659395,17311841365949023744,85604539681506061,289357195028466752,3468581083319245572,16148505347111126016,4612217211940171841,4913673759014003680,3406743599685959948,5459641771181871112,76768226995077259,72210499242041780,116531744166576400,4251874137041076481,1153397594486670256,3882684511951003616,25976164338156574,13033439398079005425,12686711326646483715,1178888378808023811,4904775942904786971,2314936108352152593,436803260286821878,2531657494928001892,4756365127152886371,1228990392511836383,1215990733104898868,5063324093914578,3319752300429390113,3675782695872422674,1216835203958194240,16145723466943828273,1301541528473203472,16221456844854473099,4746811668442452834,3469144033272660160,288248054308274432,193742998372092990,13102171849777430532,5417620421046701121,1244759374077125708,4955100955146240692,4710135139253007436,1346887526360244507,1460928471673987371,1459469930440960833,4630831016716591681,2613792310947951692,2598935752816656287,1158356595117454159,2386980374587515727,2747990717988270656,3521568692124134180,14641732362851984637,4766574376660183842,1604491977859088932,14541911320080155036,3406058398721002516,1165081189523934284,17601411275081858881,12982541695674895603,3653628907695113282,3098805374450077251,17594157549026980158,307584128822457538,3126697390991172625,4819163041734347819,5498102688679478497,16265677715983256500,1225050683956322368,12974325799783031067,7233309868064770883,18307608577571050580,5310963267761811210,13105789774887327045,4950286898044032244,12991112184622827147,1156927348862546873,6137073939098112016,17312134111770514475,17723146929882349668,6216205903055170372,1157443131913744607,4900218641013106016,4733635554334281280,16452788031469188020,90194124472401929,5850722240157315392,7224319177702510609,12683309729866511387,6701637992189348050,10733398501474179856,16979976454451675451,2368964872807752769,5531584224294928947,4478338000398590478,2753430457629259076,12949072383179026979,13309347664036648180,79722350860546379,72404194866959281,6137073940557988097,70699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w2,w3,w95,w201,w80,w177],[w0,w2,w3,w222,w201,w80,w177],[w0,w2,w3,w30,w201,w80,w177,w213],[w238,w0,w2,w3,w30,w201,w80,w177],[w275,w170,w2,w3,w30,w80,w177],[w170,w0,w203,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w204,w177],[w170,w0,w2,w3,w30,w202,w177],[w265,w0,w2,w3,w30,w271,w177],[w276,w170,w2,w3,w30,w80,w177],[w170,w0,w205,w3,w30,w80,w177],[w170,w0,w2,w3,w206,w80,w177],[w170,w0,w2,w3,w277,w80,w177],[w208,w170,w2,w3,w30,w80,w177],[w278,w0,w2,w3,w30,w80,w177],[w209,w170,w0,w2,w3,w30,w80,w177],[w209,w0,w2,w3,w30,w80,w177],[w173,w170,w0,w2,w30,w38,w80,w177],[w170,w0,w2,w3,w30,w245,w80],[w210,w170,w0,w2,w3,w30,w80],[w279,w0,w2,w3,w30,w80,w177],[w181,w170,w0,w2,w3,w30,w80,w177],[w181,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w246],[w168,w170,w0,w2,w3,w30,w80],[w0,w2,w3,w30,w280,w80,w177],[w281,w0,w2,w3,w30,w80,w177],[w84,w170,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w282],[w236,w170,w0,w2,w3,w30,w80],[w170,w0,w2,w3,w95,w30,w177,w213],[w170,w0,w283,w2,w3,w30,w80,w177],[w0,w283,w2,w3,w30,w80,w177],[w284,w0,w2,w3,w30,w80,w177],[w285,w170,w2,w3,w30,w80,w177],[w0,w286,w2,w3,w30,w80,w177],[w287,w0,w2,w3,w30,w80,w177],[w288,w170,w2,w3,w30,w80,w177],[w289,w170,w0,w2,w3,w30,w80,w177],[w289,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w247,w177],[w170,w0,w2,w3,w290,w30,w177],[w291,w170,w0,w2,w3,w30,w80,w213],[w292,w170,w0,w2,w3,w30,w80,w177],[w292,w0,w2,w3,w30,w80,w177],[w208,w173,w0,w2,w30,w80,w177],[w293,w0,w2,w3,w30,w80,w177],[w294,w0,w2,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1176 [5054180033135011554,17452051367109309986,4759814565211809361,11192001103603307046,10016631958447698850,1162809481429516865,64209434894722082,16286791981533823294,2162853927821778481,17358091552177775172,4765773922511496437,4919323066364739810,7208895409138230347,5062294754904908468,16384644408603325198,1234549458309755971,4747709776119673091,17312364802246460468,216821502079541364,4957095664166232128,16293515349818543685,3764500094576239158,13014070362491929803,4747749358486957624,3593916157566206179,16213094049309073682,3607702022729752641,2162872413818511390,13907909361897959580,1234514751433605385,702614327670087218,1436652748165755199,2468045026417032116,3477025409160194016,3387038976605950944,1172026906450461231,4626569218595103200,16281269302131429632,16145452012566085679,221012703954207410,193709773215698750,3477025485866803888,6439015020658179,17748321762345217,2454514723272327219,99367269854937446,2464097601784397920,1445097015453221427,3693554435673555009,3102441787397256002,6800741309364790784,13131436730960194443,3137713790223000571,1161460765935146539,1242998173841088769,16457326278534019812,8886152139998712928,699688738176050170,5836686982767525969,2534157195894436864,16154750733428789298,2537974257783148864,220134611417445390,6200988514267574798,1528219123414087862,5062052646972432400,6922317070918083082,4616542424404337275,4891519644432785924,2522619569242169636,2500260914941796881,1301544759380653598,7782501760190453441,3112879183915651489,2611548053066285328,16305579616541287486,16433111819689795121,1028144809151577632,16288152257884873802,7225535383713473124,1373844456148022836,72090648124404897,232131268630878746,3946051441450300430,12683178755531609374,2166993737463431187,1297073943437435195,2306417262245990656,6134556774139961346,72356729939034707,4472656071968893712]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w2,w295,w30,w263,w80,w177],[w244,w0,w2,w3,w296,w30,w177],[w173,w0,w2,w30,w263,w80,w177],[w0,w2,w3,w95,w263,w80,w177],[w0,w2,w3,w30,w297,w80,w177],[w244,w0,w2,w3,w30,w245,w80],[w0,w2,w3,w298,w30,w80,w177],[w244,w236,w0,w2,w3,w30,w80],[w299,w0,w2,w3,w30,w80,w177],[w244,w0,w2,w3,w290,w30,w177],[w173,w0,w2,w30,w300,w80,w177],[w0,w2,w3,w222,w300,w80,w177],[w173,w0,w2,w30,w301,w177],[w0,w2,w3,w222,w30,w301,w177],[w251,w195,w2,w30,w80,w177],[w0,w2,w3,w30,w302,w80,w177],[w84,w251,w2,w3,w30,w80,w177],[w274,w251,w2,w3,w30,w80,w177],[w173,w166,w0,w2,w30,w80,w177],[w0,w3,w95,w38,w179,w177],[w0,w3,w30,w245,w80,w179,w177],[w168,w0,w3,w30,w38,w80,w177],[w173,w0,w30,w38,w80,w177,w220],[w195,w0,w2,w30,w38,w80,w177],[w173,w0,w2,w30,w245,w38,w80,w177],[w173,w0,w2,w30,w245,w80,w177],[w303,w0,w2,w3,w30,w80,w177],[w186,w2,w3,w30,w38,w80,w177],[w186,w0,w2,w3,w30,w80,w177],[w186,w2,w3,w30,w80,w177],[w173,w304,w0,w2,w30,w80,w177],[w168,w0,w2,w3,w95,w30,w177],[w0,w2,w3,w30,w305,w80,w177],[w183,w0,w2,w3,w30,w80,w177],[w183,w2,w3,w30,w80,w177],[w173,w306,w0,w2,w30,w80,w177],[w307,w173,w0,w2,w30,w80,w177],[w308,w0,w2,w3,w30,w80,w177],[w195,w0,w2,w30,w309,w80,w177],[w291,w195,w0,w2,w30,w80,w177],[w173,w310,w0,w2,w30,w80,w177],[w173,w275,w0,w2,w30,w80,w177],[w173,w0,w2,w311,w30,w80,w177],[w291,w173,w0,w2,w30,w247,w177],[w173,w0,w2,w30,w247,w177],[w173,w253,w0,w2,w30,w80,w177],[w173,w276,w0,w2,w30,w80,w177],[w0,w2,w3,w30,w312,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 1410 [2166249073353432641,6144214685908807184,1029651145234124820,2746672809497602891,4747077549250856258,1536026609051516942,16289802724454312769,1216568204565291605,16145432015904378401,1009120784962235922,288481133906104833,16430268627729519076,4612848481965642032,161638173677143406,3103579395350069536,16289029748682662929,2617764884771376706,12994086975280391262,265777378070971315,3122449487944024334,1026891224983945492,771710928109506786,771429773534251696,12322979999487376206,770303598682376880,13453460152608772267,1964134595133760074,16308436033599702016,4252439148607122097,16212977466492650832,1157442765409095686,4476613412182367824,12971687072000770305,1450737431216259748,3459508539636818753,11791750016754913536,136319788127477796,4634251299921584144,3110587656219779088,4674672598086030009,12867392342155719350,16151913352718890930,16171582056506140596,3463270381475921936,9695438237179393,32666422041653505,16166816417117367041,1153204087333717441,12686922922376303584,72339138007819198,77691509302026560,1159044691220567492,7927532713060680750,1170940567482470945,1158234414266737360,72342381021696736,16287837728274460161,2373661848888155697,17298607712697856032,2477022611062722582,1157446957318485371,72340172822286352,1154150836760285201,193702074534373088,2678234589125739521,16298011509940757170,12837263494462972592,3135646586712559138,72621515378205483,2310365180346766354,72389651417731394,15339293530418447902,144679439639326220,4539947351497835267,12836954449596387588,72407243344261815,1157442765156581633,1320437869962133776,72339138002661486,193719671015365710,4591815000916229,12682418110209438177,16229598779902991954,2310763461221621248,16285052143386232080,16300183195474599936,1445114611700683345,1156880021583880516,1465152592892219664,16212980649854828816,2167376323021198400,1418881277489782292,13065699273779249262,4689746618211110418,12686986565205770560,1154121845977662786,193672445176971520,6069519375600255237,6075607222794996308,4878898492494599252,12890520754189481019,6143443452636844515,1589225386763638084,4290538533291092846,12758713207383362363,16434765732041284542,77322310334349333,91202311511359748,4634237277875486721,129968115204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w84,w0,w2,w3,w30,w177,w213],[w313,w0,w2,w3,w30,w80,w177],[w314,w0,w2,w3,w30,w80,w177],[w236,w0,w2,w3,w30,w177,w213],[w253,w0,w2,w3,w95,w30,w177],[w315,w0,w2,w3,w30,w80,w177],[w316,w0,w2,w3,w30,w80,w177],[w317,w0,w2,w3,w30,w80,w177],[w318,w0,w2,w3,w80,w177],[w192,w2,w214,w3,w30,w80,w177],[w319,w192,w2,w3,w30,w80,w177],[w291,w253,w0,w2,w3,w30,w80,w177],[w0,w218,w3,w30,w80,w177],[w194,w2,w216,w3,w30,w80,w177],[w320,w194,w2,w3,w30,w80,w177]]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 67) (nx := stop_x_6) (decHints stop_P 373 [4912926126625578810,16072839366534738403,1216078419783289152,3684826512380461086,16237000262195089666,3459972069662397505,3714594482433368849,16380810401027346660,3653318850275118624,16587711061576005166,6989605313612823472,76616321904828577,1216012449038414049,3687073845428158494,2167671922211491883,1306330040107082786,17600701633126469931,16221497334756975629,2166810855110496665,797785923518529547,12399013758770753057,3320882655316223713,3906313167328120338,5630976350094627110,991320993887760913,808591439048028944,5628023110497444067,10030483059401364444,6994096878827475427,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 303 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w170,w2,w12,w3,w30,w80,w177],[w0,w12,w3,w30,w80,w179,w177],[w0,w12,w3,w30,w80,w177,w220],[w136,w0,w2,w3,w30,w80,w177],[w175,w0,w2,w3,w30,w177],[w0,w2,w172,w3,w30,w80,w177],[w0,w2,w172,w3,w30,w80],[w178,w0,w2,w3,w30,w80,w177],[w178,w0,w2,w3,w30,w80],[w173,w0,w2,w12,w30,w80,w177],[w0,w2,w12,w3,w95,w30,w80,w177],[w0,w2,w12,w3,w222,w30,w80,w177],[w225,w0,w2,w12,w3,w30,w80,w177],[w0,w2,w12,w3,w30,w226,w80,w177],[w227,w0,w2,w12,w3,w30,w80,w177],[w266,w0,w2,w3,w30,w80,w177],[w16,w170,w2,w3,w30,w80,w177],[w173,w16,w0,w2,w30,w80,w177],[w16,w0,w2,w3,w95,w30,w80,w177],[w16,w0,w2,w3,w222,w30,w80,w177],[w225,w16,w0,w2,w3,w30,w80,w177],[w16,w0,w2,w3,w30,w226,w80,w177],[w227,w16,w0,w2,w3,w30,w80,w177],[w0,w2,w237,w30,w80,w177],[w34,w9,w0,w2,w30,w80,w177],[w243,w9,w0,w2,w30,w80,w177],[w9,w170,w0,w2,w30,w80,w177],[w244,w9,w0,w2,w30,w80,w177],[w9,w0,w2,w30,w38,w80,w177],[w9,w0,w2,w30,w80,w179,w177],[w9,w0,w2,w30,w80,w177,w220],[w9,w321,w0,w2,w30,w80,w177],[w9,w0,w2,w30,w80,w177,w273],[w291,w9,w0,w2,w30,w80,w177],[w9,w0,w2,w30,w80,w177,w213],[w238,w9,w0,w2,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w322],[w323,w0,w2,w3,w30,w80,w177],[w52,w170,w0,w2,w3,w30,w80,w177],[w244,w52,w0,w2,w3,w30,w80,w177],[w170,w2,w3,w30,w33,w80,w177],[w173,w0,w2,w30,w33,w80,w177],[w0,w2,w3,w95,w33,w80,w177],[w116,w0,w2,w3,w33,w80,w177],[w0,w2,w3,w30,w324,w177],[w187,w0,w2,w3,w30,w177],[w0,w2,w3,w30,w250,w80,w177],[w325,w0,w2,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 303) (nx := stop_x_7) (decHints stop_P 3511 [6557488934795071505,1095299201765609284,17298343837696466440,8192506150270300560,3517859347347539712,8147139329917400327,6558370273106637041,1450462696265339137,16153251401610289201,941183005115146288,135703940812309758,143567696213172995,16153406918423874063,3324748121019121861,12696456800889602577,1305482102193529345,16298775738686157312,2513014029804429984,17438502906692239872,2306406104661237969,144678628194546208,3395515127644048131,3459661729010748254,3834453010170446672,2265345936257920517,5772209555522389262,17514305804827296256,16145686637819613936,8359528640488603760,1228405177162166528,512300954599636487,12745317903620899249,12970518740845484805,5701058227839376928,6557311633430012065,140508227564982619,3301456564696850719,8205615614389399362,3472310636393201776,144728746084794800,17858977799373393667,3707291658814156882,11743083459227289903,1256803393280741938,72365517691752928,1373053288271896923,3467807378506646798,1153220619267412016,1153220640758567392,6561745760902254081,17375772627915833361,504740576552477141,12690685322569298167,517356586670166549,1158234551758102640,8020964035061092368,7998704168748720932,1274536843907543301,16146552640509243825,12698762270322201009,1945847320166800131,1953383630802891184,1945752607974543376,1968224830349057851,17523254644064711963,15860273051337822209,16303334395802807099,144412240125231622,5925648811648201665,2315029094563783275,3522431605811687388,11741199936219392562,12706622416966055202,2598929800412574724,63628815525229106,2313514310448325634,4760502867927909068,3323692615410393099,4680404331044932491,4688497917971263777,1215990733104929843,1153203177420571890,2377919668360860914,1013905929275294001,13308948410152575266,3541766496581931552,1216886899460858161,3824471852298014768,219061408330619459,4842792617433564483,12834766632565019695,1215990801824420128,2166707581778748659,6264807205180014848,1377559498434084881,11616156948290921246,3697705574214613169,10232513789734821585,16150154695558245896,73181299219685424,8193743036478460414,2091678899401449735,1950078090613904130,1004328076352426267,3893065173070472725,1950076299826749539,17320897746617506576,2243679035299271949,1953174243111215380,12754213596621904656,1233425457239636763,8138034467060167088,122077698458655547,121614898543202652,12689738231462474011,1157442772388557297,3959718176546099216,2500310242386721553,1957693785293062661,16298775799016964322,2170770540372054576,6926008578906128678,6981208026864714230,1306349771760283409,4756366066677055780,2455606563311903259,1161948778272394785,4975909899784428492,1301837324520330095,1009105391765364992,1738126677182005025,3319748955483541505,1300997331548787426,3959529668139160126,1964417183866095795,216422453684015843,12856570086303007030,12902814242664812844,10732940891497963025,1738126680151613457,16226998533718413313,1382061804639760178,16146268013720560398,577780488474723762,15195245589243998299,6702992718358924037,6593370300949220096,17891557468217324008,16306164122357201060,1018673475077938690,5404951832717889066,10809490128226098690,153650299444441184,144680475035824642,64004108947948034,2531554183595926302,1022564027499422063,7052695304521265775,6558657640795222048,4554016647242850784,3473123242865263364,16367524370482475056,6557421379653354369,3476814379640795227,1100485451547970624,12683947468858176630,4663954473528793969,8079581370200235578,8133575639869452786,12971214658915557620,3004536685537729281,17582153025250735668,1288059280652798464,3720267145584619803,145274077926433841,13091965216293651204,6986212233411960325,121879768739181024,3536487977765437873,4098311738105032672,217828861407163104,409561504393593614,2382369570676547120,2323331705703772384,7705692154746512096,16191830648724058336,5621069570068766852,2513043918495567367,18303104093166514451,148058041034882823,503842063789196046,1373934410694872579,5425523957214290462,2378325337478312217,16289922415760617986,1302123111052873744,16292121434452398638,798019020118102355,2314865759236522466,11665038762972291118,12991555487817314856,10705425622576810308,3511131646463972363,9485606625525505592,10246026795535249665,1374460122777051921,4048757024768267027,2535844397272075038,3472308547493238835,3328213099561881146,4819787985275531826,5904470367576044555,6780237633495822307,1013329905239581202,1210923002393394704,1302070810445406555,3320610955369255470,148867285935853075,2314865759236526594,802355545728310817,16450317153966608354,2356548617789498000,4756082758032429342,6981162242006999264,1037147771267842274,27925444207452171,7070759193420104162,6967703183722357179,2643725180408561698,81628169354552366,16223130404046250000,13118457974754389536,17601668720988188743,1005441377729462442,16149948810845702141,12803763703115087984,4625320926567735297,17993882891389519280,518647489594798788,3747347850526152501,1945627280375759771,1945845428810105780,5620691257638460180,1946030145001954107,12803804620258390030,12803751448781273859,12806331893842713345,12973528337294769040,679851892444537265,16952024072624469019,3617273624221590539,3658316129821930019,3522444048887653170,10836278844326032162,10740511433338074774,10850875898158167563,2175856762100265523,5756218415483183673,13021628567046509808,136003142652873572,8084014245671339822,12714647117182984304,12727225645663263489,11676462408614322341,3473685986976740259,517356733303695026,505819807864594544,5404882846848516638,3315303094649116080,90079964545708039,144746324934275120,33514981864439828,144144990882497283,1007187879534112772,12030245293569280142,4770045526101074100,16188665926829382434,1225102312955556672,1261255286067167511,16216070353986105360,146085606870540592,16145405763920265986,4786243104673809,3625696840227291393,504507922]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w2,w191,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w239],[w0,w2,w3,w30,w240,w80,w177],[w243,w34,w0,w2,w3,w30,w80,w177],[w34,w170,w0,w2,w3,w30,w80,w177],[w34,w170,w2,w3,w30,w80,w177],[w244,w34,w0,w2,w3,w30,w80,w177],[w34,w251,w2,w3,w30,w80,w177],[w34,w173,w0,w2,w30,w80,w177],[w34,w0,w2,w3,w30,w80,w177,w213],[w238,w34,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w326],[w0,w327,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w328],[w329,w0,w2,w3,w30,w80,w177],[w144,w170,w0,w2,w3,w30,w80,w177],[w244,w144,w0,w2,w3,w30,w80,w177],[w144,w0,w2,w3,w30,w177,w213],[w170,w2,w3,w30,w80,w255,w177],[w173,w0,w2,w30,w80,w255,w177],[w257,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w330,w177],[w331,w0,w2,w3,w30,w80,w177],[w0,w2,w332,w3,w30,w80,w177],[w0,w2,w3,w30,w185,w80,w177],[w0,w2,w3,w185,w80,w177],[w0,w2,w3,w261,w80,w177],[w0,w2,w3,w30,w80,w177,w241],[w0,w2,w3,w30,w80,w242,w177],[w243,w170,w0,w2,w3,w30,w80,w177],[w243,w170,w2,w3,w30,w80,w177],[w243,w251,w2,w3,w30,w80,w177],[w243,w173,w0,w2,w30,w80,w177],[w243,w0,w2,w3,w95,w30,w177],[w243,w291,w0,w2,w3,w30,w80,w177],[w227,w243,w0,w2,w3,w30,w177],[w0,w2,w3,w30,w80,w177,w333],[w0,w334,w2,w3,w30,w80,w177],[w244,w170,w0,w2,w3,w30,w80,w177],[w244,w170,w2,w3,w30,w80,w177],[w170,w0,w2,w176,w3,w30,w80,w177],[w170,w0,w176,w3,w30,w80,w177],[w0,w2,w176,w3,w30,w80,w177],[w0,w176,w3,w30,w80,w177],[w269,w170,w0,w2,w3,w30,w80,w177],[w200,w170,w0,w3,w30,w80,w177],[w169,w170,w0,w2,w30,w80,w177],[w264,w170,w0,w2,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 303) (nx := stop_x_7) (decHints stop_P 3778 [3665979440937091040,3521851055449076448,14844161251778506976,1242815453099599679,1823421558301020642,1013313206372667417,9286704874510142992,1013328269138797861,4747372432742231570,147284951852920399,3129793460650640020,149795420379474676,3225213727842247116,4952341427897246283,815062533555569739,2468654459440426018,3056875667026354796,4045092439903171598,2321044857552953906,2963149885945750318,2536125687245438990,3602895271675373618,16312920463445746176,1153240411331963233,9507418093497745984,8241622563239162913,7576794140502280966,17735769026688190003,7062315338836222577,1340172278330433056,7089265952934731958,2386095428003571570,7187589063382258129,2437022882349867455,8241835938187427739,2477673756314723042,14338254753408149067,7885629891108051750,6981162271566339695,5406124289546002898,81628169363407586,16222636774864863248,2307567047253095456,153159633793168910,2585102612502356510,2170772412916957696,2314885530818568221,339089708179128832,4266812567184174923,795795320515271610,1420620955481518395,13059132399904561979,1086407033865845664,7781010365697751799,809305476930681627,1962174355837176622,13491582970981194555,2178606371450371183,4259062860750732059,4254559192402836235,12254632219822307595,2359623953908583985,12614005506221085475,10083810078020041523,16505122194745077808,2356395464438625033,17497366581345489699,216228858047882139,4014411720157233931,3751854607152780081,11479920909411563443,144685834927378659,1225103343727215363,1225278234796495840,72340228673634576,4885198899515649,805599736330813665,16155222552193606369,2337376238215104320,4612812194020627056,5351877637106769409,827292417446119593,3467812260380009380,4620695080357543984,2533197001117417520,3709615076823212212,86378945023391201,16213206049184874721,4051003326938329356,3320017339360141598,216422431702650387,16402957648003272931,1382658631549379328,4991423242187272931,2177506089499574755,1289054459521090900,509768014851550769,16362443036818563139,13092077598442316624,3904120264770333538,3482127156034547722,1216837310393071134,11724280504325387283,3760005076682999083,1369763747619614730,1014224723294307073,7301147536406020835,16393915746313188659,11935947479145709727,4131220595038639797,8192056450695226123,3839233075070321744,3467812259089040723,382835960088420400,5787372156449996832,2878368618580890628,1445729505310352676,6076569776749026112,17659828070713152596,16508877073452163259,267124173579158784,1945842015859134523,5284135238348637444,1445748137125631061,1305482102193529424,16298775738686157312,2513232832618357408,17438502906692239872,2306406104661237799,361134602735067168,6004109957120984395,3472310636393082371,4468697005157254976,5911060460798466,289079207723860404,310894970117839696,4766306081056171348,3833481586950881874,1662110218782313987,1157848283068046849,3522108538640799152,144685834977693921,16145405763920408691,4786243104673809,3625696840227291393,4602902071539363346,16150154725622472752,1216195160500723729,287704687156444384,2444930676850429472,165276549625422112,16522393336891441378,1018691065107112592,2824355281581182505,2545468516638506766,2535000402142082334,2695389337481412387,2473130177801170473,10916459787341477195,3829518456671379551,10595625268644490805,4338025628739039971,6416313711076455363,833418180217229497,4131686904419257139,3330727723472975329,63333525551683569,12757819238324908001,5997245869967019541,5850986405828439573,4851535893870207233,4198168018657424191,4851313794636330304,3553394269354670003,4630882754128728896,4986422732209340485,3698657421667149067,7940098151337497973,4616190939364397958,612378714603401987,16379978061518410544,6955076595278545664,5972618095123200802,5981684336510849845,3833519118787883056,6037976165913337685,6005536356337792307,17538513596189070094,14944627954859865015,16380101276510550880,3833534388817318736,9177864568686596981,2162540421757948732,3684621735064253187,3459677121676521696,5996558503403069472,3472331401487983072,3841663953570955776,3827552062459293055,6680269407351279845,10426366915782791438,12700121815970026469,1958592754535084513,16508892976558224613,3833440846351164806,8872660754610982437,7733210897181046073,3612768719679662178,13126345673338439670,3612746888923826209,5413984833536938556,8871622935036450485,2549351790661489275,16290717298227220003,153124865864536658,2905423406759563296,3325152832832819749,6536218631439299557,12347386623990346579,11898010327311889835,6138658332417020643,6535254489487980811,13058947248077289555,12338371677140527930,6129024548981136051,2314973358837836715,508907857678370608,1225261677448921360,1157671467854397712,1563030618706546704,1310004549046374401,3666302699338653963,8072506624361054432,288301102723506208,5021613644826149184,12732206159499929674,144763945623829056,4620695094611411715,4770059949339328560,72079194405872930,1374743670612421649,1161383509038796292,5995552390969880897,5063759085046730976,1689942160659465541,1467995448606416830,4992157061943222094,4642667941379053333,9159759797811208304,15195178342342119182,2162009785211613187,3472310655452709634,1010408169530225664,32651304264278252,8241382758407995825,14181624962372124702,1797466254378858480,16161437872393503375,17294033701673305042,17307381688966324307,5040751674519974663,3467807296610943200,288793837320486960,2532827237691687939,2436412446838591268,8205612260519846112,16177739493687128544,16154658363901272096,3325855333525358449,7998406329969488401,2733698180888789510,144692577155681280,13844073432895718147,6848849961179415296,17486618209065012471,13835339603333673864,1275647905906175488,2359024470564291296,16145407972556792606,1258218714039088961,1274907309385019671,3408326740654559665,14934251717015752524,14482326575567055103,13027627507578122719,4931752871054139244,14656760769088538135,4702111071259925268,13598294653983846721,4676341979699811436,1967737430932479980,16551964913758221548,14981208440883732288,15920712656797773044,16785832662363197211,17584857404474652916,17735444033015424537,17610283965727663236,5206687952431478295,12806339441893000543,3022395156772020073,4746590166412696347,4675377240013556156,8160617142660708852,16433114092043240512,16088261931426680609,17590482093636208224,16457316752889187138,1210305212474464]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w170,w0,w2,w3,w30,w201,w80,w177],[w0,w2,w3,w30,w201,w80,w177],[w270,w170,w0,w2,w3,w30,w80,w177],[w180,w170,w0,w2,w3,w30,w80,w177],[w265,w170,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w271,w177],[w272,w170,w0,w2,w3,w30,w80,w177],[w219,w170,w0,w2,w3,w30,w80,w177],[w170,w2,w3,w30,w80,w177,w267],[w170,w0,w2,w3,w30,w38,w80,w177],[w170,w0,w2,w3,w30,w80,w179,w177],[w170,w0,w2,w3,w30,w80,w177,w220],[w321,w170,w0,w2,w3,w30,w80,w177],[w173,w170,w0,w2,w30,w80,w177],[w170,w0,w2,w3,w95,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w127,w177],[w122,w170,w0,w2,w3,w30,w80,w177],[w116,w170,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w222,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w177,w273],[w225,w170,w0,w2,w3,w30,w80,w177],[w291,w170,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w226,w80,w177],[w170,w0,w2,w3,w30,w80,w177,w213],[w227,w170,w0,w2,w3,w30,w80,w177],[w238,w170,w0,w2,w3,w30,w80,w177],[w173,w0,w2,w30,w80,w177,w267],[w0,w2,w3,w95,w30,w80,w177,w267],[w0,w2,w3,w222,w30,w80,w177,w267],[w208,w0,w2,w3,w30,w80,w177],[w0,w2,w335,w3,w30,w80,w177],[w244,w0,w2,w295,w30,w80,w177],[w244,w0,w2,w3,w30,w263,w80,w177],[w0,w2,w3,w30,w263,w80,w177],[w244,w0,w2,w3,w336,w30,w80,w177],[w244,w0,w2,w3,w30,w38,w80,w177],[w244,w173,w0,w2,w30,w80,w177],[w244,w0,w2,w3,w95,w30,w80,w177],[w244,w116,w0,w2,w3,w30,w80,w177],[w244,w0,w2,w3,w222,w30,w80,w177],[w244,w291,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w300,w80,w177],[w0,w2,w3,w30,w301,w177],[w337,w0,w2,w3,w30,w177],[w173,w251,w0,w2,w30,w80,w177],[w251,w0,w2,w3,w95,w30,w80,w177],[w251,w0,w2,w3,w222,w30,w80,w177],[w225,w251,w0,w2,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 303) (nx := stop_x_7) (decHints stop_P 3409 [13416750138798253663,4953554193313821156,11172069144616246770,15556166577890021855,17447172693082710049,2716237983971807845,2747799533239845440,8974218538722852,16285599002842497554,2644176903411344570,4980402717147456696,3522556951531483874,5899604470074077410,1558001427851508150,2315983882422443778,13050857923849089822,4951974163667185474,12620245199943165003,4675372095988188736,10661879622375902756,6559973259183394817,11275741611430196804,2159982411433058703,10059787999547109331,12731434394556058379,3388669351152826296,8897806616869169598,13704247630537144242,5693699210943415913,7249425684597511183,16081020806332563683,4945203586544193073,3117552099496866971,4847057673960964922,14642959636303995103,6940574125806412261,4194573347362649211,3464135835171829326,3869440963823801171,4841987951860564800,222540275748180291,2535583795198710239,16358795654760190431,6074427101572849472,8881469959513436388,4747749359942320611,6940136147225166051,454516529275445750,13066087129022604891,8012430589511136098,11197534951831703029,17525229309133539510,3589182357177951872,13167228162377184085,17357155608585835593,16164321191023117341,72340297555749904,1157442700950176001,1215989564608352272,1593694829804593957,521856674059846369,4747366892566420999,2157283723783993840,14989965287787455302,16155221241391755265,3472891144964015984,1186168472793117696,9269566857725113312,17573232595362324000,10444376014920390173,1010214038773179104,2688094080116727809,51261379571744782,16145426517198249457,135985539574671857,157074096547103152,1157426204045742083,13161018272256736,16145719131697774642,94013801880224017,1158515895753048321,135985538215723488,75999343492137550,13092265056828705345,1828327244206017605,1564351145375437854,14156493473900121902,5899446410933014293,6171070151647316466,1989818195045432148,5507826988883841823,1963816943950386363,1275005868822333937,1459470549074514353,17489211073103615297,3118077220320138929,3128769621576775274,12734128213498734186,16621979881931453282,17992741849309541889,1321010991124068036,14105875673924980576,3727683460210123779,2158456804612334626,4478093645704278551,16307733928542515915,804371791893241393,2675706773574399714,16299183735312613633,17542047344366797361,231216159576508189,3747276461348696839,2531272940787476016,10038723247242785739,16366656338260101922,5994539950763030962,8583287074171593269,2451930894858928610,1017853102500966879,6253796068393488678,803380322710727499,5828455020297401131,1014169921991353634,5598338546091544356,63741165987498766,831831489522058242,4615701569145975892,2383060178606617671,919868201088447489,1228961749895537668,2036154101671267858,1905549386265518617,2369264910314729951,1157707682497618178,5841747141085692251,6991558123888652565,12687181183054780735,14922553318400267285,10025728624295632410,1014806255683838437,4755844370422447634,1153301876044734987,2506004647740768832,1449632281921002998,4819442100312558175,16289842482101114002,1014689931850753088,1028250952374193972,16380799402908431386,4844231917350159104,3837159538927472198,2442081318537794321,3544580507593543973,2159389717515072993,16074441647998877541,8012763626083393393,1165887165001178685,1225360698403459086,11233980717269639148,77460461852897809,1229288089447260423,11174017471418732807,11629949659755241793,13057125177231842145,1013843619991380274,3981713216606977555,1630077695343346432,4832814446285160704,1028250952372465889,4049912781701641240,6071101960088350542,1153168895177208116,4259855762497527918,1156881606271894448,72340172838080944,805601058860568592,1176249946394923024,3323691770052694288,6782447087830244901,1032455778182593344,1243242236472338098,16080014517188829876,2495615636176249473,1013875074281073443,72586462905893138,5995435743384548065,1234564724798985234,1234582242346733906,2513046298127569376,50135609218310926,2314852408030659118,80504046680661792,3467806901759181057,3324080795023618128,16145615633740276193,1215998150580375583,1288049147481428192,10240842372374187527,1202708800364142939,5048552285195343118,1152378014634689862,2158597743234126309,1203044108305752392,1301823974397580308,1235444319306973441,16213281030818357074,1017934604304192032,1310004474879618592,3319735735808958738,4702122087066636818,17441903153901343921,2927588376584550429,2454744418887316254,16072802489191186708,4702287017283817584,77143127441555681,1248398894154387713,2164262461742601488,9358199916515631393,3314963791942456088,226025586885201409,16213257766530125827,1621823142223746480,17429300961555319566,6076687713805787392,6188260747246251540,6137177816882619062,1520670620647600491,10039218589377340084,5918493741636826379,6923477752283684966,6035425140065591519,2464407160105268800,2536291978956562772,2387409308427034965,13065710164230677774,16297175936533868068,5828223341940514816,1019314221682409746,2458315452217955347,289427612265169185,63357218455622161,2166885854294839313,16254864487878619666,9310750666527920,2680241081127338002,16222267197752467282,144678287820579106,144678284060393504,5066687056314882,2314852416115310610,12703250492629721600,16288972853205468340,16298776240674315762,3946116592094602480,217019414774575840,1946402771115574535,6174523257472024656,10511158704384106320,253053714421851425,4195721158990000904,506375690833130208,12691145605809046062,12691339512560376580,12975013163621789969,5226936998625537,1157739569949524289,2158264016183165360,5887641777685508328,1965999021965218271,12803798619049885836,122724073421731571,1157442765409295121,16303334395802768800,16114444644517061301,7724766974269588369,16114444628096361250,16345800752047981713,4620165570766176592,2568375619736243706,2369354250267464718,2315091079373005074,16072820078137107700,1809872151835979649,4756367327250582306,77144282217419231,4688497917925474562,13194968642674895411,1225260688546521105,1518577359300751583,2473951885540397678,2657446066472951989,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w251,w0,w2,w3,w30,w226,w80,w177],[w227,w251,w0,w2,w3,w30,w80,w177],[w166,w0,w2,w3,w30,w80,w177],[w0,w3,w30,w38,w80,w179,w177],[w0,w3,w30,w38,w80,w177,w220],[w173,w0,w2,w30,w38,w80,w177],[w0,w2,w3,w95,w38,w80,w177],[w116,w0,w2,w3,w38,w80,w177],[w0,w2,w3,w30,w245,w38,w80,w177],[w0,w2,w3,w30,w245,w80,w177],[w0,w2,w3,w30,w80,w177,w338],[w210,w0,w2,w3,w30,w38,w80,w177],[w210,w0,w2,w3,w30,w80,w177],[w304,w0,w2,w3,w30,w80,w177],[w321,w0,w3,w30,w80,w179,w177],[w173,w0,w2,w30,w80,w179,w177],[w0,w2,w3,w95,w30,w179,w177],[w339,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w246,w177],[w168,w0,w2,w3,w30,w80,w177],[w306,w0,w2,w3,w30,w80,w177],[w173,w0,w2,w30,w80,w177,w220],[w340,w0,w2,w30,w80,w177,w220],[w0,w2,w3,w95,w30,w80,w177,w220],[w0,w2,w3,w222,w30,w80,w177,w220],[w307,w0,w2,w3,w30,w80,w177],[w341,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w342,w80,w177],[w173,w321,w0,w2,w30,w80,w177],[w321,w0,w2,w3,w95,w30,w80,w177],[w321,w0,w2,w3,w222,w30,w80,w177],[w195,w0,w2,w30,w80,w177],[w173,w0,w2,w30,w80,w177,w273],[w291,w173,w0,w2,w30,w80,w177],[w173,w0,w2,w30,w80,w177,w213],[w238,w173,w0,w2,w30,w80,w177],[w84,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w282],[w236,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w95,w30,w177,w213],[w285,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w343],[w0,w2,w3,w30,w80,w344,w177],[w288,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w345],[w0,w2,w3,w30,w346,w80,w177],[w274,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w222,w80,w177,w273]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 303) (nx := stop_x_7) (decHints stop_P 3353 [14074087090800505057,11831009359246166838,3945966103131541731,1157760516221055024,1216835175500219392,3534763927942410545,16073630405065970092,16226869757226324592,1024766192501498166,2177142088879705653,215611142454960437,1009666147743763970,18303192926526506911,18303160354123931412,16319107654838520095,9646763186476417538,2175294559974454240,2157734260035678688,148950991076909225,1239299781796077058,16073357013052239363,12770819555372047249,16149539974895636640,1947404275851920308,9939702825949884656,12731688245779304464,17413482351112065040,10646144176486223888,11555872752380088587,13839017229653152223,2536145744888402101,2536105148662293283,8724371960922055459,2537657302851314466,3139768370790085170,3967095895935300281,10570197060838705963,3617008567562942763,1360670799608035614,3324525131184894946,12877115910672755871,16149401260911661748,15051084794741186602,3462725146129694210,16154464648040550626,337488802252972049,16797850468045029890,9358216804109058816,1813824822954765833,12966295563851007697,288808748547047440,8133223863157787200,16222541235529650196,16403273203832791761,16154715388890254833,2173072606555542223,229123937647329761,16172460973259570689,1351099757029789715,75999540818084627,16145457655734866238,729003765843165459,16212977479098409439,1013888352422728064,6157612491006219,2157509007940650415,72340173593055350,1157442765422858241,135427814150443265,220115690986539102,18302925799391363342,9089004977455497990,602923239858897379,1305485212546752592,3098826201501798433,12766318120131694600,16145774170136980242,193719671213525970,5886293018207449093,5769481729241780240,12746738034259858848,5842737397753754290,63337553361809633,3325768747520884261,3106968206655853023,3128688796019898411,12877246160908223157,2440966544237256231,154444000611139854,1216713112618656302,144153534787351058,3315214483344859138,2306408166813868034,10569995926606196768,3315541247424345058,4625249731850465285,820182073217125023,76578854840492113,288808723563938064,7732686332719268867,5917927973363978241,1449617249522500133,1154892933533545235,72363953507409393,1157848283067846664,3522108538640799152,72340035162099937,16073400053340863216,11033238625986874465,72075190788427793,1153320696064049409,3954482845461639857,16177739494491997664,16154658363901272096,3665965486674337904,16319389120384209632,16213157606537240850,8133234917701980160,361326162838605830,1157559373233455365,1157444522283635120,12889616942021750288,373262902629564672,16145439711292625153,5620859576354997684,135427809804685794,16285582372227984899,3324538339684524053,16502608845568220709,1517189303885785889,17472559316797107025,4477513912159476253,2382969361000440499,1157510943465341441,2680575335361272622,5913545229681498033,16145723651380024593,2171544408239898897,802169747111028403,144680345676030688,72339137753907458,1490779644287254785,1522745737394380560,1215990453920325681,6908540382928179424,16167379374954242064,1225015391152111634,1153253561430311424,77125243415564544,4785143592050945,2368912100259008529,16216302483337961758,1157440566221279490,1157454795439726718,79377136360709121,1058410799487266325,77969672372289797,2729528088829235217,144619933174737742,12872170003782308529,12754758323566284322,1005434243807846428,13597501356297830263,14641820469024580156,1161944166285840914,2166814222360384014,16221981320208719906,2167017791744442626,5877666034300817026,1274995723914817873,9651694866453492153,2157550905072884063,10976822472322683321,18309688924347424529,16509698284431924996,16220609183414693393,4474675946181251119,5350805927020015125,2135233171637880591,11830417206634476465,8886740188017597941,2157577800583432361,1243346526575649210,12987048378935364427,5853293792720078144,1203652238738592689,503866682779962126,6825745624275185887,12889613423953911384,805601060822646289,1531753098661434081,12817039213020337182,6094870104129622290,1518865660372717749,1535975142559323166,1244212119306182324,16509656464440290068,7684852964384837953,12729158222330470433,2450841313040951909,17772949058358393099,16301656204929740217,3606013886273216353,7052472240749720354,3666671599460754991,3912258506612523570,2532864031116359267,4063568336038965771,2186594073713935841,97704745913228785,16213206049184874721,2186513081206944012,16235796481597903025,4632971742685618514,8864218424548646720,9981283385100787521,17664256261968180228,14675622224870865693,13007604571907093236,4906423254015166791,8906285339971912159,4991471925828298074,13016909807623802356,11924157379253417296,9478450640285983560,2158131539713765855,3941556435484365607,4121773533958912565,9846314858209164467,7735594646790500575,9947950556959310053,8893351112206154581,4225827475705002837,4183334091692712222,17510244107973306928,5994821287998084893,2535775127671616107,2536144958628503779,12836704946709802531,12840388221333741108,8870224379227874592,12817013725055234963,1013312106861039641,9286704874510142992,2513302359525905205,2175486228664759009,16087671041487881044,4851295166658524529,222087141834438579,6054037695167280436,11840866466831553540,3838208522208957717,3523278642938735443,16285599002359095854,11673860659084272816,1302251804928651778,16327551903076466658,9562913645977100399,5900305254140045282,1013339267414233682,1210923002393394704,2689358716070846811,3320580289313448673,8133291891208957461,4623070221209601069,5927372982214963679,11538592712580325954,5350351271516848722,1030603993964108352,2604534285375507272,4675486503842095698,144702374718776666,2450545356440863764,4615673137018331316,4820837268252938049,17592790823292940841,3324824589102629433,5062650904797432870,803488896335606854,4725931077244334658,1296502046871147074,2067679002694341716,142]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w310,w0,w2,w3,w30,w80,w177],[w347,w0,w2,w3,w30,w80,w177],[w348,w0,w2,w30,w80,w177,w273],[w291,w0,w2,w3,w80,w177,w273],[w349,w2,w3,w30,w80,w177],[w192,w0,w2,w3,w30,w80,w177],[w192,w2,w3,w30,w80,w177],[w225,w291,w0,w2,w3,w80,w177],[w275,w0,w2,w3,w30,w80,w177],[w0,w2,w311,w3,w30,w80,w177],[w291,w0,w2,w3,w30,w80,w247,w177],[w291,w0,w2,w3,w30,w247,w177],[w0,w2,w3,w30,w247,w177],[w291,w0,w2,w3,w290,w30,w177],[w0,w2,w3,w290,w30,w177],[w291,w0,w2,w3,w30,w80,w177,w213],[w238,w291,w0,w2,w3,w30,w80,w177],[w350,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w226,w177,w213],[w253,w0,w2,w3,w30,w80,w177],[w351,w0,w2,w3,w30,w80,w177],[w352,w0,w2,w3,w30,w80,w177],[w353,w2,w3,w30,w80,w177],[w194,w0,w2,w3,w30,w80,w177],[w194,w2,w3,w30,w80,w177],[w276,w0,w2,w3,w30,w80,w177],[w0,w2,w354,w3,w30,w80,w177],[w0,w2,w3,w30,w355,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 303) (nx := stop_x_7) (decHints stop_P 1592 [16310632734875722465,3522556000412468401,2382934236771479778,3319748938612744478,1518296013458248210,1360872267363470101,1215989834641904929,1215990453931872480,16146213985749888992,6559490737397948955,16222776347668128225,6044151624738152495,4478232924006732513,1288612638704668961,144685836537963006,72389650962395251,217492333522911489,1203079075720157957,1013345250337428769,13114915969520307519,7157163604149674016,17457344210458777450,6967864609091936515,804219228865532089,16254606007767212214,16222283758968089633,1017038450636140834,17388702868012421737,852289868638706461,816571051877800203,5839789027624032575,1519138801890234545,1202660458814643519,2160110298089985425,6135557586870591947,1320207349235521874,149183945569864958,3035462630839202018,6909104578324472590,5423570216617662960,5078729845414686948,121037280287760352,652462354730975758,1237978220352897294,10767584601781244210,4991432190817806930,2473287716114350401,2643648037881398612,1800922129301906702,3432269643408229701,5415214743022814590,3202586152044210351,5965900765387629861,1033212533509136978,6003952041105338847,10530736314666581539,7937890103827030635,4950615031617918027,10656158522638477582,11710680678733754850,15572870092251390594,12623062987077985458,5451690406270054177,9965235075849866018,17441069959397552682,8867083367900459899,16094054220213353349,13249907998712602225,1707112178642394644,9530218304842372385,4688846730003891011,1027130207177425940,3765256970944320563,4706614903577269262,6076486281226032549,3472645522326836484,6061340702851085635,6075605843854112835,4819858183582733123,1028303077172859731,1373126489348059989,1392800047652608094,1240426416231948542,873118006192250645,9952451257395392771,1670956623623926529,16362108583874200350,1382063155586501617,1376889528581821203,2158098461849905939,1439777427230417803,1215990453922422833,1143932859893944544,6779010473474056209,16213523881095463138,3594450914781737472,2381034078827831915,3319735177464127762,1302153897410961698,2464562532984755475,504529465487204833,3314938528180404738,12691144853753495809,2533979583171330820,217067866473763083,1776787037989630177,262909770760522592,5706360009277220403,4485337010052615990,12940692256378628202,2169080711551990320,3320018322949282499,7497963685903800858,17379696149794296632,12313950869025397789,1882404975424375576,16258365237893143233,9286954532205601186,3823935488359224714,4183334091693764894,11746255218892016432,3450718220617716483,16072861859546682448,7057671977969791665,914234220494847491,220114591463375534,1360874123060709390,63613481675461409,784191561483165666,16522393336891441378,2389773306475897488,239625507424439843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 220 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w2,w12,w3,w30,w80,w177],[w16,w0,w2,w3,w30,w80,w177],[w9,w0,w2,w30,w80,w177],[w52,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w33,w80,w177],[w34,w0,w2,w3,w30,w80,w177],[w71,w0,w2,w3,w30,w80,w177],[w144,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w255,w177],[w243,w0,w2,w3,w30,w80,w177],[w85,w0,w2,w3,w30,w80,w177],[w170,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w267],[w244,w0,w2,w3,w30,w80,w177],[w251,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w38,w80,w177],[w0,w2,w3,w30,w80,w179,w177],[w0,w2,w3,w30,w80,w177,w220],[w321,w0,w2,w3,w30,w80,w177],[w173,w0,w2,w30,w80,w177],[w0,w2,w3,w95,w30,w80,w177],[w0,w2,w3,w30,w80,w127,w177],[w122,w0,w2,w3,w30,w80,w177],[w116,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w222,w30,w80,w177],[w0,w2,w3,w30,w80,w177,w273],[w225,w0,w2,w3,w30,w80,w177],[w291,w0,w2,w3,w30,w80,w177],[w0,w2,w3,w30,w226,w80,w177],[w0,w2,w3,w30,w80,w177,w213],[w227,w0,w2,w3,w30,w80,w177],[w238,w0,w2,w3,w30,w80,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 220) (nx := stop_x_8) (decHints stop_P 3312 [504526814786815856,506377705105850882,8295894603104641143,15806350493016195504,1091851497798922352,1111108659251197704,17358857718218155785,12695729821637611489,2534077252159363845,279491170727308303,10407959958905122935,8316749074088906866,8102100785404424896,3472310636393203568,144711153560342384,9363018816924877571,585283293474320432,3390967677931616287,15806281533401014575,2030711705767884763,141742335463897179,17833646773480060807,3419691686628398914,3424758346280376710,3179302883982716809,8586438469337003817,5704103058443151371,1005624204620632242,824882859580109432,2820575164174299794,5413972333585442606,13222814019364784971,12829383912565290160,504529467091782432,17799073962052233586,504438488136970310,7601680605972231,9255021322121005826,12896349294549991879,3013737398215995602,5722794677535011625,10885023789189396229,2365081338976478099,8585466967694727975,940452524893867394,5412799463478339663,8255696385700561119,3400008752163887474,2823237055089156159,13351848130931795751,11887615809790364564,1439271686500854057,9729753246721312624,10624157743607476252,8212155745310901104,4139494642552959712,3472310646869094448,12695729821521215920,2533568981429345024,13272964830564393145,8968980457468737334,10631472093483139978,3634185690318153587,10595624823869536286,3764784161118979891,3978705365745744439,1006733988917283639,13333937160593246888,32334681253821072,16647282486627402247,3467808960915985392,360770685976903728,988358720314716192,8021005151227086599,10713824949709189766,409637708528038482,8859551920843829079,3870144063579043507,13360836145638192825,15050843808494956438,9469752678871821119,8319137192273850655,8311515386764838136,6004269666899555187,13470518734618843224,6516521298950330104,506381661738325683,13290245768197113607,17829899604297590541,32335378403855885,8104354456256250375,1946030235013096160,11575852619277206016,17556053941097214632,16932249784209129331,8268453649547263919,17926733190509910908,6627411845339793467,10335653869649329263,9853712909307655871,13226046743607759591,17590856700061499637,15347228852220065778,13900223872849670375,17822447930007051128,2879905449496606487,10113831713015303259,14698552418406009947,17689937016491733887,9194090392603557735,3472310636393213450,2163821774219507568,8101976833462960385,6558651751004663920,8102217028151406849,1276755318662088576,3679827645136570658,8356363075262547720,8200228978143316031,14119208266220115377,17352888318707227483,1753784179505062173,2149826449330631031,4572653628107485871,2734496052860257271,8149013598645456369,4545562557616754449,17680944421004054044,8103951626634465637,504905018490515568,659498959169762743,5546309867003098935,504526333750054007,607764960898918146,3467808961918300279,3479877336550191152,10374030404466967984,3715226215742645024,3386909289831478415,15019612638000841220,16151579555519280896,6408685562809718562,144252033502218179,10389945468808704075,10912904663937846768,590695680778118799,946283124554642283,4123375354482849631,17077767468019224320,507445507748012064,10304849496411959403,8683081315248012325,5778259199141105788,5789008436360906160,10531301746689411471,8589018268497938096,1067166954331387189,14415442397658677292,13763848193333079808,508010041684525322,1157443229362094366,144892268657448903,1160944499304893263,580327188689783439,3654936948333576283,2956436173222955250,9253498874790490591,16070821503695263411,578718807672753713,653797046334099547,17501119097239268120,216737957648848909,72340366111702787,7886132831355410575,1004412600158777376,6855367449914704344,14419431456198304025,9908217705275858417,17436197294945541769,17757563197426995471,11492964084882340026,17875061315908728527,10995975610806472464,17410776107234336399,16721294434667310513,8828214122564454570,8002485942071523595,12108196289762344873,12090045474012691082,2159661888559878328,6895569099065698371,13307495377273399464,12154794141781986208,10672959965819928760,12108922706206783626,2921193456267923640,2531918170401715486,5931865193846043282,2788416614535405746,3698777066585241895,10440869338325461333,2675341049334040843,12868309335516862867,3980128597648554294,13355486650796948511,10652171959218550912,12939039002952153589,5982455321783908656,3940899894636622675,3697654354318445459,10428428034479844181,2892319673395007672,9389203882059441959,12214471065867092594,2159618979813425800,9561977697684546069,15848873701615530210,2850512663315895794,5416879465817451154,9286224127533468450,831208261524540335,1135183356423184562,10428525500924802047,13371388552158247289,7348607163943194800,13977326858577613199,11028067231580406265,4596199667927681803,9275457555034510843,10428379128439332363,17985137828111810745,1049537310739008473,12877463769710639371,1548997655368114676,1666562146548183585,6851996013214962222,5857795623102650135,17704187731446722897,7286252544211409845,4551191574136301852,12791719470003232554,11488938945445320726,1896542749645707029,2056202291867557655,1826237758347776385,1238438159108872281,11027935647775526385,2950163965811165963,12889595793613361889,16250973110492269328,17359433773901745040,2821259779246503197,8226993084297925087,11813605152416642482,13786046109501107039,9322978541958471158,12887600853536380831,8643154195654013684,6857062661892532210,5413972347410079530,17963624846190754123,16112089404241684984,12997915823663192913,12261346809819102172,9940980988250753880,11905535402244921978,12057496822534966106,6510618145332024744,5949500497900099672,13426823309376923662,11094713031786337616,10590274657920845189,3941553537792734097,12786130688087758975,3320018322949281590,3567274946754341655,1197691516532511083,14319218867356527451,2157533762809929601,10817073154823919926,1636692787679829893,9831822109155688840,5584870108636602847,2055919720305099085,829102926859895169,1247462949300308057,835711406423084529,5256010276266792330,1886473971691524833,1015967294436771098,9333025303831074984,2158195585997741957,6572777997390279638,17734602182985352069,2177637116240565939,16362689686587061941,4374001855354873842,6139347853414484782,17679306089196217707,27576124003665437]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 32 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w3,w30,w80,w177]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 32) (nx := stop_x_9) (decHints stop_P 64 [4111221000535752060,1121669054206909468,1129732465043165690,12808745031409979644,357979132169869261,15794396362146860365,15788735310635784988,3454526779946143967,1292567396712653553,7130658281088734223]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12299788739411954909
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 10) (p3 := 42) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127576__k13

theorem PEqualNP.Outside.V_meta_127576__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299788739411954909 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299788739411954909 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127576__k13.upper, PEqualNP.Outside.V_meta_127576__k13.lower⟩
