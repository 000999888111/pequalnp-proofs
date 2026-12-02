import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127545__k13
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
def w1 : Nat := 17506321826814554866
def w2 : Nat := 12153149036796881064
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 2459565876494606882
def w6 : Nat := 18229723555195321596
def w7 : Nat := 868082074056920076
def w8 : Nat := 14757395258967641292
def w9 : Nat := 15914838024376868060
def w10 : Nat := 18085043209519168250
def w11 : Nat := 3472328296227680304
def w12 : Nat := 5787213827046133840
def w13 : Nat := 17216961135462248174
def w14 : Nat := 18374966859414961920
def w15 : Nat := 17149969068787297792
def w16 : Nat := 10127624197330734220
def w17 : Nat := 4919131752989213764
def w18 : Nat := 17197820544983690922
def w19 : Nat := 16861734294521965056
def w20 : Nat := 4539697694678990592
def w21 : Nat := 6076574518398440532
def w22 : Nat := 13889313184910721216
def w23 : Nat := 18350759642045021866
def w24 : Nat := 14699973487531969536
def w25 : Nat := 12610271374108307200
def w26 : Nat := 1080880403494997760
def w27 : Nat := 16927600444109941482
def w28 : Nat := 18158790778715962368
def w29 : Nat := 12587190073825341102
def w30 : Nat := 14916149568230969088
def w31 : Nat := 3674993371882992384
def w32 : Nat := 12658122850304700330
def w33 : Nat := 6124988953138320640
def w34 : Nat := 18388477864458649392
def w35 : Nat := 18432388630850633676
def w36 : Nat := 17294086455919964160
def w37 : Nat := 67555025218437360
def w38 : Nat := 18422818335611355050
def w39 : Nat := 13455272147882261178
def w40 : Nat := 3684563667122271010
def w41 : Nat := 17339123139398922400
def w42 : Nat := 18062524867779689130
def w43 : Nat := 16204198715729174752
def w44 : Nat := 1012762419733073422
def w45 : Nat := 1157442765409226768
def w46 : Nat := 12731870419501494448
def w47 : Nat := 14738254668489084040
def w48 : Nat := 1083695196212432650
def w49 : Nat := 57421771435671756
def w50 : Nat := 6144129543616877892
def w51 : Nat := 17348130476094714048
def w52 : Nat := 12316969972951591662
def w53 : Nat := 17307597460963651632
def w54 : Nat := 12320347724212513530
def w55 : Nat := 14770906264011328764
def w56 : Nat := 18446462603027742720
def w57 : Nat := 18422537230001766400
def w58 : Nat := 2305561534773788672
def w59 : Nat := 6143003626529903936
def w60 : Nat := 18437736878747680768
def w61 : Nat := 63051356870541536
def w62 : Nat := 2233819500556328704
def w63 : Nat := 13811061947366031274
def w64 : Nat := 16141147358858633216
def w65 : Nat := 18438018216285503456
def w66 : Nat := 11574427654092267680
def w67 : Nat := 18374686483949813760
def w68 : Nat := 71776119077928960
def w69 : Nat := 18446457079699798778
def w70 : Nat := 18445883091680293104
def w71 : Nat := 6148627697226764368
def w72 : Nat := 18389041707765399552
def w73 : Nat := 18229710309516177648
def w74 : Nat := 14757170082422194176
def w75 : Nat := 18432107379212156928
def w76 : Nat := 17365019180859715824
def w77 : Nat := 18432387754677305088
def w78 : Nat := 3689292520605548544
def w79 : Nat := 18445899584354713584
def w80 : Nat := 217017207094444032
def w81 : Nat := 3689517697150995660
def w82 : Nat := 14355223815585792
def w83 : Nat := 57420895262343168
def w84 : Nat := 18446687779573189836
def w85 : Nat := 18374967735588290508
def w86 : Nat := 225176545447116
def w87 : Nat := 18389322083230547712
def w88 : Nat := 14757394382794312704
def w89 : Nat := 3689348595698578176
def w90 : Nat := 18446742978492890880
def w91 : Nat := 9570295239278626
def w92 : Nat := 144680345676153346
def w93 : Nat := 12297818344407081120
def w94 : Nat := 18288271243717967308
def w95 : Nat := 3689294728218739202
def w96 : Nat := 18374697479066094080
def w97 : Nat := 11577242446809702570
def w98 : Nat := 12249977906276641280
def w99 : Nat := 12297652730468108800
def w100 : Nat := 3689295819140432640
def w101 : Nat := 18432332555757604044
def w102 : Nat := 18432385332315749580
def w103 : Nat := 2449995581255328256
def w104 : Nat := 723401728380766730
def w105 : Nat := 47851476196393130
def w106 : Nat := 12297641735351828480
def w107 : Nat := 6148820867675914240
def w108 : Nat := 18446727516610621680
def w109 : Nat := 720586935663331840
def w110 : Nat := 17654379923751630080
def w111 : Nat := 18446473641093696010
def w112 : Nat := 11038065953290
def w113 : Nat := 17364456273855836410
def w114 : Nat := 15982393049595305420
def w115 : Nat := 17721934948970067440
def w116 : Nat := 18085032171453214960
def w117 : Nat := 3689330050029789730
def w118 : Nat := 1085097073538173450
def w119 : Nat := 18374873400926579200
def w120 : Nat := 71776849222369450
def w121 : Nat := 15987159432502824140
def w122 : Nat := 17723336826295808240
def w123 : Nat := 18398892232440938240
def w124 : Nat := 12250071364765024000
def w125 : Nat := 18446479095702163200
def w126 : Nat := 16492674420480
def w127 : Nat := 18374950366740541440
def w128 : Nat := 18442505391958978800
def w129 : Nat := 12297828652328593920
def w130 : Nat := 6148914326164296960
def w131 : Nat := 1085102528146640640
def w132 : Nat := 17365863605790044400
def w133 : Nat := 18446650250148948650
def w134 : Nat := 187647121205930
def w135 : Nat := 280375465148160
def w136 : Nat := 262705969688302
def w137 : Nat := 71209853409623292
def w138 : Nat := 17361394228461047824
def w139 : Nat := 18229445395933298688
def w140 : Nat := 17361376567555522560
def w141 : Nat := 18229463056838823952
def w142 : Nat := 1081127716301893614
def w143 : Nat := 1081144286285725440
def w144 : Nat := 17577817561837401072
def w145 : Nat := 18229705894289796332
def w146 : Nat := 14771525306237779968
def w147 : Nat := 17578658688232845552
def w148 : Nat := 18445618178097414144
def w149 : Nat := 18230289820863627264
def w150 : Nat := 18445878676453911788
def w151 : Nat := 71192192504098028
def w152 : Nat := 1152640029898506240
def w153 : Nat := 17072280789786094828
def w154 : Nat := 18442521884633399280
def w155 : Nat := 18446639212082995360
def w156 : Nat := 278159262022908
def w157 : Nat := 17294102948594384640
def w158 : Nat := 70932776479359228
def w159 : Nat := 144940844032650990
def w160 : Nat := 18437984131425034464
def w161 : Nat := 16212924440009236704
def w162 : Nat := 18216212550151634124
def w163 : Nat := 18442259238793253136
def w164 : Nat := 18229670572478745804
def w165 : Nat := 1148435428713435120
def w166 : Nat := 3675837796813320960
def w167 : Nat := 14771750482783227084
def w168 : Nat := 18446550907555369040
def w169 : Nat := 3689310181511073808
def w170 : Nat := 18445843354642861260
def w171 : Nat := 18229688233384271068
def w172 : Nat := 18397292786619535440
def w173 : Nat := 57646071807790284
def w174 : Nat := 3679458557323907088
def w175 : Nat := 18436853816291548380
def w176 : Nat := 1167294389596393488
def w177 : Nat := 17365775344212091050
def w178 : Nat := 17361553176610775200
def w179 : Nat := 18445899635894321148
def w180 : Nat := 18445805816628685480
def w181 : Nat := 18230475268961577130
def w182 : Nat := 18229630835441313960
def w183 : Nat := 18388384337250789920
def w184 : Nat := 3530576548220313770
def w185 : Nat := 17362397610131038370
def w186 : Nat := 17577728157798146720
def w187 : Nat := 3688485616509526560
def w188 : Nat := 3688504376926679856
def w189 : Nat := 3473155068842418210
def w190 : Nat := 868152717679021132
def w191 : Nat := 1080968708022624080
def w192 : Nat := 18445880875477167852
def w193 : Nat := 18230550327810059502
def w194 : Nat := 1085086035472220160
def w195 : Nat := 18442521541036015520
def w196 : Nat := 1080968364425240320
def w197 : Nat := 260498356497644
def w198 : Nat := 18158773186529913856
def w199 : Nat := 18445899567174844396
def w200 : Nat := 70932707759882476
def w201 : Nat := 216193672885048064
def w202 : Nat := 18374967890207113200
def w203 : Nat := 18374702976624234240
def w204 : Nat := 18374967941746720764
def w205 : Nat := 18374689782484697856
def w206 : Nat := 67818908009165040
def w207 : Nat := 1084258154755919628
def w208 : Nat := 17294087486712115440
def w209 : Nat := 12731852758595969184
def w210 : Nat := 6147507294877799760
def w211 : Nat := 67835400683585520
def w212 : Nat := 12295014589755599520
def w213 : Nat := 18441940234392235758
def w214 : Nat := 18445896337359437052
def w215 : Nat := 17357120220604457184
def w216 : Nat := 18442520853841248000
def w217 : Nat := 18379188984066604800
def w218 : Nat := 3674937296789962752
def w219 : Nat := 8319081243147980880
def w220 : Nat := 14700029562624999168
def w221 : Nat := 18442240478376099840
def w222 : Nat := 18378908608601456640
def w223 : Nat := 17365598692207165440
def w224 : Nat := 5836471947981967440
def w225 : Nat := 216176080698999552
def w226 : Nat := 3472310635322155040
def w227 : Nat := 18446518678120772352
def w228 : Nat := 18442428082547632800
def w229 : Nat := 14973571339666640844
def w230 : Nat := 935637099275357436
def w231 : Nat := 264913582878960
def w232 : Nat := 18374311181117467306
def w233 : Nat := 18445898553562562304
def w234 : Nat := 216453157629263616
def w235 : Nat := 92719754007636
def w236 : Nat := 17361640450346250240
def w237 : Nat := 18229722472863562752
def w238 : Nat := 17361377598347673840
def w239 : Nat := 18229446478265057532
def w240 : Nat := 18158791861047721212
def w241 : Nat := 18446480263933267984
def w242 : Nat := 1084522862180368332
def w243 : Nat := 18432372086636605632
def w244 : Nat := 18432123923426184972
def w245 : Nat := 14974412466062085324
def w246 : Nat := 17348147020308742092
def w247 : Nat := 17577605424812667648
def w248 : Nat := 14771737443262513392
def w249 : Nat := 3689345503322124336
def w250 : Nat := 71777149870080240
def w251 : Nat := 3675205508907725808
def w252 : Nat := 4543906625191097088
def w253 : Nat := 18374910784321932288
def w254 : Nat := 71776995251257548
def w255 : Nat := 13527593556008217258
def w256 : Nat := 17524614461899665408
def w257 : Nat := 14754073788958179312
def w258 : Nat := 3743336746938728688
def w259 : Nat := 4554000141936430848
def w260 : Nat := 18216159773593488588
def w261 : Nat := 1152641060690657520
def w262 : Nat := 18379172491392184320
def w263 : Nat := 1152656522572926720
def w264 : Nat := 17365862574997893120
def w265 : Nat := 1081145317077876720
def w266 : Nat := 18442256971050520320
def w267 : Nat := 18422724877122972330
def w268 : Nat := 18442241509168251120
def w269 : Nat := 14770906057852898508
def w270 : Nat := 14973568041131756748
def w271 : Nat := 12321754755499010730
def w272 : Nat := 18084954904991541930
def w273 : Nat := 18374386239965949678
def w274 : Nat := 18445899429735890892
def w275 : Nat := 216228857257145088
def w276 : Nat := 868294004923223244
def w277 : Nat := 3688504170768249600
def w278 : Nat := 14973624116224786380
def w279 : Nat := 1085350949055099120
def w280 : Nat := 14771750688941657340
def w281 : Nat := 3674993578041422640
def w282 : Nat := 18432335854292488140
def w283 : Nat := 12659524727630441130
def w284 : Nat := 18216215848686518220
def w285 : Nat := 13563781601833008
def w286 : Nat := 14770959040569474300
def w287 : Nat := 72056494543077120
def w288 : Nat := 18229723349036891340
def w289 : Nat := 18229670778637176060
def w290 : Nat := 18216212756310064380
def w291 : Nat := 3458817291183992832
def w292 : Nat := 13511005043687472
def w293 : Nat := 3472275313511104512
def w294 : Nat := 14974187289516638208
def w295 : Nat := 281251638476748
def w296 : Nat := 13902824189954408688
def w297 : Nat := 17361588498421825728
def w298 : Nat := 1085099281151364108
def w299 : Nat := 13889366167627297008
def w300 : Nat := 17293822573129236480
def w301 : Nat := 18446726485818470400
def w302 : Nat := 281406257299440
def w303 : Nat := 4222124651642880
def w304 : Nat := 67553994426286080
def w305 : Nat := 18446463633819894000
def w306 : Nat := 1080863910820577280
def w307 : Nat := 14757448241684217084
def w308 : Nat := 14757451334060670924
def w309 : Nat := 17361657973812822000
def w310 : Nat := 1152651755159226504
def w311 : Nat := 6124988953708754688
def w312 : Nat := 12297829381900372104
def w313 : Nat := 18446736003466000520
def w314 : Nat := 18446648042535749768
def w315 : Nat := 18446650250148939912
def w316 : Nat := 12153149036257904776
def w317 : Nat := 14276471295228
def w318 : Nat := 1152654100211371212
def w319 : Nat := 18379185737071328268
def w320 : Nat := 18422818335609126792
def w321 : Nat := 18446738211079190664
def w322 : Nat := 18446740556131335372
def w323 : Nat := 6148908829178818560
def w324 : Nat := 12297827036848228488
def w325 : Nat := 17447774138256125952
def w326 : Nat := 18446744072850558156
def w327 : Nat := 18379132960513182732
def w328 : Nat := 18062524867743905928
def w329 : Nat := 12297829379609722880
def w330 : Nat := 17361641274979971264
def w331 : Nat := 18446744069414584320
def w332 : Nat := 1030792151280
def w333 : Nat := 2459565875921944576
def w334 : Nat := 768438411823941768
def w335 : Nat := 12320347723641948408
def w336 : Nat := 18446687985731620092
def w337 : Nat := 18446727310452191424
def w338 : Nat := 3689348813882916864
def w339 : Nat := 12252792698994076170
def w340 : Nat := 12297828695278266890
def w341 : Nat := 1152657398746255308
def w342 : Nat := 1085103558938791920
def w343 : Nat := 17361641544754446540
def w344 : Nat := 18162168529976884236
def w345 : Nat := 18446463685359501564
def w346 : Nat := 1082331758844
def w347 : Nat := 280581623578416
def w348 : Nat := 18446515585744318512
def w349 : Nat := 71776325236359216
def w350 : Nat := 264707424448704
def w351 : Nat := 17361658025352429564
def w352 : Nat := 17361376773713952816
def w353 : Nat := 18446674740052476144
def w354 : Nat := 212137024733424
def w355 : Nat := 17361429344113668096
def w356 : Nat := 18442521678474969024
def w357 : Nat := 18379189035606212364
def w358 : Nat := 67607801776582896
def w359 : Nat := 17294086662078394416
def w360 : Nat := 263882790727680
def w361 : Nat := 3689345297163694080
def w362 : Nat := 18446743854666219468
def w363 : Nat := 17365863666171248640
def w364 : Nat := 18374967065573392176
def w365 : Nat := 18374914082856816384
def w366 : Nat := 1085102579686248204
def w367 : Nat := 18446744009285042160
def w368 : Nat := 17361641541520588800
def w369 : Nat := 52982716575792

def s0_T : Nat := 6365935209750747224
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,64]
def s0_QM : List Nat := [1,2,4,32,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 15625477333024561368
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [2,4,32]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 8536140394893047414
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64]
def s2_QM : List Nat := [1,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w0,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w8,w10],[w11,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6778020863583215120
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,3,[1,3,2],false),(18374966859414961920,4,[0,2,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,9,10,11,12,14],[0,1,2,5,6,8,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,512,1024,2048,4096,16384]
def s3_QM : List Nat := [1,2,4,32,64,256,8192,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 255 6 8 256 1103823438081 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,3,4,2,5,6]]
def s3_d_3 : List (List Nat) := [[w12,w13,w3,w14],[w0,w15,w13,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w13,w3,w14],[w0,w8,w3,w10,w14],[w12,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 9 [14046802176]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 18 [16150226440581808896,7717]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 8680820740569200760
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64]
def s4_QM : List Nat := [2,4,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,1,2,5]]
def s4_d_1 : List (List Nat) := [[w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w0,w3],[w4,w3],[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 3 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 3) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2296870857426870240
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[5,6,9,12],[1,2,4,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,512,4096]
def s5_QM : List Nat := [2,4,16,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 4 5 32 33825 1048575 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1760]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 8970181431921507452
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64]
def s6_QM : List Nat := [1,2,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w8,w3],[w17,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 4491283259939110484
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true),(6148914691236517205,4,[3,1,2],false),(18374966859414961920,4,[1,2,0],false),(3689348814741910323,3,[0,3,2],false),(1085102592571150095,3,[0,3,1],false),(17361641481138401520,3,[3,1,0],true)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(0,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,4,6,9,10,11,12,13],[0,1,3,5,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,16,64,512,1024,2048,4096,8192]
def s7_QM : List Nat := [1,2,8,32,128,256,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[4,1,3,0,5,6,2,8,9,10,11,17,12,27,15,16],[19,21,13,23,14,31,32,33,18,38,20,41,24,25,7,26],[42,22]]
def s7_d_3 : List (List Nat) := [[w8,w15,w18,w3],[w0,w8,w19,w3],[w20,w0,w6,w14],[w21,w0,w22,w14],[w8,w3,w23,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 5 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w0,w22,w8,w10,w14],[w0,w24,w13,w3,w14],[w0,w8,w15,w3,w14],[w0,w8,w15,w3],[w0,w25,w8,w3,w14],[w7,w12,w0,w8,w14],[w26,w12,w0,w8,w14],[w0,w8,w27,w3,w14],[w20,w0,w8,w3,w14],[w0,w22,w6,w14],[w21,w0,w8,w3,w14],[w0,w24,w3,w6,w14],[w0,w8,w3,w28,w14],[w0,w29,w8,w3,w14],[w0,w8,w30,w3,w14],[w7,w31,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 21 [219050377576719891,1159337]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w0,w8,w18,w3,w14],[w8,w18,w3,w14],[w0,w32,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 4 [26422]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ s7_d_4_1)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 s7_l_4_1)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 19 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w8,w13,w3,w14],[w17,w0,w8,w3,w14],[w33,w0,w8,w3,w14],[w0,w22,w8,w3,w14],[w0,w8,w3,w6,w14],[w7,w0,w8,w3,w14],[w0,w24,w8,w3,w14],[w26,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 19) (nx := s7_x_4) (decHints s7_P 170 [4864779374873870609,76846114055730003,842191829182055429,2382761904988754635,3458842590690128145,15785978714069971488,6822957125701995328,2319353878611698427,2024561821435515074,5774216981931627200,1534619311784271936,2620067717752947504,34]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 8 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 8) (nx := s7_x_5) (decHints s7_P 24 [13443562694153175409,12837168455395751857,3]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 1517736233240892688
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [16,256,1024]
def s8_QM : List Nat := [1,4,32,64,512,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 3 6 64 4161 262143 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32,64]
def s9_QM : List Nat := [1,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 4 2 4 85 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 2292367189078974416
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,3,[1,3,0],true)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[(3,0,1),(3,3,2)]),(2,[]),(3,[]),(1,[]),(0,[]),(0,[(2,0,1)]),(1,[(3,0,1)]),(0,[(1,1,2)]),(1,[(3,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,7,8,9,11,12],[0,2,5,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,128,256,512,2048,4096]
def s10_QM : List Nat := [1,4,32,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 10 10 63 7 6 64 69810262081 4398046511103 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[4,2,3,5,0,1,10,11,6,7,12,13,8,9,14,15],[16]]
def s10_d_3 : List (List Nat) := [[w0,w8,w3,w34],[w0,w8,w30,w3],[w11,w0,w3,w34],[w11,w0,w30,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 4 [21588]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w22,w3,w14],[w11,w0,w8,w3,w14],[w11,w0,w3,w14],[w0,w8,w3,w14,w35],[w31,w0,w8,w3,w14],[w0,w8,w36,w3,w14],[w37,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 23 [1770363761914356241,185138809761]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 7 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 7) (nx := s10_x_4) (decHints s10_P 22 [12038791535448163072,41447696568497]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9205498103099064256
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,1024,2048,4096,8192,16384]
def s11_QM : List Nat := [4,8,16,32,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 7 5 32 1108378657 34359738367 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2272]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9185231595533533048
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,6,9,10,11,13,14],[1,2,7,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,512,1024,2048,8192,16384]
def s12_QM : List Nat := [2,4,128,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 8 4 16 286331153 4294967295 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1248]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 6221254864074593878
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4,16]
def s13_QM : List Nat := [1,8,32]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 3 3 8 73 511 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,1,2,5]]
def s13_d_1 : List (List Nat) := [[w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w8,w6],[w0,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 3 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 5 [274960]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3847258686190007652
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,2,1],false),(18374966859414961920,3,[2,1,0],true),(3689348814741910323,3,[0,2,3],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(2,[(0,0,1)]),(3,[]),(1,[(0,0,2)]),(1,[(3,0,2)]),(2,[(2,1,2)]),(4,[]),(0,[(3,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,5,6,8,10,12,13],[0,1,3,4,7,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,32,64,256,1024,4096,8192]
def s14_QM : List Nat := [1,2,8,16,128,512,2048,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,4,6,1,0,10,3,12,13,14,18,15,9,20,22,5],[7,16,17,19,21,26,27,33,11,34,36,38,39,8,23,24],[25,28,29,30,31,32,35,37,40,41,42,43,44,45,46]]
def s14_d_3 : List (List Nat) := [[w8,w27,w3,w38],[w39,w8,w3,w38],[w40,w0,w8,w41],[w8,w41,w42,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [4]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w0,w22,w13,w3,w14],[w11,w0,w13,w3,w14],[w0,w8,w43,w13,w14],[w0,w8,w43,w3,w14],[w0,w8,w43,w14],[w44,w0,w8,w13,w14],[w45,w0,w8,w3,w14],[w0,w46,w8,w3,w14],[w11,w17,w0,w3,w14],[w0,w8,w9,w3,w14],[w11,w12,w0,w8,w14],[w40,w0,w8,w3,w14],[w0,w8,w41,w3,w14],[w0,w8,w41,w14],[w0,w22,w8,w3,w38],[w11,w0,w8,w3,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 25 [2615254656537748227,1134972826333787]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w0,w47,w8,w3,w38],[w40,w0,w8,w3,w38],[w0,w8,w41,w3,w38],[w0,w8,w41,w38],[w48,w0,w8,w38],[w33,w0,w22,w8,w3],[w11,w33,w0,w8,w3],[w0,w8,w27,w3,w14],[w0,w22,w3,w14,w35],[w0,w39,w8,w3,w14],[w11,w0,w3,w14,w35],[w49,w11,w0,w3,w14],[w50,w0,w8,w3,w14],[w0,w8,w51,w3,w14],[w0,w52,w8,w3,w14],[w0,w8,w53,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 28 [5269874847437291922,2450832551282131534,0]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w0,w8,w53,w14],[w0,w54,w8,w3,w14],[w0,w8,w55,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 6 [2433458]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ (s14_d_4_1 ++ s14_d_4_2))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 (LevelN_append s14_l_4_1 s14_l_4_2))
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 35 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w8,w13,w3,w14],[w17,w0,w8,w3,w14],[w12,w0,w8,w3,w14],[w0,w8,w3,w14,w38],[w0,w8,w3,w38],[w33,w0,w8,w3],[w0,w22,w8,w3,w14],[w11,w0,w8,w3,w14],[w0,w8,w3,w14,w35],[w49,w0,w8,w3,w14],[w37,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 35) (nx := s14_x_4) (decHints s14_P 230 [7713426401664192512,3819058059442075571,3653859679523707059,16154431796327127888,1306343032886672177,2547951901137420837,12991390886303499043,12412564649680185035,13672291533106057232,3732264966088080398,14701432893378535733,4265674185079337738,2529646454423022523,2166813118181409281,2382456705116159682,2040448535296619314,3553970264181051681,219866599987]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 11 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 11) (nx := s14_x_5) (decHints s14_P 26 [12756077266953338992,4265218577370133415,3]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 18326552424675081812
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,512]
def s15_QM : List Nat := [1,2,8,256]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 3 4 16 273 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6293313557640927062
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,256,512,1024]
def s16_QM : List Nat := [1,8,32,2048,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 6 5 32 34636833 1073741823 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2272]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 17872807838624577544
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,2048,8192,16384]
def s17_QM : List Nat := [2,4,128,256]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 18307411834196524560
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,9,10,12],[0,5,6,8])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,512,1024,4096]
def s18_QM : List Nat := [1,32,64,256]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 15564677810327967744
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2048,4096,16384]
def s19_QM : List Nat := [8,64,256,512,1024,8192]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 63 3 6 64 4161 262143 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 18437737153625587776
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,6,14),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[0,3,1,4],false),(71777214294589695,4,[0,4,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,21,22,23,25,27,30],[2,4,5,7,11,14,17,19,20])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,2097152,4194304,8388608,33554432,134217728,1073741824]
def s20_QM : List Nat := [4,16,32,128,2048,16384,131072,524288,1048576]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2]]
def s20_d_5 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 12 [36430197952512]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 15384531076412134784
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[7,8,10,14,15],[3,5,6,9])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [128,256,1024,16384,32768]
def s21_QM : List Nat := [8,32,64,512]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 5 4 16 69905 1048575 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 4605587303378343232
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,10,12,14,17,23,27,29],[2,4,7,11,13,16,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,1024,4096,16384,131072,8388608,134217728,536870912]
def s22_QM : List Nat := [4,16,128,2048,8192,65536,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [114656]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 3996879249280058496
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,7,[0,4,2,3],false) := mkSlice (w := 2) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,7,[0,4,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[7,10,14,22,25,26],[2,3,5,6,9,12,23,27,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [128,1024,16384,4194304,33554432,67108864]
def s23_QM : List Nat := [4,8,32,64,512,4096,8388608,134217728,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 6 9 512 35253226045953 18014398509481983 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [126944]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 2296836085371633728
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,6,14),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (5787213827046133840,4,[3,4,1],false) := mkSlice (w := 4) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (17361376567555522560,4,[3,0,1],false) := mkSlice (w := 20) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
def s24_Z : List SliceD := [(3689292520605548544,4,[0,2,3],false),(4919131752989213764,4,[3,4,2],false),(6148820867675914240,4,[1,2,3],false),(5787213827046133840,4,[3,4,1],false),(17361376567555522560,4,[3,0,1],false),(71777214294589695,4,[0,4,1,2],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(3,[(0,0,1)]),(0,[(3,0,1)]),(5,[]),(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,21,22,23,25,26,28],[2,4,5,7,9,10,12,14,16,17,18,20,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,2097152,4194304,8388608,33554432,67108864,268435456]
def s24_QM : List Nat := [4,16,32,128,512,1024,4096,16384,65536,131072,262144,1048576,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 32767 7 15 32768 (ofL [35185445863425,1073774593]) (ofL [1152921504606846975,35184372088831]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[3,1,4,5,9,0,8,2,10,11,12,14,13,15,6,7],[16,17,18,19,20,21]]
def s24_d_3 : List (List Nat) := [[w43,w14,w57,w38],[w58,w0,w43,w14],[w59,w43,w14,w56],[w0,w43,w14,w60],[w61,w62,w0,w56],[w63,w43,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [85]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 6 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w43,w14,w38,w56],[w13,w3,w14,w57,w38],[w0,w64,w43,w14,w56],[w0,w43,w14,w65,w56],[w61,w0,w43,w14,w56],[w62,w0,w43,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 6) (nx := s24_x_3) (decHints s24_P 27 [5859329725401862485,49868398486731289]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 6 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w13,w3,w14,w38,w56],[w0,w43,w14,w56],[w66,w22,w14,w56],[w0,w8,w3,w14,w57,w38],[w0,w8,w3,w14,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 6) (nx := s24_x_4) (decHints s24_P 47 [1288189885261158433,1990891557942793518,6620701945702591243,250353116635934]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 5 = s24_d_5.length := rfl
def s24_d_6_0 : List (List Nat) := [[w0,w13,w3,w14,w56],[w17,w0,w3,w14,w56],[w66,w8,w3,w14,w56],[w12,w8,w3,w14,w56],[w0,w8,w3,w14,w38,w56],[w33,w0,w8,w3,w14,w56],[w0,w22,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 5) (nx := s24_x_5) (decHints s24_P 171 [2384339893136261376,1159360374116478489,16149389157475573266,2441072056538095661,16285018593633361950,1491055557298233346,3459646322999693315,2307538456177281040,16143999152720585441,433029468548632674,3035727557339119904,4688565113242853905,33268317741662]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w11,w0,w3,w14,w56],[w0,w8,w36,w3,w14,w56],[w37,w0,w8,w3,w14,w56],[w0,w8,w3,w67,w14,w56],[w68,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 5) (nx := s24_x_5) (decHints s24_P 124 [4854359097369241057,2455609833624183348,2320240161302192678,16298530496659395586,6774258278222406243,230566640299021364,2540333783997875712,3765924095544655922,99]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ s24_d_6_1)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append s24_l_6_0 s24_l_6_1)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 12 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 12) (nx := s24_x_6) (decHints s24_P 44 [793110733747456016,1471289587692077744,2306732181177762836,11206811]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 18435766382111555544
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [8,16,256,512]
def s25_QM : List Nat := [1,2,4,32]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 4 4 16 4369 65535 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 3708156858787562756
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,7,[0,1,4,3],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (18374966859414961920,4,[4,0,2,1],true) := mkSlice (w := 8) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (6148820867675914240,4,[1,3,2],false) := mkSlice (w := 16) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (6148914691236517205,7,[2,1,3,4],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,7,[0,1,4,3],false),(71777214294589695,6,[0,2,1,4],false),(6124988953138320640,3,[4,1,2],true),(18374966859414961920,4,[4,0,2,1],true),(6148820867675914240,4,[1,3,2],false),(217020518514230019,3,[0,4,3],false),(71776119077928960,4,[0,1,2],false),(6148914691236517205,7,[2,1,3,4],false),(14757395258967641292,4,[4,3,2,0],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,2,3),(1,4,1)]),(3,[]),(4,[]),(1,[(0,1,2),(1,1,2)]),(5,[]),(6,[]),(7,[]),(8,[(1,1,2),(2,1,2)]),(2,[]),(8,[]),(9,[]),(1,[(2,1,3),(1,1,3)]),(1,[(1,1,3)]),(8,[(0,1,3),(1,1,2)]),(1,[(1,1,3),(0,1,2)]),(8,[(3,1,3),(1,1,2)]),(1,[(3,1,2),(1,1,3)]),(8,[(1,1,2),(3,2,3)]),(1,[(2,2,3),(1,1,3)]),(8,[(1,1,2),(0,4,3)]),(1,[(1,1,3),(0,4,2)]),(8,[(1,1,2),(3,4,3)]),(1,[(3,1,2),(2,4,3)]),(8,[(2,1,2),(0,4,3)]),(1,[(0,1,2),(2,4,3)]),(8,[(2,1,2),(3,4,3)]),(1,[(2,1,3),(3,4,2)]),(8,[(0,1,3),(2,1,2)]),(1,[(0,1,2),(2,1,3)]),(8,[(3,1,3),(2,1,2)]),(1,[(3,1,2),(2,1,3)]),(8,[(0,1,3),(1,4,0)]),(1,[(0,1,2)]),(5,[(1,0,2)]),(7,[(1,1,2)]),(1,[(0,1,2),(1,4,3)]),(8,[(3,1,3),(0,1,3)]),(8,[(1,1,3),(0,1,3)]),(1,[(3,1,2),(1,4,3)]),(1,[(1,2,3),(2,4,1)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(1,[(2,1,3)]),(8,[(0,1,3)]),(8,[(3,1,3)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(1,2,3)]),(8,[(3,2,3)]),(1,[(2,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,8,10,17,18,20,21,22,24,25,28,29],[0,1,3,4,6,9,11,12,14,16,23,26,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,256,1024,131072,262144,1048576,2097152,4194304,16777216,33554432,268435456,536870912]
def s26_QM : List Nat := [1,2,8,16,64,512,2048,4096,16384,65536,8388608,67108864,134217728,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 53 53 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[8,10,12,0,11,1,6,33,42,46,14,3,45,7,4,34],[9,53,15,16,17,2,19,35,43,49,18,51,54,55,27,31],[60,61,44,13,20,21,50,56,57,28,29,38,64,71,72,52],[5,22,58,23,25,59,32,39,30,62,63,37,41,65,66,73],[47,75,24,26,36,40,67,68,69,70,48,74,76,77,78,79]]
def s26_d_3 : List (List Nat) := [[w8,w38,w69,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w8,w38,w70,w56],[w0,w8,w14,w69,w56],[w71,w0,w8,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 2 [27499]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w72,w35,w56],[w0,w8,w73,w14,w35,w56],[w0,w74,w73,w14,w35,w56],[w0,w8,w14,w35,w70,w56],[w0,w8,w14,w75,w70,w56],[w0,w8,w14,w70,w56],[w0,w8,w76,w14,w56],[w0,w8,w73,w14,w77,w56],[w78,w0,w8,w73,w14,w56],[w0,w8,w73,w14,w79,w56],[w80,w0,w8,w73,w14,w56],[w81,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 15 [4254506557069028179,1656118699]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 12 = s26_d_5.length := rfl
def s26_d_6_0 : List (List Nat) := [[w49,w0,w8,w3,w35,w56],[w0,w74,w8,w3,w14,w35,w56],[w0,w74,w3,w14,w35,w56],[w78,w0,w3,w14,w35,w56],[w68,w0,w8,w3,w35,w56],[w0,w8,w3,w14,w75,w35,w56],[w0,w8,w3,w14,w75,w56],[w82,w0,w8,w3,w14,w56],[w83,w0,w8,w3,w14,w56],[w49,w0,w8,w3,w14,w72,w56],[w0,w8,w3,w14,w72,w56],[w49,w0,w74,w3,w14,w56],[w49,w78,w0,w8,w3,w14,w56],[w49,w78,w0,w3,w14,w56],[w0,w74,w8,w73,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 12) (nx := s26_x_5) (decHints s26_P 296 [2717278831208651611,13970157481431387,626782889904601891,2162581835423416625,65777325658149409,2458967662988560818,13479588157930584832,1288095037246148894,66078588238146754,14327395241943648964,2305860699469731805,167320334310214978,19031722642214146,15001548990356918069,218055399474182617,13852021062992380673,17028369689272714931,18159358264239640261,18172552484773433363,2309731092834496526,1153532677727764483,8289953460219330609,6644369877251864375,4373895477472279219,3]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w0,w8,w73,w14,w56],[w0,w74,w8,w3,w14,w77,w56],[w0,w8,w3,w14,w77,w56],[w78,w0,w74,w8,w3,w14,w56],[w78,w0,w74,w8,w3,w14],[w0,w74,w8,w3,w14,w84],[w0,w8,w3,w85,w56],[w86,w78,w0,w8,w3,w14],[w78,w0,w8,w3,w14,w87,w56],[w0,w8,w3,w14,w87,w56],[w0,w88,w8,w3,w14,w56],[w89,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 12) (nx := s26_x_5) (decHints s26_P 242 [16693567812666865523,14644214072140319538,13021237699503896259,1106919015008878552,12971405624670884608,1104425414231591747,3438146480651633408,15181866491363606560,14788927424245661904,3612399493451926827,6919265205457989814,15133781410397762784,444557986443165793,4269477365362598178,6031731339274887348,7153475499883375119,5966727481797475,2604841865659420929,2310664505494933330,2207897485798]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (s26_d_6_0 ++ s26_d_6_1)
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append s26_l_6_0 s26_l_6_1)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 27 = s26_d_6.length := rfl
def s26_d_7_0 : List (List Nat) := [[w0,w8,w3,w14,w35,w56],[w49,w0,w8,w3,w14,w56],[w0,w74,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 27) (nx := s26_x_6) (decHints s26_P 215 [9550028699718457320,13961969644984199742,11937535876995489826,3087179898661048638,15797991650210095104,14394485707417654363,18297313875467874648,14248753384165989211,15780713223376936376,15208962366366300099,1231665310711476225,12804213341920428172,12804713521895027527,1953156756262728119,5980782160702976123,13309460440107650891,1183389039742485844,627323384077303085,14988050959455955996,337779526397002706,30]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_1 : List (List Nat) := [[w0,w8,w3,w14,w56,w84],[w86,w0,w8,w3,w14,w56],[w78,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 27) (nx := s26_x_6) (decHints s26_P 196 [28671648713810635,2726371160509275654,2305914409289000207,364515730466408736,1693514213630254,360304527372562436,3458783334369263617,6919266030104296630,436688646753170656,5908762961708139182,17374626089849252843,3004380144464151073,11027621808308984105,16946967953371009179,3252459990245573134,12753045156688560701,504279055]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_2 : List (List Nat) := [[w0,w8,w3,w14,w56,w90],[w68,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_2 : LevelN true s26_T 7 s26_d_7_2 := levelStep_fast (nl := 27) (nx := s26_x_6) (decHints s26_P 128 [1253702079174718987,13573919646760833302,2246736696555200798,1999686196873141780,864695531081895998,22518393274286144,13478353522606277840,1228529125540281100,11262743576037101836,1246671492416134161,1172543970817]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7 : List (List Nat) := (s26_d_7_0 ++ (s26_d_7_1 ++ s26_d_7_2))
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append s26_l_7_0 (LevelN_append s26_l_7_1 s26_l_7_2))
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 8 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 8) (nx := s26_x_7) (decHints s26_P 18 [3175537676292992996,414802950250945740]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 8592999207785232192
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [64,512,1024]
def s27_QM : List Nat := [4,16,32,128,2048]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 6158393215909560832
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(217020518514230019,4,[0,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[9,17,21,22,26,28],[1,4,5,6,8,10,11,12,13,19,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [512,131072,2097152,4194304,67108864,268435456]
def s28_QM : List Nat := [2,16,32,64,256,1024,2048,4096,8192,524288,8388608,33554432,134217728,536870912,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 32767 6 15 32768 (ofL [35185445863425,32769]) (ofL [1152921504606846975,1073741823]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,9,10,13,14,4,5,7,8,11,12,17,22,6],[18,19,20,21,47,15,16,23,25,26,27,31,33,48,49,24],[28,29,30,32,34,35,3,36,37,38,39,40,41,42,43,44],[45,46,50,51,52,53,54,55,56,57,58]]
def s28_d_3 : List (List Nat) := [[w91,w92,w0,w56],[w5,w93,w14,w56],[w0,w94,w14,w56],[w95,w0,w14,w56],[w0,w8,w96,w56],[w97,w98,w8,w56],[w98,w93,w8,w56],[w99,w8,w14,w56],[w100,w0,w14,w56],[w26,w0,w101,w56],[w0,w14,w102,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [1]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 11 = s28_d_3.length := rfl
def s28_d_4_0 : List (List Nat) := [[w92,w5,w0,w14,w56],[w103,w5,w0,w3,w56],[w91,w5,w0,w3,w56],[w104,w5,w0,w14,w56],[w5,w98,w0,w3,w56],[w105,w5,w0,w3,w56],[w5,w106,w3,w14,w56],[w5,w107,w3,w14,w56],[w26,w5,w0,w14,w56],[w5,w0,w14,w56,w108],[w109,w0,w8,w14,w56],[w0,w8,w110,w14,w56],[w0,w8,w14,w56,w111],[w112,w0,w8,w14,w56],[w104,w98,w0,w8,w56],[w105,w104,w0,w8,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 11) (nx := s28_x_3) (decHints s28_P 13 [7477003363095152]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_1 : List (List Nat) := [[w104,w106,w8,w14,w56],[w104,w107,w8,w14,w56],[w105,w98,w8,w3,w56],[w26,w98,w0,w8,w56],[w109,w98,w0,w8,w56],[w98,w106,w8,w3,w56],[w107,w98,w8,w3,w56],[w98,w0,w8,w56,w108],[w40,w0,w3,w14,w56],[w48,w0,w8,w14,w56],[w0,w8,w113,w14,w56],[w105,w26,w0,w8,w56],[w105,w0,w8,w113,w56],[w105,w0,w8,w56,w108],[w0,w114,w3,w14,w56],[w0,w8,w115,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 11) (nx := s28_x_3) (decHints s28_P 8 [1091645744]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_2 : List (List Nat) := [[w0,w8,w116,w14,w56],[w117,w0,w3,w14,w56],[w118,w0,w8,w14,w56],[w0,w8,w3,w119,w56],[w120,w0,w8,w3,w56],[w0,w121,w3,w14,w56],[w0,w8,w122,w14,w56],[w0,w8,w3,w123,w56],[w124,w0,w8,w3,w56],[w97,w0,w8,w14,w56],[w0,w8,w14,w56,w125],[w126,w0,w8,w14,w56],[w26,w0,w8,w67,w56],[w68,w26,w0,w8,w56],[w93,w0,w8,w14,w56],[w0,w8,w127,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_2 : LevelN true s28_T 4 s28_d_4_2 := levelStep_fast (nl := 11) (nx := s28_x_3) (decHints s28_P 9 [6907649700019]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_3 : List (List Nat) := [[w0,w3,w14,w101,w56],[w0,w8,w14,w128,w56],[w129,w8,w3,w14,w56],[w130,w8,w3,w14,w56],[w89,w0,w3,w14,w56],[w131,w0,w8,w14,w56],[w0,w8,w132,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_3 : LevelN true s28_T 4 s28_d_4_3 := levelStep_fast (nl := 11) (nx := s28_x_3) (decHints s28_P 1 [5]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4 : List (List Nat) := ((s28_d_4_0 ++ s28_d_4_1) ++ (s28_d_4_2 ++ s28_d_4_3))
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append (LevelN_append s28_l_4_0 s28_l_4_1) (LevelN_append s28_l_4_2 s28_l_4_3))
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 55 = s28_d_4.length := rfl
def s28_d_5_0 : List (List Nat) := [[w5,w0,w3,w14,w56],[w104,w0,w8,w14,w56],[w98,w0,w8,w3,w14,w56],[w98,w0,w8,w3,w56],[w0,w8,w3,w14,w38,w56],[w105,w0,w8,w3,w14,w56],[w105,w0,w8,w3,w56],[w33,w0,w8,w3,w14,w56],[w106,w0,w8,w3,w14,w56],[w0,w8,w3,w14,w56,w133],[w134,w0,w8,w3,w14,w56],[w107,w0,w8,w3,w14,w56],[w26,w0,w8,w14,w56],[w0,w8,w14,w56,w108],[w0,w8,w3,w67,w14,w56],[w0,w8,w3,w14,w56,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 55) (nx := s28_x_4) (decHints s28_P 143 [12685307168626864128,6597821539132039249,14633234640140991339,6562203227718226491,2792332932546685915,2936946444489437308,774790804712895026,13896997632809421761,4396305009961131982,7862728420068363085,270990037262381211,11208648044617781173,15045889926972349696,60685]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w135,w0,w8,w3,w14,w56],[w68,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 55) (nx := s28_x_4) (decHints s28_P 5 [1007671728]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 18 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 18) (nx := s28_x_5) (decHints s28_P 30 [12986855961307148768,52640210281189808,2453795173826603]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1151816564408587024
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (18446462603027742720,4,[2,3,1],false) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (3689348814741910323,6,[0,4,2,3],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (12297641735351828480,4,[2,3,1],false) := mkSlice (w := 17) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (5787213827046133840,3,[4,3,1],true) := mkSlice (w := 4) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (6148820867675914240,4,[2,3,1],false) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(1229782938247303441,4,[4,2,3],false),(723401728380766730,3,[1,4,3],false),(18446462603027742720,4,[2,3,1],false),(56294136361779,3,[0,2,3],false),(3689348814741910323,6,[0,4,2,3],false),(3472328296227680304,3,[4,3,0],true),(6148914691236517205,7,[1,2,3,4],false),(12297641735351828480,4,[2,3,1],false),(12297829382473034410,6,[2,1,3,4],false),(2459565876494606882,4,[2,4,3],false),(5787213827046133840,3,[4,3,1],true),(6148820867675914240,4,[2,3,1],false),(6124988953138320640,3,[4,2,1],true),(23925738098196565,3,[1,4,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(0,[(0,0,1)]),(2,[(1,0,2)]),(3,[]),(4,[(2,0,1),(3,1,2)]),(5,[]),(4,[]),(6,[(0,2,3),(1,4,0)]),(7,[]),(8,[(1,0,1),(0,4,3)]),(6,[]),(8,[(1,0,1),(3,0,2)]),(9,[]),(7,[(1,0,2)]),(4,[(3,0,2)]),(6,[(0,1,2),(1,0,1)]),(4,[(2,2,3)]),(0,[]),(6,[(0,1,3),(1,0,1)]),(4,[(3,1,2)]),(6,[(1,0,1),(0,4,2)]),(6,[(1,0,1),(2,4,2)]),(6,[(1,0,1),(0,4,3)]),(6,[(1,0,1),(2,4,3)]),(6,[(0,2,3),(3,1,2)]),(6,[(3,2,3),(3,1,2)]),(6,[(1,0,1)]),(8,[]),(7,[(1,1,2)]),(10,[]),(8,[(3,1,2),(3,4,3)]),(6,[(0,1,3),(1,1,2)]),(6,[(0,2,3),(1,1,2)]),(6,[(3,2,3),(1,1,2)]),(8,[(1,0,1)]),(6,[(2,0,1),(3,4,3)]),(8,[(3,0,2)]),(8,[(1,0,2)]),(6,[(0,1,3),(3,4,0)]),(2,[(3,0,2)]),(6,[(1,1,2),(0,4,3)]),(6,[(3,1,2),(3,4,3)]),(6,[(0,1,3),(1,4,0)]),(11,[]),(12,[]),(13,[]),(4,[(3,1,2),(3,4,3)]),(4,[(3,1,2),(1,4,3)]),(6,[(3,0,3)]),(6,[(0,1,2)]),(4,[(0,2,3)]),(6,[(2,1,2)]),(6,[(2,0,1)]),(6,[(1,0,2)]),(6,[(3,0,2)]),(6,[(3,1,2)]),(6,[(1,1,2)]),(6,[(1,1,3)]),(6,[(3,0,1)]),(6,[(0,0,3)]),(6,[(3,1,3)]),(6,[(0,1,3)]),(6,[(3,2,3)]),(6,[(0,2,3)]),(6,[(1,0,1),(1,0,3)]),(6,[(2,1,3)]),(4,[(0,1,2)]),(6,[(3,0,1),(0,1,2)]),(6,[(3,1,2),(3,0,1)]),(6,[(1,0,2),(1,0,3)]),(6,[(0,1,2),(1,0,2)]),(6,[(1,0,2),(0,4,1)]),(4,[(3,1,3)]),(6,[(0,2,3),(1,0,2)]),(6,[(1,0,2),(0,4,3)]),(6,[(3,0,2),(3,4,1)]),(6,[(3,0,2),(3,4,3)]),(6,[(2,1,2),(3,0,2)]),(4,[(1,1,3)]),(6,[(3,2,3),(3,0,2)]),(11,[(3,0,2)]),(6,[(3,0,3),(3,4,1)]),(11,[(3,1,2)]),(6,[(0,1,2),(1,4,0)]),(6,[(0,1,2),(3,4,3)]),(6,[(0,1,2),(1,1,2)]),(6,[(1,1,2),(2,4,0)]),(6,[(2,1,2),(1,4,0)]),(6,[(2,1,2),(3,4,3)]),(6,[(2,1,2),(3,1,3)]),(6,[(3,1,2),(1,4,0)]),(6,[(2,1,3),(1,4,0)]),(6,[(2,1,3),(1,4,2)]),(6,[(2,1,3),(3,4,2)]),(6,[(0,2,3),(3,4,1)]),(6,[(1,2,3),(2,4,0)]),(6,[(1,2,3),(0,4,1)]),(6,[(2,2,3),(1,4,0)]),(6,[(2,2,3),(1,4,1)]),(6,[(2,2,3),(3,4,1)]),(6,[(3,2,3),(1,4,0)]),(6,[(3,2,3),(3,4,1)]),(6,[(1,2,3)]),(6,[(2,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,8,9,12,18,19,20,21,22,23,24,25,26,27],[0,1,2,3,5,6,7,10,11,13,14,16,17,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,256,512,4096,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s29_QM : List Nat := [1,2,4,8,32,64,128,1024,2048,8192,16384,65536,131072,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 105 105 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[9,6,1,4,7,28,11,13,45,46,30,15,29,14,3,51],[8,17,27,10,26,38,18,25,35,50,52,37,54,55,43,49],[23,33,56,105,108,114,20,109,111,112,117,16,107,110,113,115],[119,32,59,67,79,116,118,147,34,155,162,180,190,225,121,21],[128,132,134,31,156,159,167,170,176,182,188,203,222,73,2,106],[122,125,129,131,133,135,141,144,145,154,160,166,172,178,179,187],[194,211,212,214,216,223,227,57,249,61,62,270,63,64,294,120],[123,124,126,130,136,137,138,139,140,142,143,149,158,163,169,171],[173,177,181,183,184,185,186,189,191,193,207,208,213,44,224,226],[228,229,232,256,257,291,317,342,354,127,146,148,150,151,152,153],[157,161,164,174,175,192,195,196,200,201,202,206,209,210,215,217],[218,219,220,221,47,48,230,231,233,234,235,252,255,263,264,271],[281,284,289,290,302,303,305,66,312,316,318,350,12,22,24,165],[168,197,199,204,205,41,42,247,250,251,253,262,265,266,267,288],[292,293,297,301,304,306,308,343,344,345,351,19,198,58,236,237],[238,239,240,241,242,243,244,245,246,248,258,259,261,268,269,272],[273,274,275,276,277,278,279,280,282,283,285]]
def s29_d_2 : List (List Nat) := [[w136,w137,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 1 = s29_d_2.length := rfl
def s29_d_3_0 : List (List Nat) := [[w138,w139,w6,w14],[w140,w141,w6,w14],[w142,w6,w14,w56],[w136,w26,w6,w67],[w136,w143,w6,w14],[w136,w137,w3,w14],[w137,w26,w13,w56],[w144,w145,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3_0 : LevelN true s29_T 3 s29_d_3_0 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 3 [3904897247]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3_1 : List (List Nat) := [[w146,w3,w145,w14],[w147,w145,w14,w56],[w3,w145,w14,w148],[w3,w145,w149,w14],[w3,w14,w150,w56],[w151,w3,w14,w56],[w132,w145,w14,w56],[w152,w153,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3_1 : LevelN true s29_T 3 s29_d_3_1 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 0 []) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3_2 : List (List Nat) := [[w152,w8,w154,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3_2 : LevelN true s29_T 3 s29_d_3_2 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 0 []) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_d_3 : List (List Nat) := (s29_d_3_0 ++ (s29_d_3_1 ++ s29_d_3_2))
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := (LevelN_append s29_l_3_0 (LevelN_append s29_l_3_1 s29_l_3_2))
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 17 = s29_d_3.length := rfl
def s29_d_4_0 : List (List Nat) := [[w138,w6,w14,w56],[w3,w141,w6,w14,w56],[w136,w36,w6,w14,w56],[w136,w26,w6,w14,w56],[w136,w140,w6,w14],[w136,w3,w139,w6,w14],[w136,w3,w6,w67,w14],[w13,w36,w139,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_0 : LevelN true s29_T 4 s29_d_4_0 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 25 [15148774280227729906,1004938181780151345,205408716702138960]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_1 : List (List Nat) := [[w156,w13,w36,w6,w14],[w26,w13,w6,w67,w56],[w68,w26,w13,w6,w56],[w143,w13,w6,w14,w56],[w13,w157,w6,w14,w56],[w13,w3,w28,w139,w14],[w156,w158,w13,w3,w14],[w159,w3,w139,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_1 : LevelN true s29_T 4 s29_d_4_1 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 9 [14558363363690945]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_2 : List (List Nat) := [[w137,w13,w3,w14,w56],[w43,w3,w14,w101,w56],[w8,w3,w14,w160,w56],[w8,w161,w3,w14,w56],[w26,w8,w138,w14,w56],[w136,w3,w162,w14,w56],[w8,w3,w14,w163,w56],[w136,w8,w3,w67,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_2 : LevelN true s29_T 4 s29_d_4_2 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 7 [663400047526687]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_3 : List (List Nat) := [[w136,w55,w3,w14,w56],[w142,w8,w3,w14,w56],[w136,w26,w8,w3,w67],[w136,w3,w164,w14],[w136,w143,w8,w3,w14],[w136,w3,w14,w101],[w165,w8,w13,w14,w56],[w26,w55,w13,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_3 : LevelN true s29_T 4 s29_d_4_3 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 4 [214548509]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_4 : List (List Nat) := [[w166,w13,w3,w14,w56],[w9,w3,w164,w14,w56],[w9,w3,w14,w101,w56],[w167,w9,w3,w14,w56],[w8,w3,w14,w75,w168],[w31,w169,w3,w14,w56],[w12,w8,w36,w139,w14],[w12,w3,w139,w164,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_4 : LevelN true s29_T 4 s29_d_4_4 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 1 [59]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_5 : List (List Nat) := [[w165,w12,w8,w14,w56],[w12,w3,w14,w170,w56],[w26,w12,w164,w14,w56],[w3,w164,w171,w14,w56],[w3,w14,w172,w101,w56],[w173,w3,w14,w172,w56],[w174,w8,w3,w14,w56],[w3,w14,w101,w175,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_5 : LevelN true s29_T 4 s29_d_4_5 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 1 [59]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_6 : List (List Nat) := [[w176,w8,w3,w14,w56],[w8,w177,w6,w14,w56],[w8,w178,w3,w139,w14],[w8,w178,w14,w179,w56],[w158,w8,w178,w14,w56],[w8,w178,w139,w6,w14],[w156,w8,w178,w6,w14],[w8,w3,w14,w180,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_6 : LevelN true s29_T 4 s29_d_4_6 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 3 [139]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_7 : List (List Nat) := [[w8,w3,w181,w14,w56],[w156,w8,w3,w182,w14],[w8,w178,w14,w34,w56],[w8,w3,w14,w183,w56],[w184,w8,w3,w14,w56],[w11,w8,w177,w14,w56],[w37,w8,w178,w35,w56],[w8,w3,w185,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_7 : LevelN true s29_T 4 s29_d_4_7 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 2 [59]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_8 : List (List Nat) := [[w3,w145,w14,w35,w56],[w8,w178,w144,w14,w56],[w8,w3,w186,w14,w56],[w8,w146,w178,w3,w14],[w37,w31,w8,w178,w56],[w31,w3,w145,w14,w56],[w8,w178,w147,w14,w56],[w78,w3,w145,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_8 : LevelN true s29_T 4 s29_d_4_8 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 8 [480948639220121068]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_9 : List (List Nat) := [[w187,w8,w3,w14,w56],[w188,w117,w3,w14,w56],[w189,w8,w3,w14,w56],[w165,w8,w14,w56,w133],[w188,w8,w178,w14,w56],[w8,w177,w14,w154,w56],[w3,w145,w14,w154,w56],[w178,w145,w14,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_9 : LevelN true s29_T 4 s29_d_4_9 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 3 [106274]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_10 : List (List Nat) := [[w190,w178,w14,w154,w56],[w191,w8,w14,w154,w56],[w8,w178,w67,w154,w56],[w68,w8,w178,w154,w56],[w8,w3,w14,w192,w56],[w8,w55,w178,w14,w56],[w37,w8,w177,w14,w56],[w8,w3,w193,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_10 : LevelN true s29_T 4 s29_d_4_10 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 3 [2]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_11 : List (List Nat) := [[w26,w3,w145,w14,w56],[w194,w3,w145,w14,w56],[w8,w3,w139,w145,w14],[w3,w145,w14,w195,w56],[w196,w3,w145,w14,w56],[w178,w3,w139,w145,w14],[w197,w178,w3,w145,w14],[w3,w198,w145,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_11 : LevelN true s29_T 4 s29_d_4_11 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 2 [951]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_12 : List (List Nat) := [[w3,w145,w14,w199,w56],[w200,w3,w145,w14,w56],[w201,w3,w145,w14,w56],[w3,w139,w145,w14,w56],[w3,w139,w145,w14],[w197,w3,w145,w14],[w80,w3,w145,w14,w56],[w3,w145,w67,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_12 : LevelN true s29_T 4 s29_d_4_12 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 17 [16409660979172293453,855623158696491187]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_13 : List (List Nat) := [[w68,w3,w145,w14,w56],[w178,w3,w14,w101,w56],[w8,w178,w14,w128,w56],[w8,w178,w132,w14,w56],[w21,w8,w36,w139,w14],[w21,w3,w139,w164,w14],[w137,w26,w0,w8,w56],[w0,w8,w3,w139,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_13 : LevelN true s29_T 4 s29_d_4_13 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 5 [59154350685]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_14 : List (List Nat) := [[w0,w8,w3,w139,w203],[w0,w8,w3,w139,w204],[w0,w8,w3,w139,w205],[w2,w3,w139,w164,w14],[w66,w3,w139,w164,w14],[w0,w3,w34,w101,w56],[w206,w207,w0,w8,w56],[w0,w8,w208,w144,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_14 : LevelN true s29_T 4 s29_d_4_14 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 3 [9145131]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_15 : List (List Nat) := [[w209,w8,w147,w14,w56],[w152,w66,w8,w154,w56],[w210,w3,w14,w170,w56],[w188,w0,w8,w208,w56],[w211,w0,w3,w101,w56],[w212,w3,w14,w170,w56],[w66,w3,w14,w170,w56],[w3,w14,w213,w214,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_15 : LevelN true s29_T 4 s29_d_4_15 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 5 [101138711199660]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_d_4_16 : List (List Nat) := [[w215,w3,w14,w101,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4_16 : LevelN true s29_T 4 s29_d_4_16 := levelStep_fast (nl := 17) (nx := s29_x_3) (decHints s29_P 1 [91]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_d_4 : List (List Nat) := ((((s29_d_4_0 ++ s29_d_4_1) ++ (s29_d_4_2 ++ s29_d_4_3)) ++ ((s29_d_4_4 ++ s29_d_4_5) ++ (s29_d_4_6 ++ s29_d_4_7))) ++ (((s29_d_4_8 ++ s29_d_4_9) ++ (s29_d_4_10 ++ s29_d_4_11)) ++ ((s29_d_4_12 ++ s29_d_4_13) ++ (s29_d_4_14 ++ (s29_d_4_15 ++ s29_d_4_16)))))
set_option maxRecDepth 16384 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s29_l_4_0 s29_l_4_1) (LevelN_append s29_l_4_2 s29_l_4_3)) (LevelN_append (LevelN_append s29_l_4_4 s29_l_4_5) (LevelN_append s29_l_4_6 s29_l_4_7))) (LevelN_append (LevelN_append (LevelN_append s29_l_4_8 s29_l_4_9) (LevelN_append s29_l_4_10 s29_l_4_11)) (LevelN_append (LevelN_append s29_l_4_12 s29_l_4_13) (LevelN_append s29_l_4_14 (LevelN_append s29_l_4_15 s29_l_4_16)))))
def s29_x_4 := toC16 s29_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_4 : 129 = s29_d_4.length := by decide +kernel
def s29_d_5_0 : List (List Nat) := [[w43,w3,w6,w14,w56],[w136,w3,w6,w14,w56],[w13,w36,w6,w14,w56],[w26,w13,w6,w14,w56],[w13,w140,w6,w14,w56],[w194,w13,w6,w14,w56],[w13,w3,w28,w6,w14,w56],[w158,w13,w3,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 107 [2384500125629903031,15125130388579695419,14101566148134513089,1255134107530306493,4913973724793540914,12402378743213011233,14101300449368990285,12759026709220736044,1241651067041354818,6706597775247942671]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w13,w3,w139,w6,w14,w56],[w13,w3,w139,w6,w14],[w156,w13,w3,w6,w14],[w13,w3,w6,w67,w14,w56],[w68,w13,w3,w6,w14,w56],[w8,w43,w3,w67,w14,w56],[w68,w8,w43,w3,w14,w56],[w8,w138,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 92 [12876130133898283959,1250901958941413656,12948338291658985747,3103280184056032019,8986318514543475185,1997118774294273211,17461572111749667250,10100362450471334499,420677484578]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w136,w8,w36,w3,w14,w56],[w136,w8,w3,w14,w154,w56],[w136,w37,w8,w3,w14,w56],[w136,w26,w8,w3,w14,w56],[w136,w8,w140,w3,w14],[w136,w8,w3,w67,w14],[w13,w3,w162,w14,w56],[w8,w13,w36,w14,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 62 [5836206621291148274,441080355994672899,3613592394555062723,4450410886057831618,9364407639397044019,729376929436017152]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_3 : List (List Nat) := [[w8,w13,w3,w67,w154,w56],[w68,w8,w13,w3,w154,w56],[w55,w13,w3,w14,w56],[w37,w26,w8,w13,w14,w56],[w26,w8,w13,w3,w67,w56],[w68,w26,w8,w13,w3,w56],[w13,w3,w164,w14,w56],[w8,w13,w3,w14,w216,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_3 : LevelN true s29_T 5 s29_d_5_3 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 34 [2819009430952092943,15573355192192727359,5048318725114192420,308]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_4 : List (List Nat) := [[w143,w8,w13,w3,w14,w56],[w8,w13,w3,w14,w217,w56],[w8,w13,w157,w3,w14,w56],[w13,w3,w14,w101,w56],[w11,w9,w3,w14,w56],[w8,w9,w36,w3,w14,w56],[w37,w8,w9,w3,w14,w56],[w8,w9,w140,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_4 : LevelN true s29_T 5 s29_d_5_4 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 34 [1968635756247850925,12760684691159998902,4548953522907906528,2008031419]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_5 : List (List Nat) := [[w8,w9,w3,w67,w14,w56],[w68,w8,w9,w3,w14,w56],[w11,w8,w3,w14,w56,w168],[w8,w3,w14,w35,w56,w168],[w31,w8,w3,w14,w56,w168],[w169,w8,w3,w14,w56],[w8,w36,w3,w14,w56,w168],[w37,w8,w3,w14,w56,w168]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_5 : LevelN true s29_T 5 s29_d_5_5 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 28 [2340195961392905279,11912619209907707686,537804663]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_6 : List (List Nat) := [[w8,w140,w3,w14,w168],[w12,w8,w36,w6,w14,w56],[w12,w8,w140,w6,w14,w56],[w12,w8,w3,w28,w14,w56],[w158,w12,w8,w3,w14,w56],[w12,w8,w3,w139,w14,w56],[w12,w8,w3,w139,w14],[w31,w12,w3,w14,w35,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_6 : LevelN true s29_T 5 s29_d_5_6 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 31 [51706681545064482,13410049611799044363,420704535032]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_7 : List (List Nat) := [[w12,w8,w36,w3,w35,w56],[w37,w12,w8,w3,w35,w56],[w12,w8,w3,w67,w35,w56],[w68,w12,w8,w3,w35,w56],[w12,w8,w3,w14,w75,w56],[w82,w12,w8,w3,w14,w56],[w218,w12,w8,w3,w14,w56],[w12,w8,w146,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_7 : LevelN true s29_T 5 s29_d_5_7 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 16 [6492978956305740043,34617301850]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_8 : List (List Nat) := [[w31,w12,w8,w36,w3,w56],[w37,w31,w12,w8,w3,w56],[w31,w12,w8,w3,w67,w56],[w68,w31,w12,w8,w3,w56],[w78,w219,w8,w3,w14,w56],[w219,w8,w3,w14,w56],[w12,w8,w3,w14,w87,w56],[w12,w220,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_8 : LevelN true s29_T 5 s29_d_5_8 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 14 [1297130589258058507]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_9 : List (List Nat) := [[w12,w8,w3,w162,w14,w56],[w152,w12,w8,w3,w14,w56],[w12,w8,w36,w14,w154,w56],[w194,w12,w8,w36,w14,w56],[w12,w8,w3,w67,w154,w56],[w68,w12,w8,w3,w154,w56],[w12,w8,w3,w14,w221,w56],[w12,w8,w55,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_9 : LevelN true s29_T 5 s29_d_5_9 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 15 [11937265993520194978,2146143]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_10 : List (List Nat) := [[w12,w8,w3,w14,w222,w56],[w37,w26,w12,w8,w14,w56],[w12,w8,w3,w223,w14,w56],[w26,w12,w8,w140,w14,w56],[w26,w12,w8,w3,w67,w56],[w68,w26,w12,w8,w3,w56],[w12,w8,w3,w164,w14,w56],[w12,w3,w164,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_10 : LevelN true s29_T 5 s29_d_5_10 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 28 [490006623942418266,500498884736008157,1932681946034]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_11 : List (List Nat) := [[w12,w8,w3,w14,w216,w56],[w143,w12,w8,w3,w14,w56],[w12,w8,w3,w14,w217,w56],[w12,w8,w157,w3,w14,w56],[w8,w3,w67,w14,w172,w56],[w8,w3,w14,w172,w56],[w12,w8,w3,w14,w101,w56],[w12,w3,w67,w14,w101,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_11 : LevelN true s29_T 5 s29_d_5_11 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 19 [7360845868645543938,800238811815362389]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_12 : List (List Nat) := [[w12,w3,w14,w101,w56],[w173,w12,w3,w67,w14,w56],[w68,w12,w8,w3,w67,w14],[w68,w224,w8,w3,w14,w56],[w224,w8,w3,w14,w56],[w12,w8,w167,w3,w14,w56],[w8,w36,w6,w14,w56,w133],[w26,w8,w6,w14,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_12 : LevelN true s29_T 5 s29_d_5_12 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 23 [7428390587074566939,3628445500470226853,27255287]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_13 : List (List Nat) := [[w8,w178,w3,w6,w14,w56],[w8,w178,w6,w14,w56],[w8,w3,w28,w14,w56,w133],[w8,w3,w14,w179,w56,w133],[w158,w8,w3,w14,w56,w133],[w225,w8,w3,w14,w56,w133],[w8,w3,w139,w6,w14,w133],[w8,w3,w139,w14,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_13 : LevelN true s29_T 5 s29_d_5_13 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 44 [8591504134932099803,45299969081446647,5982310232392481039,4267360483523737199,45780751243]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_14 : List (List Nat) := [[w156,w8,w3,w6,w14,w133],[w8,w3,w182,w6,w14,w56],[w8,w3,w182,w14,w56],[w8,w3,w14,w34,w56,w133],[w8,w30,w3,w14,w56,w133],[w226,w8,w3,w14,w56],[w26,w11,w8,w14,w56,w133],[w11,w8,w178,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_14 : LevelN true s29_T 5 s29_d_5_14 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 47 [6654027835592620939,6653351256435570685,2638921876022195878,5716600659066191287,7471138]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_15 : List (List Nat) := [[w31,w3,w14,w35,w56,w133],[w8,w36,w3,w35,w56,w133],[w37,w8,w3,w35,w56,w133],[w207,w8,w3,w14,w56,w133],[w8,w178,w3,w14,w35,w56],[w8,w3,w144,w14,w56,w133],[w31,w8,w3,w14,w227,w133],[w31,w8,w146,w3,w14,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_15 : LevelN true s29_T 5 s29_d_5_15 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 19 [3816131458246324662,13061837227356650255,33009]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_16 : List (List Nat) := [[w8,w146,w3,w14,w133],[w31,w8,w36,w3,w56,w133],[w37,w31,w8,w3,w56,w133],[w31,w8,w178,w3,w14,w56],[w8,w3,w147,w14,w56,w133],[w8,w3,w14,w87,w56,w133],[w220,w8,w3,w14,w56,w133],[w78,w8,w178,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_16 : LevelN true s29_T 5 s29_d_5_16 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 23 [3999461655434180623,5730532760087491919,2603326137041917685,219097455]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_17 : List (List Nat) := [[w117,w8,w36,w3,w14,w56],[w117,w8,w3,w14,w154,w56],[w37,w117,w8,w3,w14,w56],[w26,w117,w8,w3,w14,w56],[w8,w3,w162,w14,w56,w133],[w152,w8,w3,w14,w133],[w8,w36,w14,w154,w56,w133],[w188,w8,w3,w14,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_17 : LevelN true s29_T 5 s29_d_5_17 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 24 [3617225180284604208,7273330020316295730,122626805]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_18 : List (List Nat) := [[w26,w8,w14,w154,w56,w133],[w8,w178,w3,w14,w154,w56],[w8,w178,w14,w154,w56],[w8,w3,w67,w154,w56,w133],[w68,w8,w3,w154,w56,w133],[w8,w3,w14,w228,w154,w56],[w8,w3,w14,w228,w56],[w8,w55,w3,w14,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_18 : LevelN true s29_T 5 s29_d_5_18 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 38 [5734474448163037430,2500888409771315450,13847957727578485807,7302111553181708534,17761062]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_19 : List (List Nat) := [[w37,w26,w8,w14,w56,w133],[w37,w8,w178,w14,w56],[w8,w229,w3,w14,w56,w133],[w26,w8,w3,w177,w14,w56],[w8,w3,w177,w14,w56],[w26,w8,w178,w3,w14,w56],[w26,w8,w3,w67,w56,w133],[w68,w26,w8,w3,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_19 : LevelN true s29_T 5 s29_d_5_19 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 36 [770772086721671183,17523314995326153248,5994193179579119072,16499705477505999093,833968]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_20 : List (List Nat) := [[w3,w164,w14,w56,w133],[w8,w3,w14,w216,w56,w133],[w143,w8,w3,w14,w56,w133],[w8,w3,w14,w217,w56,w133],[w8,w157,w3,w14,w56,w133],[w194,w8,w178,w3,w14,w56],[w8,w178,w3,w145,w14,w56],[w8,w3,w145,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_20 : LevelN true s29_T 5 s29_d_5_20 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 42 [5976384610989486882,9058725485396830064,17814965171065418354,3431870715344]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_21 : List (List Nat) := [[w178,w3,w145,w14,w56],[w3,w145,w14,w56],[w190,w178,w3,w14,w56],[w8,w178,w3,w14,w195,w56],[w196,w8,w178,w3,w14,w56],[w8,w178,w3,w67,w14,w56],[w68,w8,w178,w3,w14,w56],[w3,w14,w101,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_21 : LevelN true s29_T 5 s29_d_5_21 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 84 [17454587245891625447,17419681133602790226,3336930169334903417,18406184178255327803,17329635018317274881,15791616953857105908,1005047028059599847,7635197149311332994,2751464761655756274,17300563069079516207,7629724619800560]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_22 : List (List Nat) := [[w8,w3,w14,w128,w56,w133],[w8,w3,w132,w14,w56,w133],[w21,w8,w36,w6,w14,w56],[w21,w8,w140,w6,w14,w56],[w21,w8,w3,w28,w14,w56],[w158,w21,w8,w3,w14,w56],[w21,w8,w3,w139,w14,w56],[w21,w8,w3,w139,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_22 : LevelN true s29_T 5 s29_d_5_22 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 26 [17463727296155874863,2934754525090722325,4889632085615329]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_23 : List (List Nat) := [[w0,w36,w6,w14,w56,w84],[w26,w0,w6,w14,w56,w84],[w0,w3,w14,w179,w56,w84],[w158,w0,w3,w14,w56,w84],[w0,w3,w139,w6,w14,w84],[w0,w3,w164,w6,w14,w56],[w0,w8,w36,w3,w139,w14],[w156,w0,w8,w36,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_23 : LevelN true s29_T 5 s29_d_5_23 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 16 [2578091658295505970,32764595]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_24 : List (List Nat) := [[w230,w0,w8,w36,w14,w56],[w0,w8,w36,w139,w6,w14],[w156,w0,w8,w36,w6,w14],[w37,w0,w8,w3,w139,w14],[w156,w37,w0,w8,w3,w14],[w26,w0,w8,w6,w67,w56],[w68,w26,w0,w8,w6,w56],[w143,w0,w8,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_24 : LevelN true s29_T 5 s29_d_5_24 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 9 [5564191572500020930,173]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_25 : List (List Nat) := [[w156,w0,w8,w140,w6,w14],[w0,w8,w3,w6,w202,w56],[w0,w8,w3,w6,w203,w56],[w231,w0,w8,w3,w139,w14],[w0,w8,w157,w6,w14,w56],[w0,w8,w3,w28,w139,w14],[w156,w0,w8,w3,w28,w14],[w0,w8,w3,w67,w179,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_25 : LevelN true s29_T 5 s29_d_5_25 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 21 [10522993716287921963,18178772403505612784,189]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_26 : List (List Nat) := [[w0,w8,w3,w14,w148],[w158,w0,w8,w3,w139,w14],[w156,w158,w0,w8,w3,w14],[w0,w8,w3,w149,w14],[w68,w225,w0,w8,w3,w56],[w156,w0,w8,w3,w139,w14],[w8,w3,w139,w6,w232,w14],[w0,w3,w139,w164,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_26 : LevelN true s29_T 5 s29_d_5_26 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 34 [11758359664792318433,11541432774163532704,17922274553711079467,45625207]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_27 : List (List Nat) := [[w0,w8,w3,w139,w14,w90],[w135,w0,w8,w3,w139,w14],[w8,w3,w139,w232,w14],[w0,w3,w139,w164,w14],[w0,w8,w3,w139,w14,w233],[w234,w0,w8,w3,w139,w14],[w0,w8,w3,w6,w204,w56],[w0,w8,w3,w6,w205,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_27 : LevelN true s29_T 5 s29_d_5_27 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 24 [17906218161405473459,12706889317756298177,6811794]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_28 : List (List Nat) := [[w235,w156,w8,w3,w6,w14],[w156,w0,w8,w3,w6,w204],[w156,w0,w8,w3,w6,w205],[w0,w3,w6,w14,w101,w56],[w137,w0,w8,w3,w14,w56],[w0,w8,w236,w6,w14,w56],[w0,w8,w3,w237,w14,w56],[w0,w8,w238,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_28 : LevelN true s29_T 5 s29_d_5_28 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 33 [6857671583483957051,8193648774102810370,2557816920791671218,153168640]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_29 : List (List Nat) := [[w0,w8,w3,w239,w14,w56],[w0,w167,w3,w6,w14,w56],[w0,w8,w208,w6,w14,w56],[w0,w8,w3,w240,w14,w56],[w11,w8,w3,w14,w56,w241],[w0,w8,w3,w67,w34,w56],[w68,w0,w8,w30,w3,w56],[w26,w11,w0,w8,w67,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_29 : LevelN true s29_T 5 s29_d_5_29 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 19 [2315888170589368945,1176102]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_30 : List (List Nat) := [[w68,w26,w11,w0,w8,w56],[w143,w11,w0,w8,w14,w56],[w11,w0,w8,w157,w14,w56],[w11,w0,w3,w14,w101,w56],[w11,w89,w0,w3,w14,w56],[w0,w36,w3,w35,w56,w84],[w37,w0,w3,w35,w56,w84],[w207,w0,w3,w14,w56,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_30 : LevelN true s29_T 5 s29_d_5_30 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 9 [1199567473154907]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_31 : List (List Nat) := [[w0,w3,w14,w75,w35,w84],[w0,w3,w14,w101,w35,w56],[w207,w0,w8,w3,w67,w56],[w68,w207,w0,w8,w3,w56],[w0,w3,w164,w14,w35,w56],[w242,w0,w8,w3,w14,w56],[w0,w8,w3,w127,w35,w56],[w0,w8,w3,w14,w243,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_31 : LevelN true s29_T 5 s29_d_5_31 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 6 [4684511377791]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_32 : List (List Nat) := [[w0,w8,w3,w203,w35,w56],[w0,w8,w3,w14,w244,w56],[w231,w0,w8,w3,w14,w75],[w0,w245,w3,w14,w35,w56],[w0,w8,w157,w3,w35,w56],[w0,w8,w246,w3,w14,w56],[w206,w0,w8,w3,w35,w56],[w0,w8,w208,w3,w35,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_32 : LevelN true s29_T 5 s29_d_5_32 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 9 [2430992276553829]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_33 : List (List Nat) := [[w0,w8,w3,w144,w67,w56],[w68,w0,w8,w3,w144,w56],[w231,w0,w8,w146,w3,w14],[w0,w8,w3,w247,w14,w56],[w31,w0,w3,w164,w14,w56],[w0,w8,w248,w3,w14,w56],[w31,w249,w0,w3,w14,w56],[w250,w31,w0,w8,w3,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_33 : LevelN true s29_T 5 s29_d_5_33 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 10 [3653057667639276383,0]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_34 : List (List Nat) := [[w251,w0,w8,w3,w14,w56],[w31,w0,w8,w3,w202,w56],[w252,w0,w8,w3,w14,w56],[w31,w0,w8,w3,w217,w56],[w206,w31,w0,w8,w3,w56],[w31,w0,w8,w208,w3,w56],[w0,w3,w162,w14,w56,w84],[w0,w8,w3,w253,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_34 : LevelN true s29_T 5 s29_d_5_34 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 7 [2350951952470]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_35 : List (List Nat) := [[w0,w55,w3,w14,w56,w84],[w0,w229,w3,w14,w56,w84],[w254,w26,w0,w8,w3,w56],[w255,w8,w3,w147,w14,w56],[w255,w8,w3,w14,w87,w56],[w255,w220,w8,w3,w14,w56],[w78,w209,w8,w3,w14,w56],[w0,w8,w3,w256,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_35 : LevelN true s29_T 5 s29_d_5_35 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 11 [2454291120488771874,3343]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_36 : List (List Nat) := [[w0,w257,w8,w3,w14,w56],[w188,w78,w0,w3,w14,w56],[w258,w0,w8,w3,w14,w56],[w259,w0,w8,w3,w14,w56],[w0,w8,w55,w36,w14,w56],[w26,w152,w0,w8,w3,w56],[w0,w3,w260,w14,w56],[w152,w0,w8,w3,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_36 : LevelN true s29_T 5 s29_d_5_36 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 15 [6855361670217617494,36]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_37 : List (List Nat) := [[w165,w0,w8,w3,w14,w56],[w165,w0,w8,w3,w56],[w188,w0,w8,w36,w14,w56],[w165,w0,w8,w14,w56],[w261,w0,w8,w3,w14,w56],[w0,w8,w3,w14,w262,w56],[w263,w0,w8,w3,w14,w56],[w0,w8,w3,w264,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_37 : LevelN true s29_T 5 s29_d_5_37 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 14 [1119742135489384952,550272]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_38 : List (List Nat) := [[w210,w8,w3,w67,w154,w56],[w210,w8,w3,w14,w221,w56],[w188,w0,w8,w3,w67,w56],[w68,w188,w0,w8,w3,w56],[w0,w8,w3,w222,w154,w56],[w0,w3,w164,w14,w154,w56],[w265,w0,w8,w3,w14,w56],[w0,w8,w3,w203,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_38 : LevelN true s29_T 5 s29_d_5_38 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 13 [387938857832872538,9]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_39 : List (List Nat) := [[w0,w8,w3,w14,w266,w56],[w0,w3,w14,w101,w154,w56],[w211,w0,w8,w3,w14,w56],[w8,w3,w67,w267,w154,w56],[w0,w3,w67,w101,w154,w56],[w173,w0,w3,w67,w154,w56],[w211,w0,w8,w3,w67,w56],[w211,w0,w8,w3,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_39 : LevelN true s29_T 5 s29_d_5_39 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 10 [7347164937295605861]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_40 : List (List Nat) := [[w0,w8,w3,w14,w268,w56],[w0,w8,w208,w154,w56],[w0,w3,w14,w154,w170,w56],[w0,w3,w14,w170,w56],[w26,w0,w8,w55,w14,w56],[w0,w269,w3,w14,w56],[w26,w0,w8,w3,w222,w56],[w37,w0,w3,w14,w101,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_40 : LevelN true s29_T 5 s29_d_5_40 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 26 [9188000715613151874,4544945619612971771,52568873]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_41 : List (List Nat) := [[w32,w8,w3,w223,w14,w56],[w68,w26,w32,w8,w3,w56],[w0,w8,w229,w3,w67,w56],[w68,w0,w8,w229,w3,w56],[w0,w270,w3,w14,w56],[w26,w0,w3,w164,w14,w56],[w26,w0,w8,w3,w202,w56],[w68,w263,w0,w8,w3,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_41 : LevelN true s29_T 5 s29_d_5_41 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 12 [580071284937726629]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_42 : List (List Nat) := [[w26,w263,w0,w8,w3,w56],[w68,w26,w271,w8,w3,w56],[w3,w272,w164,w14,w56],[w8,w3,w272,w14,w216,w56],[w143,w8,w3,w272,w14,w56],[w0,w3,w164,w14,w216,w56],[w143,w0,w3,w164,w14,w56],[w3,w164,w273,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_42 : LevelN true s29_T 5 s29_d_5_42 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 22 [3613983340104983080,106599781903154]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_43 : List (List Nat) := [[w0,w3,w164,w14,w274,w56],[w275,w0,w3,w164,w14,w56],[w276,w0,w3,w14,w216,w56],[w276,w143,w0,w3,w14,w56],[w277,w0,w8,w3,w14,w56],[w0,w8,w278,w3,w14,w56],[w279,w0,w8,w3,w14],[w0,w8,w3,w14,w102,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_43 : LevelN true s29_T 5 s29_d_5_43 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 11 [7600992773386931]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_44 : List (List Nat) := [[w0,w8,w280,w3,w14,w56],[w281,w0,w8,w3,w14,w56],[w281,w0,w8,w3,w202,w56],[w0,w8,w3,w14,w282,w56],[w0,w8,w3,w203,w282,w56],[w283,w8,w3,w14,w217,w56],[w283,w8,w157,w3,w14,w56],[w166,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_44 : LevelN true s29_T 5 s29_d_5_44 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 11 [2884637580886102]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_45 : List (List Nat) := [[w0,w8,w3,w284,w14,w56],[w3,w14,w267,w101,w56],[w8,w3,w14,w267,w128,w56],[w0,w3,w14,w101,w128,w56],[w206,w0,w3,w14,w101,w56],[w3,w14,w101,w213,w56],[w0,w3,w14,w101,w214,w56],[w285,w0,w3,w14,w101,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_45 : LevelN true s29_T 5 s29_d_5_45 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 31 [13099724133580779961,15560910818424238517,6590445274296703771,7619554204300059]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_46 : List (List Nat) := [[w173,w206,w0,w3,w14,w56],[w0,w8,w286,w3,w14,w56],[w287,w0,w8,w3,w14],[w0,w8,w3,w288,w14,w56],[w0,w8,w3,w289,w14,w56],[w271,w8,w3,w132,w14,w56],[w0,w8,w3,w290,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_46 : LevelN true s29_T 5 s29_d_5_46 := levelStep_fast (nl := 129) (nx := s29_x_4) (decHints s29_P 23 [1299429253113803551,23124883474]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_d_5 : List (List Nat) := (((((s29_d_5_0 ++ s29_d_5_1) ++ (s29_d_5_2 ++ (s29_d_5_3 ++ s29_d_5_4))) ++ ((s29_d_5_5 ++ (s29_d_5_6 ++ s29_d_5_7)) ++ (s29_d_5_8 ++ (s29_d_5_9 ++ s29_d_5_10)))) ++ (((s29_d_5_11 ++ (s29_d_5_12 ++ s29_d_5_13)) ++ (s29_d_5_14 ++ (s29_d_5_15 ++ s29_d_5_16))) ++ ((s29_d_5_17 ++ (s29_d_5_18 ++ s29_d_5_19)) ++ (s29_d_5_20 ++ (s29_d_5_21 ++ s29_d_5_22))))) ++ ((((s29_d_5_23 ++ (s29_d_5_24 ++ s29_d_5_25)) ++ (s29_d_5_26 ++ (s29_d_5_27 ++ s29_d_5_28))) ++ ((s29_d_5_29 ++ (s29_d_5_30 ++ s29_d_5_31)) ++ (s29_d_5_32 ++ (s29_d_5_33 ++ s29_d_5_34)))) ++ (((s29_d_5_35 ++ (s29_d_5_36 ++ s29_d_5_37)) ++ (s29_d_5_38 ++ (s29_d_5_39 ++ s29_d_5_40))) ++ ((s29_d_5_41 ++ (s29_d_5_42 ++ s29_d_5_43)) ++ (s29_d_5_44 ++ (s29_d_5_45 ++ s29_d_5_46))))))
set_option maxRecDepth 16384 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s29_l_5_0 s29_l_5_1) (LevelN_append s29_l_5_2 (LevelN_append s29_l_5_3 s29_l_5_4))) (LevelN_append (LevelN_append s29_l_5_5 (LevelN_append s29_l_5_6 s29_l_5_7)) (LevelN_append s29_l_5_8 (LevelN_append s29_l_5_9 s29_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s29_l_5_11 (LevelN_append s29_l_5_12 s29_l_5_13)) (LevelN_append s29_l_5_14 (LevelN_append s29_l_5_15 s29_l_5_16))) (LevelN_append (LevelN_append s29_l_5_17 (LevelN_append s29_l_5_18 s29_l_5_19)) (LevelN_append s29_l_5_20 (LevelN_append s29_l_5_21 s29_l_5_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s29_l_5_23 (LevelN_append s29_l_5_24 s29_l_5_25)) (LevelN_append s29_l_5_26 (LevelN_append s29_l_5_27 s29_l_5_28))) (LevelN_append (LevelN_append s29_l_5_29 (LevelN_append s29_l_5_30 s29_l_5_31)) (LevelN_append s29_l_5_32 (LevelN_append s29_l_5_33 s29_l_5_34)))) (LevelN_append (LevelN_append (LevelN_append s29_l_5_35 (LevelN_append s29_l_5_36 s29_l_5_37)) (LevelN_append s29_l_5_38 (LevelN_append s29_l_5_39 s29_l_5_40))) (LevelN_append (LevelN_append s29_l_5_41 (LevelN_append s29_l_5_42 s29_l_5_43)) (LevelN_append s29_l_5_44 (LevelN_append s29_l_5_45 s29_l_5_46))))))
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 375 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := [[w13,w3,w6,w14,w56],[w8,w43,w3,w14,w56],[w136,w8,w3,w14,w56],[w8,w13,w36,w3,w14,w56],[w8,w13,w3,w14,w154,w56],[w37,w8,w13,w3,w14,w56],[w26,w8,w13,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 279 [7475333108128599474,15816006061811807867,2613341363963133367,14038038674248114461,15081758121088117789,8555540904058991290,13482571724525888187,2356890791600421815,2387237320453239483,16168028240341618944,4754595408693445619,13487730817773583287,7057250521070039823,2644790222683108064,5413921745499475551,1234603064368976459,1446114055402106882,12344737507863892244,17806971372057859359,4767094750598660995,3437091082651981092,17371039012146080546,13478171239918933088,16256888138893435153,17951173228217233601,112]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w8,w13,w140,w3,w14,w56],[w194,w8,w13,w3,w14,w56],[w8,w13,w3,w67,w14,w56],[w68,w8,w13,w3,w14,w56],[w8,w9,w3,w14,w56],[w8,w3,w14,w56,w168],[w12,w8,w3,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 246 [13993319878310969453,169925145584996908,1891275719615848238,12688140984766435808,1157456161599852555,914230793076806353,15218581564866905005,4548078975218372619,16154421894038233383,3148074778724873265,15218784684355879441,792637318153306117,12699600858143307019,16153979184262898144,1156333423390769009,8033532951707782431,18025360019486166896,16167929456972728886,13239932779749922134,12758147414394532215,17432622851349490448,1198222822776172944,256]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w11,w12,w8,w3,w14,w56],[w12,w8,w3,w14,w35,w56],[w31,w12,w8,w3,w14,w56],[w78,w12,w8,w3,w14,w56],[w12,w8,w36,w3,w14,w56],[w12,w8,w3,w14,w154,w56],[w37,w12,w8,w3,w14,w56],[w26,w12,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 236 [2369088066512358923,12734806505321144609,2387102076954792304,8101823400511582385,800499375089323531,2661821654588446319,17687694224319444847,796867801495243761,13187932545545361904,5746860645338051056,6125043859999494900,214325263042945200,12685233101868154127,8006879339711033520,8011375012496739106,17375714204016850166,8942488670430171698,2167127595941935802,7282329736627834642,148937694012967766,18240545159932519664,847514675096661007,1243820334748076817,17433710475045030426,69572]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w12,w8,w140,w3,w14,w56],[w194,w12,w8,w3,w14,w56],[w12,w8,w3,w67,w14,w56],[w68,w12,w8,w3,w14,w56],[w8,w3,w6,w14,w56,w133],[w11,w8,w3,w14,w56,w133],[w8,w3,w14,w35,w56,w133],[w31,w8,w3,w14,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 286 [9118273054772255,839625376936232047,3336921033594446002,17298607708385056047,17417373591389932331,1157162321223680454,7633703279597125633,8032716061450195391,5742354229889853181,55441014412952818,11459584418312486943,2355434316264460297,11169197487052292625,17370349614279356896,8607419517534994433,1725776270902552539,17392746687612004343,3460030091150720898,8897834506774345087,11398806682171314,2193947177402890019,8635497664281223922,6879091965408972574,8529630719061963508,2050641069065319287,3995399836112724215,6160219741106474111,13832804602416861047,30810780531]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_4 : List (List Nat) := [[w78,w8,w3,w14,w56,w133],[w117,w8,w3,w14,w56],[w8,w36,w3,w14,w56,w133],[w8,w3,w14,w154,w56,w133],[w37,w8,w3,w14,w56,w133],[w26,w8,w3,w14,w56,w133],[w8,w140,w3,w14,w56,w133],[w194,w8,w3,w14,w56,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 249 [7778662081226338816,13795053957613028103,6948615655005683719,17996256529472808800,13795370302613209003,13776088248578536060,15849046698597556776,17811369163905705298,3215334562165684082,16859996649151778095,12370255613092080555,13049455618297901059,2460980111926277466,17868927783861748395,3440506667742178290,13632246740550102962,16092857632313848362,910554365980361729,867780065397517247,17453605849619034767,17437990547211364122,3992335347806762,3661197829561384994,157683105462756303,805322496]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_5 : List (List Nat) := [[w8,w178,w3,w14,w56],[w8,w3,w67,w14,w56,w133],[w68,w8,w3,w14,w56,w133],[w21,w8,w3,w6,w14,w56],[w11,w0,w3,w6,w14,w56],[w0,w3,w6,w14,w56,w84],[w0,w8,w36,w3,w6,w14,w56],[w0,w8,w36,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 243 [14949364011254106359,6856492875873591079,6322772898984910707,17727859856298013269,792562266411758083,8921350129609285122,10314091091124342579,3458954671602332453,8302104644240535600,3620615936851303666,13615230015379800115,854289132945596464,12757308926796893819,18226464555216724146,5404057727643229681,1593796766897078288,16073648414732197394,4268052436997026112,9869514632568091575,6555656846461512491,12843187739438528175,1635421008788530242,15326455547107073822,4903844944508952785,7744771578437258018,2160076213350118161,178]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_6 : List (List Nat) := [[w37,w0,w8,w3,w6,w14,w56],[w26,w0,w8,w6,w14,w56],[w0,w8,w140,w3,w6,w14,w56],[w0,w8,w140,w6,w14,w56],[w231,w0,w8,w3,w6,w14,w56],[w194,w0,w8,w6,w14,w56],[w0,w8,w3,w28,w6,w14,w56],[w0,w8,w3,w28,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_6 : LevelN true s29_T 6 s29_d_6_6 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 170 [18168047636696943373,942449777274261898,17373205048965470769,8262127909280539016,1315964814862892923,861087190310990268,1346895435847120527,13326205283773170475,3593778989162265344,1243293367225061155,1887381106911871044,72359620872626477,1255118971463798748,17586358027701072351,4904247325337653056,3594226830116856907,768]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_7 : List (List Nat) := [[w0,w8,w3,w14,w179,w56],[w158,w0,w8,w3,w6,w14,w56],[w158,w0,w8,w3,w14,w56],[w225,w0,w8,w3,w14,w56],[w0,w8,w3,w139,w6,w14,w56],[w0,w8,w3,w139,w6,w14],[w0,w8,w3,w139,w14,w56],[w0,w8,w3,w139,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_7 : LevelN true s29_T 6 s29_d_6_7 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 255 [1905855064575140321,15632393558576702961,955044667166946072,1233442998126035983,12998891226776875487,13812633151677478,11463338284335675059,1621604190196774578,4856486511908181,10455813460282897168,18379717142576880479,86748628260223543,3593624127931545841,2167549847167310511,2440688296646427103,2157614676720979738,3914567149137637795,5239308872924576342,15181963308878281779,10629369984280707128,12768340319919797009,11599602879788001496,10063493247421774010,4094128431681116346,2440699961819338961,17533672179246423831,25629]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_8 : List (List Nat) := [[w156,w0,w8,w3,w6,w14,w56],[w156,w0,w8,w3,w6,w14],[w156,w0,w8,w3,w14],[w80,w0,w8,w3,w14,w56],[w0,w8,w3,w6,w67,w14,w56],[w0,w8,w3,w6,w14,w56,w90],[w135,w0,w8,w3,w6,w14,w56],[w68,w0,w8,w3,w6,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_8 : LevelN true s29_T 6 s29_d_6_8 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 150 [2159266973240936315,17378164452567755652,12795885401130201528,11825878409999519506,11464508876190859743,17416015650874261763,647957265201066781,2000408978409849020,6131115083014725564,16238908857426994709,16103588912677698097,15284637939881167937,16437558659065174257,1225247508063854065,10570319818651619807,4778846400872193520,18177968392197447153,4080095785115]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_9 : List (List Nat) := [[w45,w11,w8,w3,w14,w56],[w291,w0,w8,w3,w14,w56],[w0,w8,w3,w14,w34,w56],[w292,w0,w8,w3,w14,w56],[w0,w8,w30,w3,w14,w56],[w293,w0,w8,w3,w14,w56],[w0,w8,w294,w3,w14,w56],[w11,w0,w8,w36,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_9 : LevelN true s29_T 6 s29_d_6_9 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 229 [2160515588614223383,1302115387810977621,6998911239167086594,12839764810246334037,5860966618063512100,1446078878598662015,6989649044484199444,12839764810248431189,7018039101088080422,1243293944235159829,5939315046218732052,1812736387009897045,1608161229117989665,4612830696270139734,4774046648770859393,4918176141787955522,3440616190530]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_10 : List (List Nat) := [[w26,w11,w0,w8,w14,w56],[w11,w0,w8,w140,w14,w56],[w194,w11,w0,w8,w14,w56],[w11,w0,w8,w3,w67,w14,w56],[w11,w0,w8,w3,w14,w56,w90],[w135,w11,w0,w8,w3,w14,w56],[w68,w11,w0,w8,w3,w14,w56],[w31,w0,w3,w14,w35,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_10 : LevelN true s29_T 6 s29_d_6_10 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 121 [17372686222024262113,2463099401170640802,3612504895426412611,4891372218334913572,1225012161761369876,9041475366356568883,9162982320525791,10525476383685205825,12646278321797206304,17435715761785334524,589560381967]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_11 : List (List Nat) := [[w0,w3,w14,w35,w56,w84],[w0,w8,w36,w3,w14,w35,w56],[w0,w8,w36,w3,w35,w56],[w37,w0,w8,w3,w35,w56],[w26,w0,w8,w3,w14,w35,w56],[w0,w8,w51,w3,w14,w35,w56],[w0,w8,w51,w3,w14,w56],[w207,w0,w8,w3,w14,w35,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_11 : LevelN true s29_T 6 s29_d_6_11 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 126 [18423955539369541855,1986564298379485093,2005774061197713166,5415728194011208539,1005533512649989963,13279718891523359860,13278503142943830294,18268489819267445060,9302303755987553071,2918689590924849607,5206406506989577394,3459349736975967307,142396608333608]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_12 : List (List Nat) := [[w207,w0,w8,w3,w14,w56],[w0,w8,w140,w3,w14,w35,w56],[w0,w8,w3,w14,w35,w56,w108],[w231,w0,w8,w3,w14,w35,w56],[w194,w0,w8,w3,w14,w35,w56],[w0,w8,w3,w67,w14,w35,w56],[w0,w8,w3,w67,w35,w56],[w135,w0,w8,w3,w14,w35,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_12 : LevelN true s29_T 6 s29_d_6_12 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 113 [4747147038093038870,1897688767481848132,17537544172876471793,4094992647797032477,16100861482629015587,9735797267958302561,17418342119349248479,17891783030518887965,17422146699786311197,18032658318968722645,1953316780495725348,17525227974838066675,3512008192801]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_13 : List (List Nat) := [[w68,w0,w8,w3,w35,w56],[w0,w8,w3,w14,w75,w35,w56],[w0,w8,w3,w14,w75,w56],[w295,w0,w8,w3,w14,w35,w56],[w82,w0,w8,w3,w14,w56],[w31,w0,w8,w3,w144,w14,w56],[w0,w8,w3,w144,w14,w56],[w31,w0,w296,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_13 : LevelN true s29_T 6 s29_d_6_13 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 166 [4612819743550944307,1953299120457784884,6882000542827421176,17524491536683884365,3847029786700395533,12996040199938896771,2158088515793040177,3693431301500584118,3703706383661695416,12911872366585520402,2168118831998931377,1446125518676448790,234769114618994196,5269536048558497552,2411]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_14 : List (List Nat) := [[w0,w296,w8,w3,w14,w56],[w218,w0,w8,w3,w14,w56],[w31,w0,w8,w3,w14,w56,w227],[w31,w0,w8,w146,w3,w14,w56],[w0,w8,w146,w3,w14,w56],[w31,w0,w8,w36,w3,w56],[w31,w0,w8,w3,w14,w154,w56],[w37,w31,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_14 : LevelN true s29_T 6 s29_d_6_14 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 137 [5494636883163108950,7723675843769287275,6582915080593303842,12914933475677774098,3204645612372832401,17682087841936656223,17570780206411535373,4612848280386417792,5423663893196960563,17532395378296591380,12913712452575250919,653216281286]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_15 : List (List Nat) := [[w37,w31,w0,w8,w3,w56],[w31,w0,w8,w140,w3,w14,w56],[w31,w0,w8,w3,w14,w56,w108],[w231,w31,w0,w8,w3,w14,w56],[w194,w31,w0,w8,w3,w14,w56],[w31,w0,w8,w3,w67,w56],[w31,w0,w8,w3,w14,w56,w90],[w68,w31,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_15 : LevelN true s29_T 6 s29_d_6_15 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 90 [7715065847931814929,1008665308430393195,17494004231388918500,14299455485440710429,17331854648241157234,695557614893831965,3204622785738666463,329169451332956639,2176452013561254916,8778047661781759028,14380]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_16 : List (List Nat) := [[w68,w31,w0,w8,w3,w56],[w0,w8,w36,w3,w14,w56,w84],[w0,w8,w3,w14,w154,w56,w84],[w37,w0,w8,w3,w14,w56,w84],[w26,w0,w8,w3,w14,w56,w84],[w0,w8,w297,w3,w14,w56],[w298,w0,w8,w3,w14,w56],[w0,w8,w3,w253,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_16 : LevelN true s29_T 6 s29_d_6_16 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 178 [9457121470993086931,1005199967232925171,5724602802365345541,12734825157274236815,1153907224822308778,18086370547809223135,11584102753099447216,7279333239429240975,3613078923153253730,19150366356541986,1154066398492053600,76561266684201240,4613202678844003072,1302159949576909659,4672933888479]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_17 : List (List Nat) := [[w254,w0,w8,w3,w14,w56],[w78,w255,w8,w3,w14,w56],[w78,w0,w8,w3,w147,w14,w56],[w0,w8,w3,w147,w14,w56],[w78,w0,w299,w8,w3,w14,w56],[w0,w299,w8,w3,w14,w56],[w78,w0,w8,w3,w14,w87,w56],[w0,w8,w3,w14,w87,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_17 : LevelN true s29_T 6 s29_d_6_17 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 175 [2383041045164545286,17884638580383694848,2157787585055832093,7502420114054259528,1970357080649735,5485720044533219807,11871296574025244176,1373898400361350161,2388330511497173017,13557283370641148947,9377127760684511778,2158105010792039570,17909084207172155480,4632471760679622294,4747658303334845936,1024]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_18 : List (List Nat) := [[w78,w0,w220,w8,w3,w14,w56],[w0,w220,w8,w3,w14,w56],[w78,w0,w8,w36,w3,w14,w56],[w78,w0,w8,w3,w14,w154,w56],[w37,w78,w0,w8,w3,w14,w56],[w26,w78,w0,w8,w3,w14,w56],[w0,w8,w36,w3,w162,w14,w56],[w0,w8,w3,w162,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_18 : LevelN true s29_T 6 s29_d_6_18 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 104 [2446973449371288031,1235112513150717849,16943449041088299826,1241492870536895986,17485258487155491295,2054168232284305437,12829991307351706627,4975899571108753940,2616837450590676559,4774462079698029342,206210089999]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_19 : List (List Nat) := [[w37,w0,w8,w36,w14,w56],[w26,w0,w8,w36,w3,w56],[w0,w8,w300,w3,w14,w56],[w0,w8,w36,w3,w14,w56,w301],[w152,w0,w8,w36,w3,w14,w56],[w152,w0,w8,w3,w14,w56],[w0,w8,w36,w3,w14,w154,w56],[w0,w8,w36,w3,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_19 : LevelN true s29_T 6 s29_d_6_19 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 140 [9811135932473901535,2385258403567900713,7090114296276967201,4778180525032677925,3467247422695223858,6140133522296409778,10376610210527864373,13777112647098905378,16725789100430209597,1809869717259195170,11681799020041343250,2157832380040159713,2167049]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_20 : List (List Nat) := [[w0,w8,w36,w14,w154,w56],[w0,w8,w36,w3,w14,w56,w108],[w194,w0,w8,w36,w3,w14,w56],[w0,w8,w36,w3,w14,w56,w90],[w68,w0,w8,w36,w3,w14,w56],[w210,w8,w3,w14,w154,w56],[w188,w0,w8,w3,w14,w56],[w37,w0,w8,w3,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_20 : LevelN true s29_T 6 s29_d_6_20 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 108 [17913222134686713103,9377780713355557149,2161360676895796921,16135034590643359593,1705639514994227345,17913381914335609111,1609215969970923805,17501269850834866497,9358217796838809579,16120949262402051866,16274071655328853137,1972771]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_21 : List (List Nat) := [[w26,w0,w8,w14,w154,w56],[w0,w8,w140,w3,w14,w154,w56],[w231,w0,w8,w3,w14,w154,w56],[w0,w8,w3,w67,w14,w154,w56],[w0,w8,w3,w67,w154,w56],[w135,w0,w8,w3,w14,w154,w56],[w68,w0,w8,w3,w154,w56],[w0,w8,w3,w14,w221,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_21 : LevelN true s29_T 6 s29_d_6_21 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 115 [1273726075881488657,10511127575167469848,2159664791879098910,13450880759491583754,17886641825652006668,7803082252399438961,11664160345715498860,2502064042851048949,15963186860413286859,3303549316196428800,7818389702047560328,18012390668069886015,12718315550369773789,1991118427719901098,17859180]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_22 : List (List Nat) := [[w0,w8,w3,w14,w221,w56],[w302,w0,w8,w3,w14,w154,w56],[w303,w0,w8,w3,w14,w56],[w37,w0,w8,w55,w3,w14,w56],[w0,w8,w55,w3,w14,w56],[w304,w0,w8,w3,w14,w56],[w37,w0,w8,w3,w14,w56,w305],[w37,w0,w8,w3,w14,w222,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_22 : LevelN true s29_T 6 s29_d_6_22 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 152 [6212244367067488051,1239673840124245043,13407559277897388048,6131106085290077322,16226892843498890773,7716967997319031345,1005821565172053682,2173075741161901957,1451358007653693112,11664279183055402091,11664096837791732333,2459848476752888366,2453777759758066483,4018]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_23 : List (List Nat) := [[w0,w8,w3,w14,w222,w56],[w37,w26,w0,w8,w3,w14,w56],[w37,w26,w0,w8,w3,w56],[w37,w26,w0,w8,w14,w56],[w37,w0,w8,w3,w14,w56,w108],[w37,w194,w0,w8,w3,w14,w56],[w37,w0,w8,w3,w67,w14,w56],[w135,w37,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_23 : LevelN true s29_T 6 s29_d_6_23 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 81 [3914567767672545075,16129956471046792022,2558334868545089441,2390091505837088242,16283360328235425265,10205683735726754343,16107510571651467537,16139534998057236113,2161642525672995408,15600675595]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_24 : List (List Nat) := [[w26,w32,w8,w3,w14,w56],[w0,w8,w229,w3,w14,w56],[w306,w0,w8,w3,w14,w56],[w26,w0,w8,w3,w14,w56,w125],[w26,w0,w8,w3,w223,w14,w56],[w0,w8,w3,w223,w14,w56],[w26,w0,w8,w140,w3,w14,w56],[w231,w26,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_24 : LevelN true s29_T 6 s29_d_6_24 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 158 [16068863335068694177,16111959831301984689,17371898224429830833,2890740512263823116,17371228266149712193,7013601487622191901,1230680159613292870,82736126717989657,13398685940350296259,18131267360036798736,4846404633445488194,3537859124295434515,18379085357827190025,17350954421409901341,53939370781]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_25 : List (List Nat) := [[w26,w0,w8,w3,w67,w56],[w26,w0,w8,w3,w14,w56,w90],[w68,w26,w0,w8,w3,w14,w56],[w68,w26,w0,w8,w3,w56],[w8,w140,w3,w272,w14,w56],[w0,w8,w3,w164,w14,w56],[w0,w140,w3,w164,w14,w56],[w0,w3,w164,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_25 : LevelN true s29_T 6 s29_d_6_25 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 230 [2652680168012985,11263445268264714386,2998745998508068811,17994292700280232233,12817130856175663389,10532154476706078200,6866615015138516939,1223212969689669003,16078834387562115983,2305899093743008689,205791136602518112,3731829541644148226,6212244368409215548,6205383189531456051,4094529810302705139,1446882756880711744,3594501572460933666,16081986891329708594,13993566035822981041,4326866268195856931,12803490414546108988,16797848482595611586,13969940793241837042,12876989661444169521,217746454738]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_26 : List (List Nat) := [[w276,w0,w140,w3,w14,w56],[w0,w8,w140,w3,w14,w216,w56],[w0,w8,w3,w14,w216,w56],[w143,w0,w8,w140,w3,w14,w56],[w143,w0,w8,w3,w14,w56],[w194,w0,w8,w140,w3,w14],[w0,w8,w140,w3,w14,w108],[w249,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_26 : LevelN true s29_T 6 s29_d_6_26 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 179 [8246672779000947506,17447563029995642658,1310847985159126045,4331898456513491423,17682660799812991266,72662058596321322,11363109079979602465,7302061556143993311,81628912709017076,12651648549123669808,6918058112358620665,1152940273901375744,16069406425008308512,4613468349963179969,4789473749603345,33017324048656]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_27 : List (List Nat) := [[w0,w8,w3,w127,w14,w56],[w250,w0,w8,w3,w14,w56],[w0,w8,w307,w3,w14,w56],[w0,w8,w3,w14,w202,w56],[w0,w8,w3,w202,w56],[w0,w8,w3,w203,w14,w56],[w0,w8,w3,w203,w56],[w231,w194,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_27 : LevelN true s29_T 6 s29_d_6_27 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 215 [10096494221920176528,16145706010158423956,1235263663573980517,1761434670136315394,7308305215646346753,5104898354836741,296679133165012000,361806844083079168,16089191521723131888,81389913176025793,16200870559201943486,12104179534322273778,9375944401538820082,5788824914647260658,11046417150693627542,16078168607216460255,17297852140672852129,2657375628271084813,18285141782808441311,16182007534827997591,1224980198286548758,1114113]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_28 : List (List Nat) := [[w194,w283,w8,w3,w14,w56],[w0,w8,w245,w3,w14,w56],[w194,w0,w8,w3,w14,w217,w56],[w0,w8,w3,w14,w217,w56],[w194,w0,w8,w157,w3,w14,w56],[w0,w8,w157,w3,w14,w56],[w8,w3,w67,w14,w267,w56],[w0,w8,w3,w14,w101,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_28 : LevelN true s29_T 6 s29_d_6_28 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 207 [2216297751574050305,1229482771288670687,3536840169147666432,4612865916305088019,1265161709467832705,3239607019070075897,1211995276352544648,2157787391330361377,17966642992514173436,16110533781505691590,188414372863669553,17525532623848476960,2157840167991717149,14627702123674939965,4553620465819452256,6005121249300243901,17565197377696261558,12804634875587183901,14710642020848177]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_29 : List (List Nat) := [[w0,w3,w67,w14,w101,w56],[w0,w3,w14,w101,w56],[w173,w0,w3,w67,w14,w56],[w0,w8,w3,w67,w14,w128,w56],[w0,w8,w3,w14,w128,w56],[w206,w0,w8,w3,w67,w14,w56],[w206,w0,w8,w3,w14,w56],[w68,w0,w8,w3,w67,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_29 : LevelN true s29_T 6 s29_d_6_29 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 218 [12885325413479182171,15122865118178816229,12806366100088233460,12905939469750977329,1971423187714553269,13093883722793163611,17950040914775826869,9015629831850633757,15416720588705157599,3580840204752499483,8319264486852352830,11321470240559936287,17524512449014406641,1374954542176288029,5860966618062941225,1158288328573101455,16077969489094771488,10604237554890702672,4804529312983307874,16078695232117481506,17734611630460907344,6918429704331293151,2678285804253952]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_30 : List (List Nat) := [[w0,w8,w3,w67,w14,w90],[w89,w0,w8,w3,w14,w56],[w0,w8,w236,w3,w14,w56],[w131,w0,w8,w3,w14,w56],[w0,w8,w308,w3,w14,w56],[w0,w8,w3,w309,w14,w56],[w0,w8,w238,w3,w14,w56],[w135,w68,w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_30 : LevelN true s29_T 6 s29_d_6_30 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 206 [15122815971913369728,4053821443829751867,436269296025600068,17501138600874070016,2158418301176649229,1333628638328726733,5071428459092410848,16145736725628453905,17682647397995909395,10525229029632517645,1004585291459085124,1225067430386466870,16145995102286779412,6980333502634266100,5899474568987549188,2570523197440032,612490099895901688]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_31 : List (List Nat) := [[w68,w271,w8,w3,w14,w56],[w0,w8,w167,w3,w14,w56],[w68,w0,w8,w3,w132,w14,w56],[w0,w8,w3,w132,w14,w56],[w68,w0,w8,w208,w3,w14,w56],[w0,w8,w208,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_31 : LevelN true s29_T 6 s29_d_6_31 := levelStep_fast (nl := 375) (nx := s29_x_5) (decHints s29_P 151 [2588758287960203419,2159532096554533632,6212244365692109739,2674559711121334495,4914553377123414915,12718335914719124979,12524318519993966105,3530858632764986385,43683693086056704,2694668143902533787,5751623692494774821,8205284871291346418,17880135087861800494,841132573]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_d_6 : List (List Nat) := (((((s29_d_6_0 ++ s29_d_6_1) ++ (s29_d_6_2 ++ s29_d_6_3)) ++ ((s29_d_6_4 ++ s29_d_6_5) ++ (s29_d_6_6 ++ s29_d_6_7))) ++ (((s29_d_6_8 ++ s29_d_6_9) ++ (s29_d_6_10 ++ s29_d_6_11)) ++ ((s29_d_6_12 ++ s29_d_6_13) ++ (s29_d_6_14 ++ s29_d_6_15)))) ++ ((((s29_d_6_16 ++ s29_d_6_17) ++ (s29_d_6_18 ++ s29_d_6_19)) ++ ((s29_d_6_20 ++ s29_d_6_21) ++ (s29_d_6_22 ++ s29_d_6_23))) ++ (((s29_d_6_24 ++ s29_d_6_25) ++ (s29_d_6_26 ++ s29_d_6_27)) ++ ((s29_d_6_28 ++ s29_d_6_29) ++ (s29_d_6_30 ++ s29_d_6_31)))))
set_option maxRecDepth 16384 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s29_l_6_0 s29_l_6_1) (LevelN_append s29_l_6_2 s29_l_6_3)) (LevelN_append (LevelN_append s29_l_6_4 s29_l_6_5) (LevelN_append s29_l_6_6 s29_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s29_l_6_8 s29_l_6_9) (LevelN_append s29_l_6_10 s29_l_6_11)) (LevelN_append (LevelN_append s29_l_6_12 s29_l_6_13) (LevelN_append s29_l_6_14 s29_l_6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s29_l_6_16 s29_l_6_17) (LevelN_append s29_l_6_18 s29_l_6_19)) (LevelN_append (LevelN_append s29_l_6_20 s29_l_6_21) (LevelN_append s29_l_6_22 s29_l_6_23))) (LevelN_append (LevelN_append (LevelN_append s29_l_6_24 s29_l_6_25) (LevelN_append s29_l_6_26 s29_l_6_27)) (LevelN_append (LevelN_append s29_l_6_28 s29_l_6_29) (LevelN_append s29_l_6_30 s29_l_6_31)))))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 252 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w8,w13,w3,w14,w56],[w12,w8,w3,w14,w56],[w8,w3,w14,w56,w133],[w0,w8,w3,w6,w14,w56],[w11,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 247 [16519754899626673766,66670183768150489,13067991513282161725,13622075367709042272,806408990241807627,17735003762588774576,17295827326424997747,17839311594832656259,4581272314044221296,17296953789177115642,2233998659865015779,16468616776987844189,6320374812524079025,2251372513283520123,16486909459176679352,8003300079876441843,17432622852304236306,18383589161248845712,3407526649816666470,1086298820699025424,9018580664423761148,5536156862178088806,17375716827716448798,16462047528855073330,15527698850563718435,5536125123458109303,10732787033167688334,18378982251462717729,196]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w0,w8,w3,w14,w35,w56],[w31,w0,w8,w3,w14,w56],[w0,w8,w3,w14,w56,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 190 [2036743158041265124,2042208456753836487,4688104580995387895,18045717330729898228,7637101899701782756,8032717213619757304,9940645052884707069,9153002534623742367,6296813136333238401,3445527772762877015,4918915418633606647,7491033231907590905,3184316706826929124,5128522939362996935,17906162556091830094,17608829297695010577,14410251716523325874,361702826946003940,15344577598923802118,16716657536388040420,342042690330693503,19218085341151022]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w78,w0,w8,w3,w14,w56],[w0,w8,w36,w3,w14,w56],[w0,w8,w3,w14,w154,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 232 [7261145125965727308,17553897471845023814,18212436993638055872,14331839384438109147,342357486487733444,4918087199893364480,3459618828447251759,7074801769694048259,13060195028353311314,3368334351848893230,1091080499834625858,5467636351949098797,6866713969460312687,9654023360817067191,17352090155943850620,10313963373801193501,12651085395520937873,11656154542538731410,12302334062636375087,11902158008900567798,1742359501394886571,1427381709054417023,2950050294976683391,14936460573698753528,17784437850349358868,13617424696399951996,382001270529]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w37,w0,w8,w3,w14,w56],[w26,w0,w8,w3,w14,w56],[w0,w8,w140,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 259 [17077033246083142242,4579793099431813874,16069423803904738032,13813334986622631441,18099885672259105327,2806358018348756914,3391763252433564267,9335731814807369402,11957770557464440895,18041845891088734962,1447458448891802141,3407238383827165663,11681765339975671708,8943060204700692496,12051528251413613276,8970235046001101436,10499845134543449873,5256129544761505777,11020742563315905711,15758017003379134353,16091469285954546694,17506143140009104177,2233792907442516000,3593796581613055755,17457977315503054325,17551919996396302848,15991335017640918,10315831258956521248,18342944892694765046,51211450345911010,12889001776]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w0,w8,w3,w14,w56,w108],[w231,w0,w8,w3,w14,w56],[w194,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 193 [490332428794851808,2193022211366192390,18414941799457882639,3404170871016124728,4746563175067893262,4638801076028845568,1094093509353545200,17428987861146918686,905027834611713053,18141269975831202032,14925457738214391030,3316410602410839845,16355473324699938913,4738052357734089062,4746675388702199808,4341997480451608346,11593103530737729167,17293999199884480047,5697494368645214435,1941895981080518426,4746512594803710705,3146502]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_5 : List (List Nat) := [[w0,w8,w3,w67,w14,w56],[w0,w8,w3,w14,w56,w90],[w135,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_5 : LevelN true s29_T 7 s29_d_7_5 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 192 [2593141154069004491,4746600960130747568,14631268327397706589,3769284344053624832,17590495278450096975,3401366836966609375,15023261313703737,17533040174839717683,14958617330876106013,216237170496601334,3570119620293376,16068973272722621939,18002301704142194528,16169603307997732114,17907068423246970946,11897932838411100314,5792438447052475120,4611885158616817744,15356694190500999168,17296180881119133440,2446948979924043277,17950795206118842127,10955934351244]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_6 : List (List Nat) := [[w68,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_6 : LevelN true s29_T 7 s29_d_7_6 := levelStep_fast (nl := 252) (nx := s29_x_6) (decHints s29_P 87 [1439380590606354075,4855710555856651110,6409701927384213747,6858982533635465695,12687759130222076924,11171662931554210809,4066521850741649408,4359405222732774479,12662143705415348992,44754574433779770]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ (s29_d_7_1 ++ s29_d_7_2)) ++ ((s29_d_7_3 ++ s29_d_7_4) ++ (s29_d_7_5 ++ s29_d_7_6)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 (LevelN_append s29_l_7_1 s29_l_7_2)) (LevelN_append (LevelN_append s29_l_7_3 s29_l_7_4) (LevelN_append s29_l_7_5 s29_l_7_6)))
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 21 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 21) (nx := s29_x_7) (decHints s29_P 36 [7049231012737748070,14185286408038106214,6754832837388287310,17743993369118438463,97]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 8611013881176815488
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[7,9,10,13,14],[1,3,5,6,11,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [128,512,1024,8192,16384]
def s30_QM : List Nat := [2,8,32,64,2048,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 5 6 64 17043521 1073741823 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2272]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def stop_T : Nat := 5832257872635918208
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3435973836,6,[0,4,3,2],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (264913582878960,5,[1,5,0,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4919131752989213764,3,[4,2,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348813882916864,7,[4,0,3,2],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,1,0,3],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681743360,6,[1,2,0,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (56294136361779,5,[2,0,5,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,5,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (187647121205930,7,[1,3,2,5],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,1,4,3],true) := mkSlice (w := 33) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,1,5,4],false) := mkSlice (w := 5) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14355442858917939,4,[0,5,4,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214294589695,6,[1,5,0,4,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,0,5,4],true) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2459565876494606882,7,[4,3,5,2],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,5,3,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681808895,8,[1,0,2,5,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374687579166474495,8,[1,5,0,3,2],false) := mkEqSlice (src := 3) (dst := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,5,4,1],true) := mkSlice (w := 9) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297829382473034410,9,[1,3,4,5,2],false) := mkSlice (w := 1) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1095216660735,4,[1,2,5,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (16557098929935,4,[1,0,5,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17298308644996116495,7,[0,1,4,5,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,4,0,3,2],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
def stop_Z : List SliceD := [(3435973836,6,[0,4,3,2],false),(264913582878960,5,[1,5,0,3],false),(4919131752989213764,3,[4,2,3],false),(3689348813882916864,7,[4,0,3,2],false),(1085102592318504960,4,[4,1,0,3],false),(281470681743360,6,[1,2,0,3],false),(56294136361779,5,[2,0,5,3],false),(3472328296227680304,5,[0,5,3,4],false),(187647121205930,7,[1,3,2,5],false),(12297829379609722880,4,[2,1,4,3],true),(11574427654092267680,5,[3,1,5,4],false),(14355442858917939,4,[0,5,4,2],false),(225176545447116,4,[0,2,3],false),(71777214294589695,6,[1,5,0,4,2],false),(3674993371882992384,4,[2,0,5,4],true),(2459565876494606882,7,[4,3,5,2],false),(3689348814741910323,8,[4,0,5,3,2],false),(281470681808895,8,[1,0,2,5,3],false),(18374687579166474495,8,[1,5,0,3,2],false),(13889313184910721216,4,[0,3,4],false),(12249977906276641280,4,[2,5,4,1],true),(12297829382473034410,9,[1,3,4,5,2],false),(1095216660735,4,[1,2,5,0],false),(16557098929935,4,[1,0,5,3],false),(17298308644996116495,7,[0,1,4,5,2],false),(4042322160,5,[0,1,3,4],false),(18446744069414584320,9,[1,4,0,3,2],false),(65535,5,[0,1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(1,4,1)]),(1,[(1,0,1),(0,4,2)]),(2,[]),(3,[(0,2,3),(1,4,0)]),(0,[(3,1,2),(3,4,3)]),(4,[]),(5,[(2,1,3),(1,0,1)]),(3,[]),(6,[(0,1,2),(0,0,3)]),(5,[(0,1,3)]),(7,[(1,2,3)]),(8,[(0,1,2),(1,0,3)]),(9,[(1,1,2)]),(10,[(1,0,3),(1,1,2)]),(0,[(0,2,3)]),(3,[(0,2,3),(3,4,0)]),(1,[(1,0,1)]),(0,[(3,2,3)]),(5,[(2,0,1),(0,1,3)]),(0,[(2,2,3)]),(0,[]),(11,[(0,0,1)]),(3,[(0,2,3)]),(5,[(0,1,3),(1,4,0)]),(8,[(0,1,2),(1,1,2)]),(12,[]),(13,[(1,0,1),(0,5,2)]),(14,[(0,1,2)]),(15,[(3,1,3),(0,1,3)]),(15,[(0,1,3),(1,4,0)]),(15,[(3,0,1),(3,4,3)]),(3,[(3,0,2),(3,4,3)]),(16,[(3,0,3),(0,5,4)]),(13,[(3,0,1)]),(16,[]),(6,[(0,0,3)]),(17,[(3,0,3),(0,2,4)]),(17,[]),(8,[(2,0,2),(0,1,2)]),(7,[]),(1,[]),(15,[(2,0,3),(0,1,3)]),(17,[(3,0,3)]),(18,[(3,0,1),(2,3,4)]),(18,[(3,0,1),(1,3,4)]),(19,[]),(11,[]),(14,[]),(0,[(1,2,3)]),(3,[(3,2,3)]),(3,[(1,0,2),(0,4,3)]),(20,[]),(7,[(0,0,1),(1,2,3)]),(17,[(0,2,4)]),(16,[(0,3,4),(1,0,3)]),(0,[(1,1,2)]),(13,[]),(15,[(1,0,1),(0,1,3)]),(1,[(3,0,1)]),(0,[(3,1,2)]),(15,[(3,1,3),(1,4,0)]),(21,[]),(18,[(3,0,1)]),(15,[(1,0,1),(3,4,3)]),(15,[(1,0,1),(3,1,3)]),(15,[(3,0,1),(3,1,3)]),(17,[(3,0,3),(2,2,4)]),(22,[]),(15,[(1,0,1),(0,4,3)]),(16,[(0,3,4)]),(18,[(2,0,4)]),(17,[(3,0,2),(2,5,4)]),(15,[(1,1,3),(2,4,0)]),(15,[(1,0,3),(1,0,1)]),(7,[(3,2,3)]),(15,[(1,0,3),(2,4,1)]),(23,[]),(17,[(1,0,4)]),(15,[(0,1,3),(1,1,3)]),(24,[(3,1,3)]),(16,[(3,0,3)]),(15,[(3,1,3),(2,1,3)]),(15,[(3,0,1),(0,4,3)]),(17,[(1,0,4),(0,5,2)]),(0,[(1,1,3)]),(15,[(1,0,3),(0,4,1)]),(3,[(3,0,2),(1,0,2)]),(0,[(1,2,3),(2,4,1)]),(18,[(2,0,3)]),(24,[(1,1,2)]),(16,[(0,3,4),(0,0,4)]),(15,[(0,0,3),(0,1,3)]),(6,[]),(3,[(1,2,3),(2,4,0)]),(15,[(0,0,3),(2,1,3)]),(3,[(2,2,3)]),(3,[(2,0,2)]),(15,[(0,0,3),(1,4,1)]),(15,[(2,0,3),(1,4,1)]),(21,[(0,1,4),(3,0,3)]),(21,[(3,0,3),(3,1,4)]),(15,[(0,0,1),(3,4,3)]),(15,[(2,0,1),(3,4,3)]),(3,[(3,2,3),(0,2,3)]),(21,[(3,0,3)]),(8,[(0,1,2),(3,0,3)]),(3,[(0,2,3),(1,2,3)]),(3,[(3,2,3),(1,4,0)]),(3,[(1,0,2),(3,4,3)]),(3,[(3,2,3),(1,0,2)]),(3,[(3,0,2),(3,2,3)]),(15,[(2,1,3),(1,4,0)]),(3,[(2,2,3),(1,4,0)]),(3,[(1,0,3),(1,0,2)]),(3,[(1,0,3),(2,4,2)]),(15,[(3,0,3),(1,4,1)]),(3,[(3,0,3),(1,4,2)]),(15,[(3,0,3),(3,4,1)]),(3,[(3,0,3),(3,4,2)]),(15,[(0,1,3)]),(17,[(0,2,4),(1,5,0)]),(8,[(0,1,2),(1,4,0)]),(8,[(3,1,2),(0,1,2)]),(8,[(0,1,2)]),(10,[(1,0,3)]),(24,[(1,2,4)]),(18,[(3,3,4)]),(17,[(2,2,4)]),(8,[(1,1,2)]),(15,[(3,1,3)]),(8,[(3,1,2)]),(8,[(2,1,2),(3,1,2)]),(25,[]),(8,[(2,1,2),(3,4,3)]),(8,[(1,0,1),(2,4,2)]),(21,[(0,1,4),(1,0,4)]),(26,[(0,3,4),(1,0,4)]),(17,[(1,0,2)]),(21,[(1,0,4),(3,1,4)]),(26,[(3,3,4),(1,0,4)]),(21,[(1,0,4),(0,5,1)]),(18,[]),(21,[(1,0,4),(2,5,1)]),(21,[(1,0,4),(2,5,2)]),(3,[(3,0,3)]),(26,[(1,0,4),(2,5,1)]),(3,[(1,0,2)]),(21,[(1,1,2),(1,0,4)]),(26,[(1,0,4),(1,1,3)]),(18,[(1,0,4)]),(21,[(1,0,4),(2,1,2)]),(3,[(3,0,2)]),(26,[(3,1,3),(1,0,4)]),(21,[(3,0,4),(1,5,1)]),(3,[(1,2,3)]),(17,[(3,0,2),(1,5,4)]),(21,[(3,0,4),(3,5,1)]),(21,[(3,0,4),(1,5,2)]),(17,[(3,0,2)]),(3,[(1,0,3)]),(21,[(3,0,4),(0,1,4)]),(21,[(3,0,4),(3,1,4)]),(21,[(3,2,4),(3,0,4)]),(21,[(1,1,2),(3,0,4)]),(18,[(3,0,4)]),(21,[(3,0,4),(2,1,2)]),(21,[(1,0,1),(0,1,4)]),(21,[(1,0,1),(1,1,4)]),(21,[(1,0,1),(3,1,4)]),(24,[]),(21,[(1,0,1),(2,1,4)]),(21,[(3,0,3),(2,1,4)]),(21,[(1,0,1),(0,5,4)]),(21,[(1,0,1),(2,5,4)]),(21,[(1,0,1),(1,2,4)]),(21,[(1,0,1),(3,2,4)]),(0,[(3,1,3)]),(21,[(1,0,1),(1,1,2)]),(21,[(1,0,1),(2,1,2)]),(16,[(0,0,3)]),(21,[(1,0,1),(2,5,2)]),(21,[(3,0,1),(1,5,4)]),(21,[(3,0,1),(3,5,4)]),(21,[(3,0,1),(1,5,2)]),(17,[(3,0,4)]),(21,[(3,0,1),(1,1,4)]),(21,[(3,0,1),(3,1,4)]),(21,[(1,2,4),(3,0,1)]),(21,[(3,0,1),(3,2,4)]),(16,[(2,0,3)]),(21,[(1,0,2),(0,1,4)]),(26,[(0,3,4),(1,0,1)]),(21,[(1,0,2),(1,1,4)]),(21,[(1,0,2),(3,1,4)]),(26,[(3,3,4),(1,0,1)]),(21,[(1,0,2),(2,1,4)]),(21,[(1,0,2),(0,5,4)]),(21,[(1,0,2),(2,5,4)]),(26,[(1,0,1),(2,5,4)]),(21,[(1,0,2),(0,5,1)]),(21,[(1,0,2),(2,5,1)]),(21,[(1,1,4),(3,0,3)]),(21,[(1,2,4),(3,0,3)]),(21,[(3,0,3),(3,2,4)]),(21,[(1,1,2),(3,0,3)]),(21,[(3,0,3),(2,1,2)]),(21,[(3,1,4),(0,1,4)]),(26,[(3,3,4),(0,3,4)]),(21,[(2,1,4),(0,1,4)]),(21,[(0,1,4),(1,5,2)]),(26,[(0,3,4),(1,5,1)]),(27,[]),(21,[(0,1,4),(1,1,4)]),(26,[(0,3,4),(1,3,4)]),(26,[(0,3,4),(1,1,3)]),(26,[(3,1,3),(0,3,4)]),(21,[(3,1,4),(1,1,4)]),(21,[(2,1,4),(1,1,4)]),(26,[(3,1,3),(1,3,4)]),(21,[(1,1,2),(1,5,4)]),(21,[(1,1,4),(2,5,2)]),(26,[(1,3,4),(2,5,1)]),(17,[(2,2,4),(1,5,0)]),(21,[(3,1,4),(1,5,2)]),(26,[(3,3,4),(1,5,1)]),(26,[(1,1,3),(3,5,4)]),(26,[(1,1,3),(3,3,4)]),(26,[(3,1,3),(3,3,4)]),(21,[(2,1,4),(1,5,2)]),(26,[(2,3,4),(1,5,1)]),(21,[(2,1,4),(3,5,3)]),(21,[(1,1,2),(2,1,4)]),(26,[(2,3,4),(1,1,3)]),(21,[(3,2,4),(1,2,4)]),(21,[(1,2,4),(1,1,2)]),(26,[(1,1,4),(1,1,3)]),(26,[(1,1,4),(0,5,3)]),(26,[(1,1,4),(2,5,3)]),(15,[(3,0,3)]),(26,[(3,1,4),(1,5,3)]),(21,[(3,2,4),(3,5,1)]),(26,[(3,1,4),(3,5,3)]),(15,[(1,0,1)]),(26,[(1,1,3),(0,5,4)]),(3,[(1,0,2),(1,4,3)]),(21,[(1,1,2),(2,5,4)]),(3,[(1,0,2),(2,4,3)]),(26,[(3,1,3),(3,5,4)]),(21,[(1,0,4)]),(26,[(1,0,4)]),(21,[(3,0,4)]),(21,[(1,0,1)]),(21,[(3,0,1)]),(21,[(1,0,2)]),(26,[(1,0,1)]),(21,[(0,1,4)]),(26,[(0,3,4)]),(21,[(3,1,4)]),(21,[(2,1,4)]),(21,[(1,1,4)]),(26,[(1,3,4)]),(26,[(3,3,4)]),(26,[(2,3,4)]),(21,[(1,2,4)]),(26,[(1,1,4)]),(21,[(3,2,4)]),(26,[(3,1,4)]),(21,[(1,1,2)]),(26,[(1,1,3)]),(21,[(2,1,2)]),(26,[(3,1,3)]),(26,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,9,10,13,14,21,22,23,29,30,33,37,39,40,41,42,44,46,52,53,54,55,60,62],[1,2,3,5,6,11,15,17,18,19,25,26,31,32,34,35,36,38,43,45,48,49,50,56,57,58,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,512,1024,8192,16384,2097152,4194304,8388608,536870912,1073741824,8589934592,137438953472,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,70368744177664,4503599627370496,9007199254740992,18014398509481984,36028797018963968,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [2,4,8,32,64,2048,32768,131072,262144,524288,33554432,67108864,2147483648,4294967296,17179869184,34359738368,68719476736,274877906944,8796093022208,35184372088832,281474976710656,562949953421312,1125899906842624,72057594037927936,144115188075855872,288230376151711744,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 272 272 268435455 24 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[39,47,20,33,40,34,37,7,5,56,3,10,58,69,29,42],[76,105,36,9,61,62,22,66,55,67,53,123,130,100,99,0],[127,30,144,80,59,28,49,103,124,169,15,104,78,14,60,65],[132,46,77,92,141,106,146,154,209,95,63,17,50,128,171,73],[72,31,108,117,204,75,111,115,159,64,212,19,79,84,110,205],[277,44,201,203,210,223,257,267,272,48,74,176,202,255,259,196],[258,18,24,93,107,151,219,245,251,278,158,230,265,269,275,276],[280,131,137,206,234,248,250,252,263,273,274,281,283,25,288,290],[109,113,324,184,216,253,1,282,27,289,293,296,54,68,112,114],[120,323,340,341,2,284,294,116,118,122,126,133,164,200,220,21],[285,301,302,304,306,317,321,325,149,197,360,405,231,235,261,268],[279,23,26,41,286,287,45,291,292,295,297,298,303,308,140,142],[172,175,180,199,349,380,214,224,228,240,256,260,271,4,11,35],[299,300,305,83,307,311,315,318,319,320,135,138,147,163,174,189],[339,344,350,351,352,356,359,385,213,217,266,32,71,309,310,312],[314,316,150,153,165,167,168,170,182,183,328,331,332,334,335,342],[343,347,348,353,354,355,357,358,361,362,363]]
def stop_d_2 : List (List Nat) := [[w298,w310,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w312,w3,w14,w313],[w312,w238,w14,w314],[w298,w311,w36,w315],[w298,w310,w312,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 2 [13761823]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w316,w312,w3,w14,w301],[w317,w312,w3,w14,w301],[w316,w312,w238,w14,w56],[w318,w312,w3,w14,w301],[w298,w312,w36,w14,w301],[w298,w312,w14,w301],[w312,w36,w14,w319,w56],[w298,w312,w36,w320,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 4 [12435220331807]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w298,w311,w312,w36,w56],[w298,w312,w36,w14,w315],[w312,w3,w14,w321,w322],[w323,w312,w3,w14,w322],[w324,w312,w3,w14,w301],[w152,w312,w3,w325,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 7 [11763389004097255775,10]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 14 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w312,w3,w6,w14,w301],[w317,w0,w3,w14,w301,w326],[w312,w238,w6,w14,w56],[w37,w312,w36,w14,w56,w84],[w312,w36,w3,w14,w84,w301],[w318,w0,w3,w14,w301,w326],[w298,w0,w36,w14,w301,w326],[w312,w3,w14,w84,w301]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 35 [18320612449677790495,62815041841438707,4897861680748355446,1005643705617694475,5527311768763817920,175797535]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w298,w0,w14,w301,w326],[w318,w312,w36,w3,w14,w56],[w0,w36,w14,w319,w56,w326],[w298,w312,w36,w14,w56],[w37,w312,w3,w14,w327,w56],[w312,w3,w328,w162,w14,w56],[w312,w36,w3,w162,w320,w56],[w312,w3,w162,w14,w56,w301]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 38 [5499445781316176651,1008296126827387468,9193528404571328257,142795099549422581,16077396524692337727,8044677067892008960,1956]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w312,w3,w162,w14,w301],[w312,w36,w3,w162,w56,w90],[w37,w4,w329,w3,w14,w301],[w312,w8,w36,w3,w301,w90],[w312,w36,w3,w14,w301,w322],[w312,w3,w14,w56,w301,w322],[w312,w3,w14,w301,w322],[w4,w0,w330,w14,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 24 [13040373378142487663,8390033431986435711,13038172479067323471,20579688268]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w332,w4,w329,w3,w14,w301],[w152,w333,w312,w36,w3,w14],[w152,w312,w8,w3,w328,w14],[w334,w152,w312,w8,w3,w14],[w152,w312,w8,w36,w3,w320],[w312,w55,w3,w14,w56,w305],[w312,w335,w55,w3,w14,w56],[w37,w311,w312,w55,w3,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 16 [14001687002184918831,17810979478056150271,175316]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w135,w37,w312,w55,w3,w56],[w312,w3,w14,w56,w305,w336],[w312,w8,w236,w14,w108,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 14) (nx := stop_x_4) (decHints stop_P 2 [32079]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 35 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w230,w0,w8,w3,w14,w301,w331],[w0,w3,w6,w14,w301,w326],[w158,w0,w8,w3,w14,w301,w331],[w317,w0,w8,w3,w14,w301,w331],[w0,w238,w6,w14,w56,w326],[w0,w8,w3,w14,w337,w90,w331],[w37,w0,w36,w14,w56,w84,w326],[w0,w36,w3,w14,w84,w301,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 35 [4542793562414179256,17579254750118148782,11484449594280537196,11480626485033700850,16355021194300175348]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w318,w0,w8,w3,w14,w301,w331],[w298,w0,w8,w36,w14,w301,w331],[w0,w3,w14,w84,w301,w326],[w298,w0,w8,w14,w301,w331],[w318,w0,w36,w3,w14,w56,w326],[w0,w8,w36,w14,w319,w56,w331],[w298,w0,w36,w14,w56,w326],[w37,w0,w3,w14,w327,w56,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 64 [4315280907753098107,5479485795529652782,14178141635956331839,12733153117300985332,343680693681057952,15082323217520528463,3410340028380873426,11485012682230031094,679716]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w37,w338,w0,w8,w3,w14,w301],[w338,w0,w8,w36,w3,w301,w90],[w231,w338,w0,w8,w3,w14,w301],[w338,w0,w8,w236,w3,w14,w301],[w332,w338,w0,w8,w3,w14,w301],[w231,w338,w0,w8,w3,w14,w305],[w338,w0,w8,w236,w14,w108,w90],[w312,w36,w3,w162,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 39 [9611232880959217483,17978138020327847279,17906346786255767671,13524959938916601767,18324943417622888331,119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w3,w162,w14,w56,w301,w326],[w0,w3,w162,w14,w301,w326],[w0,w36,w3,w162,w56,w90,w326],[w339,w0,w8,w3,w14,w301,w331],[w37,w4,w0,w3,w14,w301,w331],[w37,w5,w0,w3,w14,w301,w331],[w37,w329,w0,w8,w3,w14,w301],[w0,w8,w36,w3,w301,w90,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 18 [3817379282232912511,17604365293912913386,283085767]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w36,w3,w14,w301,w322,w326],[w0,w3,w14,w56,w301,w322,w326],[w0,w3,w14,w301,w322,w326],[w0,w8,w330,w14,w301,w331],[w7,w0,w8,w236,w14,w301,w331],[w340,w0,w8,w3,w14,w301,w331],[w332,w4,w0,w3,w14,w301,w331],[w332,w5,w0,w3,w14,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 31 [18397172545253539199,14603871369888623970,16713960288411496628,429864536720821324,1839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w332,w329,w0,w8,w3,w14,w301],[w152,w312,w8,w36,w3,w14],[w341,w0,w8,w3,w56,w90,w331],[w0,w55,w3,w14,w56,w305,w326],[w37,w312,w55,w3,w14,w56],[w135,w37,w0,w55,w3,w56,w326],[w0,w3,w14,w56,w305,w336,w326],[w0,w8,w330,w14,w108,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 71 [10055317709912405807,7635952057942245372,9362915797297514367,17764580640234703100,14612315501276504422,2663992398718732410,12446850946376465743,18253010092831338511,83912822386566]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w0,w8,w236,w14,w108,w90,w326],[w131,w0,w8,w330,w14,w56,w331],[w0,w8,w330,w14,w337,w90,w331],[w342,w0,w8,w14,w56,w331],[w0,w8,w3,w343,w14,w56,w90],[w131,w312,w8,w3,w14,w56,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 35) (nx := stop_x_5) (decHints stop_P 19 [3678861779906009455,13040374477383995662,59949012908637519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 54 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w37,w0,w8,w36,w6,w14,w56,w331],[w230,w0,w8,w36,w3,w14,w56,w331],[w0,w8,w36,w3,w6,w14,w301,w331],[w0,w8,w3,w6,w14,w301,w331],[w158,w0,w8,w36,w3,w14,w56,w331],[w37,w0,w8,w3,w344,w14,w56,w331],[w0,w8,w3,w28,w56,w90,w331],[w158,w0,w8,w3,w14,w56,w345,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 73 [14780678539271427205,12253063897191168943,13813652697198276159,5710286502890255344,10596400217634078800,1710732006363553755,1239364126946364171,638998]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w8,w3,w14,w56,w345,w331],[w346,w0,w8,w3,w14,w56,w331],[w158,w0,w8,w3,w56,w90,w331],[w135,w158,w0,w8,w3,w14,w56,w331],[w135,w158,w0,w8,w3,w56,w331],[w0,w8,w3,w237,w14,w56,w331],[w0,w8,w238,w6,w14,w56,w331],[w0,w8,w3,w239,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 188 [4439594021580282941,1166620614662563109,11212576000134111329,11245795812041627133,1202655786808977265,1612295680657399311,11240996812293729807,5553219962008179121,14184590348627725133,12853163298833627593,15842296955336195513,13129790274663683451,5099574403637126714,4674574150486331244,11271490577335857990,2676664973419912044,11269695552233381020,2585185]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w135,w0,w8,w3,w14,w34,w56,w331],[w347,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w348,w90,w331],[w349,w0,w8,w3,w14,w56,w331],[w11,w0,w8,w3,w14,w301,w331],[w11,w0,w8,w238,w14,w56,w331],[w0,w8,w3,w14,w35,w56,w301,w331],[w0,w8,w3,w14,w35,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 168 [23942534020526527,177645920737832965,1142519098614277391,13142595201562001652,12733068062581534896,1558520047007218362,7000282857189232640,2013390571240957809,14072635282214821435,12266463081524412596,7802141978208807435,1108158578919955125,16628028061892339398,4298124039900416688,5479660989549095486,138110803607529995]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w8,w36,w3,w35,w56,w90,w331],[w0,w8,w51,w14,w154,w56,w331],[w295,w0,w8,w3,w14,w154,w56,w331],[w302,w0,w8,w3,w14,w35,w56,w331],[w0,w8,w3,w14,w35,w56,w305,w331],[w37,w207,w0,w8,w14,w56,w331],[w135,w37,w0,w8,w3,w35,w56,w331],[w295,w37,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 56 [3683382515095793021,13785672415447875871,13860691086119020737,16068846982418792712,10095757241664725328,25963696]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w8,w3,w14,w35,w56,w125,w331],[w0,w8,w3,w14,w56,w337,w331],[w350,w0,w8,w3,w14,w56,w331],[w0,w8,w51,w3,w14,w56,w90,w331],[w0,w8,w3,w14,w35,w108,w90,w331],[w0,w8,w3,w14,w243,w56,w331],[w0,w8,w236,w3,w14,w35,w56,w331],[w295,w0,w8,w3,w14,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 151 [2178517414993161643,12275223421542677403,6584652273806760842,9977628772292474143,14435069600685071259,16072206288830027062,6593480445928534608,9939755888017743739,17993483732610936072,384228676773565709,6004149007560671285,7001733418013055853,2406748584504150176,7281755111022074294,286709217]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w8,w238,w3,w14,w35,w56,w331],[w295,w0,w8,w3,w351,w14,w56,w331],[w295,w0,w8,w352,w3,w14,w56,w331],[w0,w8,w352,w3,w14,w56,w331],[w0,w8,w3,w14,w56,w353,w331],[w354,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w227,w108,w331],[w0,w8,w355,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 160 [9018676783578890248,11199496859614543949,470745372795674220,4432033684452877920,2676612888348433166,3899860226388016445,18274370416596291632,1428011707773571349,1084816728136684151,3918660260438520036,2733982989694319283,17464719629651147192,1229747745286595856,2741349371816928811,12707477656183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w302,w31,w0,w8,w3,w14,w56,w331],[w31,w0,w8,w3,w14,w56,w305,w331],[w0,w8,w248,w3,w14,w56,w331],[w31,w0,w8,w3,w14,w108,w90,w331],[w37,w0,w8,w36,w14,w56,w84,w331],[w0,w8,w36,w3,w14,w84,w301,w331],[w0,w8,w3,w14,w84,w301,w331],[w318,w0,w8,w36,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 111 [3486093222668755219,11599506891458875136,3127220001037113871,17434128044210409477,3854884117053829459,16409475492625071930,14241925166126123685,13024608896306969252,6363831691178734784,3466218234739795371,18182151410512833979]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w8,w36,w14,w154,w56,w84,w331],[w0,w8,w36,w297,w14,w56,w331],[w298,w0,w8,w36,w14,w56,w331],[w254,w0,w8,w36,w3,w14,w56,w331],[w302,w0,w8,w3,w14,w84,w331],[w37,w0,w8,w3,w14,w327,w56,w331],[w26,w0,w8,w297,w14,w56,w331],[w254,w26,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 130 [5827381526287743871,15574154339866870490,9378893249320723074,16146934084893259793,38266133522412241,1509837211977642704,15830170417605386820,123069691785973234,17293873494267068501,16192683866009400589,12101816478995771667,324507594094087664,16505112225349902878,17302808882387423488,132621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w8,w3,w14,w356,w56,w331],[w0,w8,w3,w14,w357,w56,w331],[w358,w0,w8,w3,w14,w56,w331],[w0,w8,w359,w3,w14,w56,w331],[w37,w338,w0,w8,w36,w3,w14,w56],[w37,w338,w0,w8,w36,w14,w56],[w338,w0,w8,w36,w3,w14,w56,w301],[w338,w0,w8,w36,w3,w14,w301]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 201 [2277442286191108593,1231753280331582974,8244051740546105874,6980339788767358999,10711373820139954,3170881583359984901,13265197021689811680,3689892532416543161,1120595254475895488,6623531919420686576,15687832865494718681,1241886484405007746,1236082407297195875,14034074828080700251,16361204491353862227,4013803432622371601,12948758927741987387,13236980032284042035,267616727220]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w338,w0,w8,w3,w14,w56,w301],[w338,w0,w8,w3,w14,w301],[w152,w338,w0,w8,w36,w3,w14],[w338,w0,w8,w36,w14,w154,w56],[w231,w338,w0,w8,w36,w3,w14,w56],[w338,w0,w8,w36,w3,w14,w56,w90],[w338,w0,w8,w36,w3,w56,w90],[w135,w338,w0,w8,w36,w3,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 196 [12080808945564428859,4255122623395756859,827437086715575053,4229807027384726607,10278263504057447339,12906819156408154787,11793293455822369715,9154630514939835166,12336740068338907069,18229507757679489915,18229501928142190259,2097889347623963443,3539551349716615341,12992658102125539379,13310026628952537780,5439192714573899448,5418675305124141899,13166189067320898739,13597329582699624630,308020]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w135,w338,w0,w8,w3,w14,w154,w56],[w302,w338,w0,w8,w3,w14,w56],[w37,w338,w0,w8,w3,w14,w56,w305],[w338,w0,w8,w3,w14,w56,w305],[w332,w338,w0,w8,w3,w14,w56],[w231,w37,w338,w0,w8,w3,w14,w56],[w37,w338,w0,w8,w3,w56,w90],[w135,w37,w338,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 141 [5832644696091692235,5417913158781832461,3409494362697699659,5832642068587944712,15902233036330177504,1026102125095220179,13785460344800230669,337852856084935866,1251948816713085201,8142472790265658133,12775362702965734673,1492857381175686385,1144183362236495025,4697929970439422,320543921]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w135,w37,w338,w0,w8,w3,w56],[w338,w0,w8,w3,w14,w56,w125],[w26,w338,w0,w8,w3,w14,w56,w90],[w338,w0,w8,w3,w14,w108,w90],[w338,w0,w8,w3,w127,w14,w56],[w250,w338,w0,w8,w3,w14,w56],[w360,w231,w338,w0,w8,w3,w14,w56],[w338,w0,w8,w3,w14,w202,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 192 [5418759770049878811,12749942140500266315,12749816377699072783,12889390441737162011,17524829185568164612,1099150658516015984,12731926899837330676,12901418433588278448,840953820430928688,3940775512342181555,3191710959337827085,12914840160661876811,17352599331591662388,16971284840711584,5042359916769168203,4971043574415757056,8222552302138897951,1516887186836877681,17531111133180663061,12683462695129653233,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w332,w231,w338,w0,w8,w3,w14,w56],[w338,w0,w8,w3,w203,w14,w56],[w338,w0,w8,w236,w3,w14,w56,w90],[w338,w0,w8,w236,w3,w14,w56],[w131,w338,w0,w8,w3,w14,w56,w90],[w338,w0,w8,w238,w3,w14,w56],[w0,w36,w3,w162,w14,w56,w326],[w0,w8,w3,w162,w14,w56,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 185 [1117157353573382067,1117164455404230136,338704904158645560,12343012303277077323,1276191072043972531,17370228124084300651,7740295137998039824,5419154935778452773,797501601659665535,3798703537623338619,7809513087362445691,940808535867880050,7812660296244006252,5412399540378553139,7871049647770028851,13527660974037851949,9152995046426618760,12876331960697878671,10357077845649943810,8893949215078790864,416299]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w8,w3,w162,w14,w301,w331],[w152,w0,w8,w3,w162,w14,w331],[w0,w8,w36,w3,w162,w56,w90,w331],[w37,w0,w8,w3,w14,w301,w331],[w37,w0,w8,w36,w56,w90,w331],[w0,w8,w36,w3,w301,w90,w331],[w0,w8,w36,w3,w14,w301,w322,w331],[w0,w8,w36,w3,w154,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 167 [11874336579602604986,12266296463120332794,6876927247393925050,18430242588526115941,17778365108904105741,18229478621800339213,14970978896100442703,6192607802470169663,3721315565486453688,14602018783660542731,3697323863616481780,1707158223171291915,3551529283063058689,16497124200537964739,13236277510732756409,4563826954320687280,13320764367955840901,2294317862716412080,24439370175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w0,w8,w3,w14,w56,w301,w322,w331],[w0,w8,w3,w14,w301,w108,w331],[w231,w0,w8,w3,w14,w301,w331],[w0,w8,w3,w14,w301,w322,w331],[w361,w0,w8,w3,w14,w301,w331],[w0,w8,w3,w14,w154,w301,w331],[w0,w8,w236,w3,w14,w301,w331],[w332,w0,w8,w3,w14,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 226 [13673127949622550314,13405999815061451701,807939731378647520,12950113554552030643,4907577481194392131,5520194231628673464,7420600645127816362,12271364274951273083,5515406990732207306,14057129445433588127,5484886536481726260,16878007833762772170,15855800606211040180,12523881302484438473,13741383011211983371,17721869825070533520,14103035478985559211,9568544642942403504,12946629813170307727,18089709235408783287,5497948187328743352,14602007757013187466,10196017941298756596,15403787]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w152,w0,w8,w36,w3,w14,w326],[w0,w8,w36,w3,w14,w108,w90,w331],[w0,w8,w36,w3,w108,w90,w331],[w0,w8,w36,w3,w56,w90,w362,w331],[w0,w8,w236,w14,w154,w56,w331],[w302,w0,w8,w3,w14,w90,w331],[w0,w8,w55,w3,w14,w56,w305,w331],[w37,w0,w55,w3,w14,w56,w326]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 163 [9484576548387958411,3593744108758889375,17276458599631599801,13771992235269946497,2259947162331902440,12749063538928203199,17435053419021054128,13798247556959664923,3393233014970205621,13740783674295677687,28740229912596752,17375152486197696950,1229483884187619104,5909034556338950367,36398273185754134,2003201064193604081,14683634449666404367,17370385670018756619,166]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w135,w37,w0,w8,w55,w3,w56,w331],[w37,w0,w8,w3,w305,w90,w331],[w0,w8,w3,w14,w56,w305,w336,w331],[w231,w0,w8,w3,w14,w305,w331],[w0,w8,w3,w14,w305,w90,w331],[w332,w0,w8,w3,w14,w108,w331],[w37,w0,w8,w3,w14,w108,w90,w331],[w37,w0,w8,w3,w108,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 108 [1594216087138605679,4403975836685885889,1950370675731581426,17652000446719243873,1279516095624820328,17396479645165426097,12734035266561777505,10218035037634884081,13333898115785891339,13144512756834483653,13092163892349562304,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w37,w131,w0,w8,w14,w56,w331],[w37,w0,w8,w236,w56,w90,w331],[w37,w131,w0,w8,w56,w90,w331],[w0,w8,w3,w363,w14,w56,w90],[w0,w8,w3,w14,w108,w90,w362,w331],[w89,w0,w8,w3,w14,w108,w90,w331],[w0,w8,w236,w3,w14,w108,w90,w331],[w0,w8,w236,w3,w14,w108,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 128 [216226941121065217,17384176465953046272,16999699974125314533,12682442485827496724,4688500370689835184,12713539083194533617,2315091946055859662,15842257346929298244,3678907845894287058,5479563483409333663,863296422646498827,6969332567606606044,2172325929421702]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w0,w8,w236,w14,w108,w90,w331],[w332,w0,w8,w3,w14,w108,w90,w331],[w131,w0,w8,w14,w108,w90,w331],[w0,w8,w3,w127,w14,w108,w90,w331],[w0,w8,w3,w127,w108,w90,w331],[w250,w0,w8,w3,w14,w108,w90,w331],[w250,w0,w8,w3,w108,w90,w331],[w0,w8,w3,w14,w301,w108,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 100 [11461112305378069516,795831925628188158,12808159255512964091,13812740583543278474,17429125093346099424,12923983062626933745,13236607830326623680,13123315525649219511,15878385015555056442,1070743344312421131,13185144819717709323,15775087040966847]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w231,w0,w8,w3,w14,w364,w56,w331],[w231,w0,w8,w3,w365,w14,w56,w331],[w0,w8,w236,w3,w14,w56,w362,w331],[w131,w0,w8,w3,w14,w56,w362,w331],[w0,w8,w330,w3,w14,w56,w90,w331],[w0,w8,w330,w14,w56,w90,w331],[w366,w0,w8,w14,w56,w90,w331],[w0,w8,w236,w14,w56,w367,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 119 [17315358909870182424,12733631563331212304,11463262290550529815,18280593508963158525,1224330795093979429,1119692347107816417,2421843778143187217,12988398964956011953,1621541153597807389,2166249459862584769,3391732865174724891,16942004340773712631,22064957352715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w0,w8,w236,w3,w288,w14,w56,w331],[w332,w131,w0,w8,w14,w56,w331],[w0,w8,w3,w368,w14,w56,w90],[w131,w0,w8,w3,w14,w56,w90,w326],[w0,w8,w238,w3,w289,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 54) (nx := stop_x_6) (decHints stop_P 85 [1229751827383132431,4702058179325945332,13668546988116013380,503785990522603261,795804663941946347,13032060192942654468,831792339333791409,797637374515055371,3763876293648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 165 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w8,w36,w3,w6,w14,w56,w331],[w37,w0,w8,w3,w6,w14,w56,w331],[w0,w8,w3,w28,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 202 [17563932151714389803,5959876364105432313,9286346750064336427,846927353399653048,4547303238704296368,15127594115014294455,16983145092715840176,22710667065357377,12682895991610528245,12394098599647097921,5623800418292383919,3693388599713724,14703056792997398788,12683138391020319808,3715250862716849971,12938625414363067291,16336013986090396595,3212521445930183504,13475900398346876203,13135508752590439198,16355169199200104683,99333267]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w158,w0,w8,w3,w14,w56,w331],[w156,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w6,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 302 [17622475032572479729,361063470040436808,4564387295947146229,2867804235766976277,13836341196838714370,14163728790180350202,2390860322610790954,17495361727657804304,918769784307384387,14754384324895461140,2015376175623094812,2457646264879943579,12341581860615337218,12835259220136772635,288831242111775345,9286353160272593136,16292743603365331199,144680337182566337,112835328345223202,2306318005488861730,2171217978525331488,13164496544086471195,12948323071841466045,12849421668660878301,4904943204053155261,12818082208510380811,15809675228578860829,12683528373499424747,17417460296050268941,177660667418778582]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w135,w0,w8,w3,w6,w14,w56,w331],[w0,w8,w3,w14,w34,w56,w331],[w0,w8,w30,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 243 [4923038556969221487,14607921923768119296,1992836020860629001,17998849727910473499,11275878493568396155,14468316046754892335,10636451317939768825,4583648085125602460,18261845373180681319,1264371164862487411,13806629124251054109,15767615548806656472,143557735773766108,1986332637736009733,17293928237407998799,15911225210361110756,698061249871403738,11173204041276362975,16334833547631197875,229124273180192465,216264514058846976,3891173645227852624,3593927615783071744,811655289714144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w8,w3,w14,w56,w348,w331],[w11,w0,w8,w36,w3,w14,w56,w331],[w37,w11,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 222 [17586513723837653472,1149249201336473869,3003901617403649796,16163419461530750750,3405249497538777119,3317199296401458431,8079490854829304959,5900471992024825968,3988283900560683,3107126436095340672,17559711827754000607,13054618666211674637,580448874975134386,13776309557713929216,2311953753391740795,4268148775988823376,3136000685193142495,3183062484869559296,580031966338912992,18068470352174694588,576467013841197581,1532692480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w231,w11,w0,w8,w3,w14,w56,w331],[w11,w0,w8,w3,w14,w56,w90,w331],[w135,w11,w0,w8,w3,w14,w56,w331],[w0,w8,w36,w3,w14,w35,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 279 [4289122657348493436,5189366129664676923,9430655302479511624,12717151631259492480,559186184091070472,7740521177679922206,13155328633071317679,15791415511311446768,13311990596975591682,12626701558071680440,15977594842022523826,12733283347995972187,14142453971153879168,103489483926804216,17560574462927831088,1652821161900385691,14012719005685839096,17514090605149861561,10060032006213049396,11284887892667440267,16774159051822516783,15183027362540664240,14326200788188085138,16336010896198582995,11037760916550789937,8627627489564818271,17488234367556849851,138406209414215941]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w8,w3,w14,w35,w154,w56,w331],[w37,w0,w8,w3,w14,w35,w56,w331],[w26,w0,w8,w3,w14,w35,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 193 [48398101416750064,5787408095875088187,17866061201050566736,94663554452428512,9014748282811781554,17560574017764612592,757928871138747,1630045028322639957,13811604080443224445,16213253103224099531,463606951508971523,14752685785718681360,22524371603751372,563098319495824048,3528250071023908720,3675798062127709375,13173063111923543555,126673]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w8,w51,w3,w14,w56,w331],[w207,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w35,w56,w108,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 208 [17992924564252925483,10320843562475163480,13082740705558328245,5828420064574647219,5959320802272017963,10878578996149224747,13527607921418679899,578887928190566146,6588091110443956383,1004473182813445819,13857668276347228378,8103979065595397635,12751611255028982272,1966682273885298911,28974810917687778,2427970280864046596,12947685354654073371,58814729090513654,9033663422154154480,15552635996111172576,1089892963354439015,33531242682562749]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w231,w0,w8,w3,w14,w35,w56,w331],[w0,w8,w3,w14,w35,w56,w90,w331],[w135,w0,w8,w3,w14,w35,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 200 [9030321335526733455,2385666414562318717,8946244530308493848,7563433351313946255,8935977015451304060,15420462565167728764,18280529301256038359,16098980100861664013,6044320924194550192,11092653890138624337,1225264694594958353,7682997002999568337,12815949405347714405,16085515990038842392,11066680193579111088,14466255937015439260,14319694978722357145,10127525980941361913,11009265466025539321,10055302566910524689,156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w295,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w144,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 152 [8717197400887234413,8029164605637207951,13399826302300790265,8350350825978644108,17642727424942809714,15552292423696469368,10105560995723532244,16705770280038358498,15553404099477970465,6561168376115256871,15110088132709583280,134222683633950017,12540557927418692942,6935543839812485125,14777455725039258832,226145817270993]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w296,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w56,w227,w331],[w31,w0,w8,w3,w14,w154,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 269 [12455828193815616497,12394047095802937499,3084332066811943625,149204873769700034,7012434542107734565,14709149709370834779,1157460297198501063,10577832700028912160,1805028796496675081,15072647186981110297,11519855994166387243,18356628444259548433,2173479258592752107,1306362948181168829,1266110875460506133,5758842769066229433,2372173182789091000,6536435071576021278,8159995767208093355,13840933918923628914,1004332205295079867,11172854187978448795,2165702577230975181,14775922312881582851,119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w37,w31,w0,w8,w3,w14,w56,w331],[w31,w0,w8,w3,w14,w56,w108,w331],[w231,w31,w0,w8,w3,w14,w56,w331],[w31,w0,w8,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 262 [1250506319366656000,8583493339100228405,12682418648710392978,12744925041787672860,1157632547094186698,12835137098425110543,17748125516819199670,7359429484446502689,2602500111250489859,16078396925006101775,2237461228369742768,1058874022955184130,2340766812162383646,12029541291364941943,1005344764836389659,13814177845093835,14631622028896970610,17892625432051171375,213859172229826050,13848423719418445871,1255129625987559655,1255010476645621169,16940812341725738159,5898341242004287803,16962229176923935249,8584759264741953771,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w0,w8,w36,w3,w14,w56,w84,w331],[w0,w8,w3,w14,w154,w56,w84,w331],[w37,w0,w8,w3,w14,w56,w84,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 240 [16937461773947055403,15258991372168793659,12892445992505007026,12877956147397702354,5704701710266249911,7214203362904902599,2531636049170856955,13221364346770284459,4746562562013773579,4593594937021106185,17302472612484281133,17424941186153504737,14835404583842155533,9012718386409472,17294024865553777072,459394757354184955,2441106999574908736,15770708695573135362,13897892100148427994,13208870498615693137,18356688669875396610,14992434909621068288,16117446286675965736,14681751466896703936,1065959686873531835,8429555164873997500,10792243740355387136,3321404707570065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w26,w0,w8,w3,w14,w56,w84,w331],[w0,w8,w297,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 185 [5765170832705782704,2449961909318516741,2339461714596003843,4327390861784522498,66711712920892175,9218025868176133808,3238122256951356939,17208258364583129824,4824533328195759873,301611124547399579,3405552679055278832,2667860520906908228,144680345676029958,9246417309204881442,2477068124114488812,17330014222559638130,2314887629789529132,25271261396]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w298,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w253,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 177 [22771919204495360,95102524616368230,8583304558443628800,1040050184440119408,2171214689620356894,486634088822746735,16149913065696124718,2428032965334548913,10601061145340743154,16949740967463721401,3666643619108588941,4098893733380302373,12941427996905935001,4231891742082259166,2482453316050957718,207783760634289555]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w254,w0,w8,w3,w14,w56,w331],[w338,w0,w8,w36,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 169 [1328436112388577489,16051203657891734037,12637419505913233672,8176158826061189460,3325610503806325218,2481235050693291793,2387489587148693793,4391309593478832417,2381996390665559693,3151159910572368161,4368134782261333691,3143015616722242926,9653289596667093685,12636243825651614508,11897938171831590390,4062095091806784331,4012593962585884592,506031]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w338,w0,w8,w3,w14,w154,w56],[w37,w338,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 158 [513319223103190815,8128164795721638093,17429121656807976960,8210094081459806321,15501140444451963088,144120685718236673,12615057736917765950,2399020911656480793,13893854176451807180,17654693370695696594,11309859177855737717,14115060496997489359,14707854563340250060,16141180532862799051,9653289651972083730,2067359971348181472,135018511567]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w26,w338,w0,w8,w3,w14,w56],[w338,w0,w8,w3,w14,w56,w108],[w231,w338,w0,w8,w3,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 237 [14988861370151665667,5765452305267690800,278361482771574784,15217116478490866864,17428961266623004382,17416318004462018608,16154415290790383408,4525890988974202929,17379227594669502235,5412993543718367250,1365118933718278174,16480554703626892000,6773642538201984769,16479762095686032971,16069094982925830913,339104100013444193,17879046117634716284,585216221026020225,2157475687592370613,512846728410147814,14172910589993663151,8935210364802138615,9365172442644761390,9364874920242217456,5439230983521848171,12686159714439384862,1252]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w338,w0,w8,w3,w14,w56,w90],[w135,w338,w0,w8,w3,w14,w56],[w0,w8,w36,w3,w162,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 249 [17946687245024563163,8141864980094762352,8155370096119714267,1152195349947289377,17946681310453501721,10444380484288844176,12757971589674113295,1302967341128211229,14973607945132634645,8205292765621564606,8205464998176562674,12946527640707025668,985069177623771834,12336110703398793427,2160232694362617259,12979264499912428375,10133935632757683894,11255044339744841628,4753767903633990835,4752259962862051179,16771937945861234539,17919596300665130033,13453629448456482714,13218310353291751652,16337848695793108691,13486929254201602610,12875808457390191071,9736210037899591762,3107127050649296793,8876844113656461355,11128921477296647469]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w37,w0,w8,w36,w3,w14,w56,w331],[w37,w0,w8,w36,w14,w56,w331],[w26,w0,w8,w36,w3,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 233 [195956248711250888,17923125333639002880,12430718095152660355,14483592930871920703,14627699696595685882,14509695960543524281,6593585624426515660,14610123287109078712,11185864617657814730,10145697275984322241,14099789646557364140,14870794620751328154,12431057344345900026,14361887105057270931,14748440016737455802,11041017666744563807,14713703811406970051,3476709504799533843,216183449741963312,940676041394028596,16076518178087475504,13893850625865543888,4126142919713423421,4734439198968853531]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w8,w36,w3,w14,w56,w301,w331],[w0,w8,w36,w3,w14,w301,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 191 [15258111690436894173,12528402619389883325,3169316358372946399,5024131492174572333,13814714528945503028,18107167131516364727,16139655352445548635,306174101940682097,13528453876331262843,13347223692143076059,4313669454935200691,15984328219603211187,12137728324126235309,16114909952585214266,6699853349143686769,10623905661273104281,11094369164783625130,17958291048389904697,18063578815154870045,145]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w0,w8,w3,w14,w56,w301,w331],[w0,w8,w3,w14,w301,w331],[w152,w0,w8,w36,w3,w14,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 302 [12987074752592199130,4268281578567580563,11185778101889785195,15972822972284788189,12085879502316128827,17703570672497844219,12186646234280364061,12632517465051065082,13132760085665275724,11355743629208960709,12324864118247828381,12661783399550134934,8825417792418981818,15973656222290815263,13678485210297785659,11798827039066406355,16116604604916933439,12290880442531292033,13194972421416374751,18120266071836990969,11149428171617249567,13238647397086207914,13816964215828103094,8883273135892185031,13814993863091140916,12736398208906803383,7748077075587053878,10046136640422491828,14972623641441954572,18176467867679050047,11897947028136779659,10031971275553070233,10053223598635421177,2475373707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w8,w36,w3,w14,w154,w56,w331],[w0,w8,w36,w3,w154,w56,w331],[w0,w8,w36,w14,w154,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 214 [1085118955906527472,4391275577019830736,12694413762203022272,5268063712538853378,18075998930625462751,17311910841870455009,15644172613508059354,13525101606321453786,2157490136073317899,17365615306496652768,17007278851825315101,5724602074830793728,3316001762320421915,17424953688869154075,1085139993851932912,1148683811490185680,1382766842409046495,15779153221969436720,4525776295923874512,1435682444676776857,12469815375041860371,58781969728]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w8,w36,w3,w14,w56,w108,w331],[w231,w0,w8,w36,w3,w14,w56,w331],[w0,w8,w36,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 220 [271824222890078400,12106386989911100,7227344215963862448,152994343003358646,5296759956835403184,6557293834886873567,12987321949032754436,17042857299313604674,3582688387262821942,7746403310273003524,14954202764682226444,7224479548247639175,12684300956637825926,13360786375654294599,13890157622959976646,13336830164985830160,4690938511592960722,12989620039972411748,5372536731733637309,4013560556651381215,3727002163911490457,767278059]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w8,w36,w3,w56,w90,w331],[w135,w0,w8,w36,w3,w56,w331],[w37,w0,w8,w3,w14,w154,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 251 [7713701949961453919,5095179423704330441,895067866278886251,17972472530888035435,13093161895389538077,13267025469692575671,17923076969583259999,13149205417785012152,4919742477836426751,12114107384917964985,13092040740320556980,13310310322949146808,4123387079364753598,218780149442241337,7713660742242644457,6570973320205503500,13891272471530091627,5022526469621462704,17921748985722680756,11063927911064763661,10631651370519323484,13237358635400250491,1288193256724150200,17357420164491067792,13847606771844730772,3318802791204361458,914654436101566751,3422555908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w37,w0,w8,w3,w154,w56,w331],[w26,w0,w8,w14,w154,w56,w331],[w0,w8,w3,w14,w154,w56,w90,w331],[w135,w0,w8,w3,w14,w154,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 243 [198174613764316865,5701003077766693275,10734698165339647497,3315792809478934408,217020518518338587,16154415174858244105,4907549217472441075,16933165012329869083,3544352684531254236,17384374066261078321,2375280544604884768,72586600630918417,17384088836997464337,1951678288268150813,7020410190010147553,10024368872990245126,17424947142486782273,1953225249485090848,1144471598180424777,7730061588475486450,16112908170818548239,6649902624103135952,13386462147809243419,641208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w0,w8,w3,w14,w56,w367,w331],[w302,w0,w8,w3,w14,w56,w331],[w37,w0,w8,w55,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 247 [15857652519169880544,2727557369381915,12896954582847664027,12718130506925531356,4617827190396949521,4613664048504586672,296000972611761007,1954006002703802805,4611793490391709254,17541241390635119026,17658332939742941008,1099358861006278454,17658393093356089157,17319140887274680194,17883517159352516841,4901122350578195725,12718992455344587184,9436681807954304833,6719854632118900783,1277897597091760833,16725789574182535170,67884727325756913,1232790094411264705,2270341686003560728,14632211755284627473,10511138747470105793,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w37,w0,w8,w3,w14,w56,w305,w331],[w0,w8,w3,w14,w56,w305,w331],[w332,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 279 [16725792709276417371,2219343623535410523,3428072428663467099,2246271065395284217,6557257593606238922,9304175096377441423,1563190934165819528,14245186184720433355,17569626399004753100,4441098800452025761,17707227687739972127,11186275145102343585,4441104688856824351,8015679407772652605,10511212262681070779,14481658016458685730,14647311668929441597,5320366014240605276,10590548068451136950,6686539540866649268,18198866166846342859,14694379563161038738,3420817230974990639,11176174913741164409,13747327065283173612,8579112498150196255,15569453947000268913,6700736108371443023,2292832556793208011,17802479400100173844,2238722975898607117,8140358354502372529,1288274777966593807,1632461499602703]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w37,w0,w8,w3,w14,w56,w108,w331],[w231,w37,w0,w8,w3,w14,w56,w331],[w37,w0,w8,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 218 [1602950991145819,13389302162182915684,199761197249640629,14636142109117930796,4934007802333884896,13925354372633542153,3183066468570129518,12772520378193970180,7740426399705465921,17619770901505699868,2056096332023871773,12685712164834478094,6996674149891118156,459760861395678657,2139644226226098433,3175813778009824284,1563049241698442268,13944770151037803151,6637375153308238094,1535466754981044063,123694223129]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w37,w0,w8,w3,w56,w90,w331],[w135,w37,w0,w8,w3,w14,w56,w331],[w135,w37,w0,w8,w3,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 266 [6565704830631866817,12761263960290736783,17394691838872479180,1144180117355753812,18212010771072356814,13965116060694437088,12772737347201523953,1005797151255649301,10511204429122040110,1160118767521155911,4994303926151012100,6686531516280822876,3212267292533645535,14663730320993426476,7718044947173675467,4914426222660557931,2061676161169475014,17641094266464033052,10636287626022833526,17999514830144058180,5590168070786326321,330128323103383373,17518885793385175812,13962518742186286897,13373805621843719377,2247847854479203180,2039370990219038195,13097836285514308429,5570139315013534156,17644176270486254804,13794299111255629617,14646584712575628364,97301279]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w8,w3,w14,w56,w125,w331],[w26,w0,w8,w3,w363,w14,w56],[w0,w8,w3,w363,w14,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 238 [292047541138086128,1995373428516434160,17625876129117850383,6895289821696826328,650892389699803379,6846064414577138436,310131779931344371,27496594035290180,12988856546023704091,6887708809393975530,1960738951012365811,14151932060836276,16154412070593376319,288287551712886485,15980407685128404766,12988860270831928309,17501047388956229121,1964725273046933521,283764298415715139,286295506775195392,2513079231466213439,144713460379296258,2158453614027271177,18873]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w26,w0,w8,w3,w14,w56,w90,w331],[w231,w0,w8,w3,w14,w108,w331],[w0,w8,w3,w14,w108,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 221 [1233350441278289588,13000408553501227924,18281390433605894079,16940282404608653597,107831248777900815,1507853619975356447,3581207361413122836,4620673348814442011,4907593623354323995,1964049492040855679,11389026079228162528,6727566462931754972,7351279826950479752,17343890332304891398,13673132150020640659,17586437768622436528,1083973175923523475,10661163346022077428,12974751737578584383,17501188671287128800,7273521832413350173,10961198334306464383,10511235632619749855,17950783592240406711,12717912588612051423,821045681516584432,12731874753910120927,9180137735864327674,17843788561347732722,572416606997421514,9154521652510305035,171636122866]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w0,w8,w3,w127,w14,w56,w108,w331],[w0,w8,w3,w127,w14,w56,w331],[w250,w0,w8,w3,w14,w56,w108,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 223 [12683744795923165376,8863090691887120582,6586027143549641696,11664078912047396288,12682980993936777027,16098974489437909061,7751657032905704784,13237089427918997915,12738632416282261174,3500180162594676230,15045978766855311280,7146251651643743733,10017606737143762947,16912034325915172912,11356163560444732256,8902344962053565107,460176524611115915,411525162035733504,410320293206734265,2165306594523193584,411031127047119327,300385240126]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w250,w0,w8,w3,w14,w56,w331],[w369,w231,w0,w8,w3,w14,w56,w331],[w360,w231,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 219 [126604029200495041,6584368397662949909,14694143623110328380,17419964964407734806,14559856511184146336,15903839828318417169,16186202886489829829,16088529998616465426,25849647022935520,12701822597768982529,14633425636539915292,17777599232925807711,2159631362156129805,13310318332534978698,2457563248569845704,8944153827159293979,4676918046193336956,17297318378524148736,16089139473107388418,9541838469715427969,12906054574950298756,17906559253184480330,529429947933]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w8,w3,w14,w202,w56,w331],[w332,w231,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w203,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 277 [12975450797944807665,17636361200658870705,1088634987971457312,14266294353777335116,1526179389954388495,16124559139473069330,1244390005709676512,12803763844063277492,1278000964977761089,2297081088093304044,2621448682647264351,4736765478217473905,9236603313740884808,4115714472356590720,1747765953225603256,9159830933765409739,17906560352250171264,16787184976730457885,12805001471338805263,4507902806900048113,1965837846950507419,18343115068698853007,1091088551350112128,9292081858765595480,9291472350400220955,7039156329983638879,1964099072568279811,3754704303306161503,4838118882007018160,6853233805099772724,16829]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w0,w8,w3,w14,w56,w90,w362,w331],[w89,w0,w8,w3,w14,w56,w90,w331],[w0,w8,w236,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 205 [1238223752077901233,2007961880520351741,13267026026528095518,17373376493795220977,2135233012418198045,10177598398247334209,1086019634929848732,1231367102702672663,1633423575226364379,16942187416535554897,2441473342257757457,16994647593727409425,2421843816801309163,12738078262421450993,12738078262655238342,1220789623715840198,17577795546322215391,7384618858575898397,4928903556705938276,17391529285729697200,729019908660107549,5674974930858736635,16999957258067213307,16926083979]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w0,w8,w236,w3,w14,w56,w331],[w0,w8,w3,w14,w56,w90,w367,w331],[w332,w0,w8,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 228 [14441649987285729551,903454070529439408,13164240233215083627,14462941595377776311,1221050672264312496,1220773746094174853,18121335983696711928,12966109115577774351,18153144247318941944,18426050184283093820,18121266622824802333,16091276288848343686,13804059831938354305,8883553369621003087,17356744921976667131,12896953741113604019,17776019096577618673,12732033354728943538,12759824752250319168,2126225776429514257,12815860189380337345,4692666016651981080,12793336832903214529,13965610843683691549,1755306670673313297,2169803850510320108,405655870370140]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w131,w0,w8,w3,w14,w56,w90,w331],[w131,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 166 [1233350444147193524,812443159350371908,15615347683299339179,1063679307791681723,18355598807150034612,16936808802825285570,16074495265669886431,291399863898258065,2011731627522069505,6767624970953470990,16163633401281753088,433401121267310674,2450081854196678660,16941992244230156768,15407293994677055452,17334320729540648389,12988859476577650973,295902449904246449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w0,w8,w3,w309,w14,w56,w331],[w0,w8,w238,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 165) (nx := stop_x_7) (decHints stop_P 201 [1093814022947533280,10524873406829075202,1107283376955147291,287672923845430722,16169679706806054409,145808436083688129,15640627247804581639,7790220484894481813,13963893063046405228,10863179744808646337,2074853675673328748,16093268854008933404,14519401524941825201,14751941127947898758,14407260815508682437,7832017817017737462,14437515027920635908,2915534808503839934,14653663999088166041,1005535226748669432,1108160024047111039,417909044393479670]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13))) ++ ((stop_d_8_14 ++ stop_d_8_15) ++ (stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18))))) ++ ((((stop_d_8_19 ++ stop_d_8_20) ++ (stop_d_8_21 ++ stop_d_8_22)) ++ ((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27)))) ++ (((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32))) ++ ((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ (stop_d_8_36 ++ stop_d_8_37))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13))) (LevelN_append (LevelN_append stop_l_8_14 stop_l_8_15) (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_19 stop_l_8_20) (LevelN_append stop_l_8_21 stop_l_8_22)) (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32))) (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 (LevelN_append stop_l_8_36 stop_l_8_37))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 109 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w8,w3,w6,w14,w56,w331],[w11,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 136 [4551519645394608613,2836885108120656650,16102872416119575015,4543638399655762416,4549215337423766535,6806632556017361411,2731279234576283455,2184909095531879170,17321499407653793826,4562742726782624260,6147949122884464651,94307652490915410,8066775857187721007,405860751349]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w8,w3,w14,w35,w56,w331],[w31,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 134 [12885627972940538341,2193941232002736681,3817503814673836005,15560749010909462095,6147949493447774077,2747731771830206333,3004501965392543522,2346131473826050715,2479779573996560162,10514848851932079970,16656315573910895679,7420083160313122385,9581530360266594159,26590931052368359]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w8,w3,w14,w56,w84,w331],[w338,w0,w8,w3,w14,w56],[w0,w8,w36,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 213 [7660454047860990437,2853912351355499110,6214494894718603751,8006941576145491301,13772542211903166969,13772542154056347171,7301775876727713316,11418161203870361374,6627580793643389413,11514003003919825823,17488809342327370941,2520111587280239650,3430401661962525500,4333293837106738114,13992440997593693435,2602505725731339187,14191613317363618482,12878446842378616619,17708078057379312319,10750029611291594597,16139765551905119734,10838547883475441985,14919566816693681074,14337619490229198321,13528690114866368507,10471395821683865851,13803457797426401759,4177247167]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w0,w8,w3,w14,w154,w56,w331],[w37,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 212 [3387603240653632240,17523349964408877059,17523235327495581553,3418780977251785585,513184944065819379,360856445333491502,14771982480660078338,12669784576098106271,5214978086511080949,12823347983572136000,14774608732647016287,5899511754416758733,15285354398189483529,14533902285442514140,5899534964846885298,3419628906502876202,7851722704009779954,13559993629065267151,17495112070360693703,14636466456771633073,17493602505247732210,2286751853731327153,18140868446722441931,6682261008958864612,6875866108688055484,6633499292540564726,18143810475573049263,12464221648115948599,13572784931582738268,229308]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w26,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w56,w108,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 202 [17667510329158882032,3424407318612168786,15036098999670828947,8104051736421992009,3527777615176519517,10596688804445353263,5977137911145100047,3453470318882124559,3166189163848413429,12033284365619220544,289372685080774393,16057947013673570397,3446362426082936286,1364605251549647857,17430640286678318399,12767656498965594067,18248533949436655065,136824261862154258,9231813052079604229,6952133050807341296,6976340105798577950,12614529697941216502,6761624860354387206,2193094029004045583,2232593875549]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w231,w0,w8,w3,w14,w56,w331],[w0,w8,w3,w14,w56,w90,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 201 [11205511917065204031,14043945414386521076,2158523801807513175,2818677879526776583,5151123753122854646,13924870529247082434,2239406252970939383,1436999155936334840,17853531720343583868,13972003292790619301,4394844168405055431,12638911928511793908,8970320474672711631,2274595025069174703,13977220244302709244,18167398834374834447,1135465791658463169,2277573449104882105,15640933318303662588,13684182886909825531,15147608812961032095,15312165878140886875,1521636483560766427,14944837991273264335,16097868333073786477,16111900834881271665,18148332768149240177,15840425626689463879,15152345444096821243,9797352827]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w135,w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 109) (nx := stop_x_8) (decHints stop_P 101 [18003626292143955371,12346832418833279779,18003661483994488221,13232405473196631720,2590729925002698106,2243905453945307711,2243903392863895444,11742044367710264932,10950729197563277887,11743349224517951372,16112594837597716959,2191472882618266193,16149338921325429215,18027807025436153446,31907869]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w14,w56,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 44 [17718275641113509531,11490201366856726003,17671940212052326225,17830207640035456516,17830207657750165017,435582489]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5832257872635918208
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 28) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127545__k13

theorem PEqualNP.Outside.V_meta_127545__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5832257872635918208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5832257872635918208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127545__k13.upper, PEqualNP.Outside.V_meta_127545__k13.lower⟩
