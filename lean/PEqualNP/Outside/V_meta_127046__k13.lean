import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127046__k13_aux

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
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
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

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def tbP (w r : Nat) : Bool := tbMask w (Nat.pow 2 r)
theorem tbP_eq (w r : Nat) : tbP w r = w.testBit r := tbMask_pow2 w r
def pairK (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
theorem pairK_ok {T k m p q : Nat} {l : List Nat} (h : pairK T m p q l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [pairK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans tp
  have ts : bit s (W T) = false := (bit_W s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [bit_W, bit_W]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [bit_W] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chainK (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
theorem chainK_ok {T k m c : Nat} {l : List Nat} (h : chainK T m c l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [chainK, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
def twoKids (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || mem1 z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def notKids (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif mem1 z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def kidsOf (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then twoKids s k m a b (delN b (delN a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => notKids s k m a (delN a s)) else [])
abbrev EntM := List Nat × Nat × Nat
def hintOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => cutState k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then pairK T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => chainK T m c kid
  | none => false
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length then checkKids T cuts D CH ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH e hs with
    | none => false
    | some hs' => loopM T cuts D CH es hs'
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH ks hs = some r → ∀ x ∈ ks, Nat.blt (x.2.1 + 1) x.1.length = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : Nat.blt (k + 1) kid.length
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : hintOKM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact checkKids_ok ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact checkKids_ok ks hs r hc x hx
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : Nat.blt (k + 1) kid.length = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · have := run.size
    rw [List.toFinset_card_of_nodup nd, List.length_map] at this
    simp only [Nat.blt_eq] at h; omega
  unfold hintOKM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact chainK_ok h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact pairK_ok h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (nth_mem hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [mem1, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact stateCut (hcuts c (nth_mem hn)) hraw nd h n m run

theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem lt64_nb (o : Nat) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (ho : o < 2) : nb o a b < 2 ^ 64 := by
  have : o = 0 ∨ o = 1 := by omega
  rcases this with rfl | rfl
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.or_lt_two_pow ha hb
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH e hs = some r) : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKM at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have allk := checkKids_ok _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ kidsOf s k m, (x.1.map W).Nodup → ∀ n, ¬LiveM (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => kid_dead hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, bin_comm2 hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN y (delN x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := delN_map (s64 x hx) s s64'
        have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ kidsOf s k m := by
        unfold kidsOf
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold twoKids
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, map_kept, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]
        congr 1
        exact kept_insert_erase (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases mem_kept hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := delN a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
    have kmem : kid ∈ kidsOf s k m := by
      unfold kidsOf
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold notKids
      dsimp only; rw [not_mem1 hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, map_kept, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact kept_ins (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases mem_kept hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state_dead hT hraw hcuts hD hst
      · exact loopM_ok hT hraw hcuts hD es hs' h x hx

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply LiveM.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xffffffff00000000
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0xeeeeeeeeeeeeeeee
def w7 : Nat := 0xcc00cc00cc00cc00
def w8 : Nat := 0xcccc0000cccc0000
def w9 : Nat := 0xff000000ff000000
def w10 : Nat := 0xfcfcfcfcfcfcfcfc
def w11 : Nat := 0xff000000ff0000
def w12 : Nat := 0xfff0fff0fff0fff0
def w13 : Nat := 0xe0e0e0e0e0e0e0e0
def w14 : Nat := 0xa0a0a0a0a0a0a0a0
def w15 : Nat := 0xc0c0c0c0c0c0c0c0
def w16 : Nat := 0xfefefefefefefefe
def w17 : Nat := 0xfafafafafafafafa
def w18 : Nat := 0xcc000000cc000000
def w19 : Nat := 0xfff00000fff0
def w20 : Nat := 0xfffff0f0fffff0f0
def w21 : Nat := 0xffffff00ffffff00
def w22 : Nat := 0xeeeeaaaaeeeeaaaa
def w23 : Nat := 0x8888888888888888
def w24 : Nat := 0xee00ee00ee00ee00
def w25 : Nat := 0x5050505050505050
def w26 : Nat := 0xffffaaaaffffaaaa
def w27 : Nat := 0xeeee0000eeee0000
def w28 : Nat := 0x2222222222222222
def w29 : Nat := 0xf000f000f000f000
def w30 : Nat := 0xfff00000fff00000
def w31 : Nat := 0xf0f00000f0f0000
def w32 : Nat := 0xffaaffaaffaaffaa
def w33 : Nat := 0x3030303030303030
def w34 : Nat := 0xfc00fc00fc00fc00
def w35 : Nat := 0xd0d0d0d0d0d0d0d0
def w36 : Nat := 0xfcf0fcf0fcf0fcf0
def w37 : Nat := 0xf0f00000f0f00000
def w38 : Nat := 0xffccffccffccffcc
def w39 : Nat := 0xf0f0f000f0f0f00
def w40 : Nat := 0xecececececececec
def w41 : Nat := 0x5550555055505550
def w42 : Nat := 0xfffffff0fffffff0
def w43 : Nat := 0xf0f00000f0f0
def w44 : Nat := 0xaa00aa00aa00aa00
def w45 : Nat := 0xffffccccffffcccc
def w46 : Nat := 0xeeaaeeaaeeaaeeaa
def w47 : Nat := 0xff00fff0ff00fff0
def w48 : Nat := 0xccc0ccc0ccc0ccc0
def w49 : Nat := 0xffffa0a0ffffa0a0
def w50 : Nat := 0xfcfc0000fcfc0000
def w51 : Nat := 0xff00cc00ff00cc00
def w52 : Nat := 0xee000000ee000000
def w53 : Nat := 0xaaa0aaa0aaa0aaa0
def w54 : Nat := 0xf0fff0f0f0fff0f0
def w55 : Nat := 0x5f5f00005f5f0000
def w56 : Nat := 0xeaeaeaeaeaeaeaea
def w57 : Nat := 0xfcfcf0f0fcfcf0f0
def w58 : Nat := 0xff00f000ff00f000
def w59 : Nat := 0xffaa0000ffaa0000
def w60 : Nat := 0xff00f000ff00f0
def w61 : Nat := 0x7070707070707070
def w62 : Nat := 0xaaaa0000aaaa0000
def w63 : Nat := 0xc000c000c000c000
def w64 : Nat := 0xffcc0000ffcc0000
def w65 : Nat := 0x3330333033303330
def w66 : Nat := 0xff0fff00ff0fff00
def w67 : Nat := 0xf000f000f000f0
def w68 : Nat := 0xc8c8c8c8c8c8c8c8
def w69 : Nat := 0xffeeffeeffeeffee
def w70 : Nat := 0xf0a0f0a0f0a0f0a0
def w71 : Nat := 0xf8f8f8f8f8f8f8f8
def w72 : Nat := 0xfa00fa00fa00fa00
def w73 : Nat := 0xfaaafaaafaaafaaa
def w74 : Nat := 0xfaf0faf0faf0faf0
def w75 : Nat := 0xffccccccffcccccc
def w76 : Nat := 0xfff0f0f0fff0f0f0
def w77 : Nat := 0xfcf0f0f0fcf0f0f0
def w78 : Nat := 0xfc000000fc000000
def w79 : Nat := 0xfeaafeaafeaafeaa
def w80 : Nat := 0xdfdf8080dfdf8080
def w81 : Nat := 0xf0f0f000f0f0f000
def w82 : Nat := 0xccccc0c0ccccc0c0
def w83 : Nat := 0xeecceecceecceecc
def w84 : Nat := 0xffffeeeeffffeeee
def w85 : Nat := 0xfc00f000fc00f000
def w86 : Nat := 0xfefefafafefefafa
def w87 : Nat := 0xf0000000f0
def w88 : Nat := 0xf000f0f0f000f0f0
def w89 : Nat := 0xf0ff0f00f0ff0f0
def w90 : Nat := 0x2020202020202020
def w91 : Nat := 0x8080808080808080
def w92 : Nat := 0xff550000ff550000
def w93 : Nat := 0xfff0ff00fff0ff00
def w94 : Nat := 0xaaaa0000aaaa
def w95 : Nat := 0xaa00aa00aa00aa
def w96 : Nat := 0xa0a0aaaaa0a0aaaa
def w97 : Nat := 0xaaaaa0a0aaaaa0a0
def w98 : Nat := 0x8800880088008800
def w99 : Nat := 0xa8a8a8a8a8a8a8a8
def w100 : Nat := 0xcc88cc88cc88cc88
def w101 : Nat := 0xeeeecccceeeecccc
def w102 : Nat := 0xf0f0a0a0f0f0a0a0
def w103 : Nat := 0xfafaaaaafafaaaaa
def w104 : Nat := 0xfafaf0f0fafaf0f0
def w105 : Nat := 0xfcccfcccfcccfccc
def w106 : Nat := 0xffaaaaaaffaaaaaa
def w107 : Nat := 0xffffffffcc000000
def w108 : Nat := 0xfcf00000fcf00000
def w109 : Nat := 0xec00ec00ec00ec00
def w110 : Nat := 0xfe00fe00fe00fe00
def w111 : Nat := 0xfca8fca8fca8fca8
def w112 : Nat := 0xeeaaaaaaeeaaaaaa

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (51,3,[0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (85,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s3_s_0
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 863578405709024252
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (4369,3,[2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
  · exact s4_s_3
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s4_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def s4_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 13 [0x1e13e032e21e05e1,480]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (51,3,[0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16]
def s5_QM : List Nat := [1,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 241509215155913562
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (51,3,[0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (204,3,[0,2],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(21845,4,[2,1,3],false),(51,3,[0,2],false),(204,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,64,256,512]
def s6_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[1,0,2]]
set_option maxRecDepth 16384 in
def s6_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 6 [0x9e05e27e1]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 16918593107414149834
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,4,16,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_2 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 465566715463730806
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (15,3,[0,1],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16,32,64,512,1024]
def s9_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[2,0,3,1]]
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w1,w2,w6,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [1]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 6 [0x4fe01321]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12442509728149187756
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128]
def s10_QM : List Nat := [1,2,16,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s10_d_2 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxRecDepth 16384 in
theorem s10_n_2 : 1 = s10_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 1934888513964743386
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (255,4,[1,0,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (51,3,[0,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (13056,3,[0,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(255,4,[1,0,2],false),(51,3,[0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
  · exact s11_s_3
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s11_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[1,3,2,0,6,5,4]]
set_option maxRecDepth 16384 in
def s11_d_4 : List (List Nat) := [[w33,w1,w0,w3],[w25,w1,w2,w0,w3],[w14,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 5 [0x2330e1]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
theorem s11_n_4 : 3 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
def s11_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 13 [0x117e066e052241e0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3381691970726276846
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s12_s_0
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,16,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 13369442921578352
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3435973836,6,[3,0,4,2],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4042322160,4,[4,1,0,3],true) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1114129,3,[2,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (16843009,3,[3,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (2863311530,6,[3,4,2,1],false) := mkSlice (w := 1) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (33686018,3,[3,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (16711935,6,[4,0,2,1],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (134744072,3,[3,4],false) := mkSlice (w := 3) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (65535,4,[3,2,0,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (43690,3,[3,2,1],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (52428,3,[3,2,0],false) := mkSlice (w := 2) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (4456516,3,[2,4],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (15728880,3,[1,4,0],true) := mkSlice (w := 4) s13_B s10_B s10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(3435973836,6,[3,0,4,2],false),(4042322160,4,[4,1,0,3],true),(1114129,3,[2,4],false),(16843009,3,[3,4],false),(2863311530,6,[3,4,2,1],false),(33686018,3,[3,4],false),(16711935,6,[4,0,2,1],false),(134744072,3,[3,4],false),(65535,4,[3,2,0,1],false),(43690,3,[3,2,1],false),(52428,3,[3,2,0],false),(4456516,3,[2,4],false),(15728880,3,[1,4,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
  · exact s13_s_5
  · exact s13_s_6
  · exact s13_s_7
  · exact s13_s_8
  · exact s13_s_9
  · exact s13_s_10
  · exact s13_s_11
  · exact s13_s_12
  · exact s13_s_13
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(7,[(1,0,2)]),(7,[(2,0,2)]),(8,[]),(9,[(0,2,3)]),(10,[]),(5,[(1,0,1)]),(11,[]),(12,[]),(7,[(3,1,2)]),(13,[]),(7,[(3,0,2)]),(7,[(0,0,2)])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,8,9,10,11,12,13,14,16,17,18,19,21],[0,1,2,3,7,15,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,2097152]
def s13_QM : List Nat := [1,2,4,8,128,32768,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 20 20 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[4,3,6,17,10,2,12,15,5,7,1,0,18,14,13,8],[19,20,16,21,22,23,24,26,25,9,28,29,38,30,32,37],[33,35,31,27,34,36,40,39,41,45,42,46,43,44,47,49],[48,52,51,77,71,76,74,72,70,73,69,75,54,55,53,56],[78,80,57,59,61,79,81,62,63,65,66,50,64,60,67,58],[68,82,95,84,93,85,87,91,94,108,104,86,106,107,105,90],[92,96,97,99,88,100,103,83,89,98,101,102,109,110,11,115],[126,122,118,123,116,114,117,127,124,121,111,119,120,112,113,125]]
set_option maxRecDepth 16384 in
def s13_d_3 : List (List Nat) := [[w19,w11,w25,w15],[w19,w11,w41,w15],[w19,w11,w1,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
theorem s13_n_3 : 3 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := [[w11,w25,w15,w12,w5],[w39,w1,w2,w47,w5],[w1,w35,w3,w5,w42],[w19,w11,w28,w1,w0],[w19,w11,w33,w1,w0],[w19,w11,w65,w1,w0],[w19,w11,w25,w2,w0],[w19,w11,w41,w2,w0],[w19,w11,w23,w1,w0],[w19,w11,w14,w2,w0],[w19,w11,w14,w2,w12],[w19,w11,w53,w2,w0],[w19,w11,w1,w15,w0],[w19,w11,w1,w15,w12],[w19,w11,w1,w48,w0],[w19,w25,w15,w3,w5],[w19,w41,w15,w3,w5],[w11,w41,w15,w12,w5],[w11,w14,w2,w30,w12],[w11,w1,w15,w30,w12],[w11,w1,w35,w12,w5],[w35,w3,w5,w49],[w19,w1,w35,w3,w5],[w60,w1,w35,w3,w5],[w39,w61,w1,w3,w5],[0xf0f0ff00f0f0ff0,w1,w2,w3,w5],[w1,w35,w54,w3,w5],[w80,w0,w3,w5],[w55,w80,w0,w3,w5],[w80,w0,w3,w5,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (decHints s13_P 32 [0xb08b6b8b6b9b06b0,0x1e11e09b08b08b06,0x1100113e09b00]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
theorem s13_n_4 : 30 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := [[w11,w1,w2,w0,w5,w42],[w11,w14,w2,w0,w5,w21],[w11,w1,w15,w0,w5,w21],[w11,w1,w2,w0,w47,w5],[w28,w1,w0,w3,w5,w42],[w55,w2,w0,w3,w5,w49],[w23,w1,w0,w3,w5,w42],[w43,w11,w1,w2,w12,w5],[w11,w39,w1,w2,w0,w5],[w11,w28,w1,w0,w12,w5],[w11,w33,w25,w0,w3,w5],[w11,w33,w1,w0,w12,w5],[w11,w25,w15,w0,w3,w5],[w11,w25,w2,w0,w12,w5],[w11,w23,w1,w0,w12,w5],[w11,w14,w2,w0,w12,w5],[w11,w14,w2,w12,w5],[w11,w1,w15,w0,w12,w5],[w11,w1,w15,w12,w5],[w11,w1,w2,w12,w5,w20],[w60,w1,w2,w0,w5,w21],[w28,w1,w3,w12,w5,w20],[w33,w25,w0,w3,w5,w21],[w25,w15,w0,w3,w5,w21],[w25,w15,w3,w12,w5],[w25,w15,w3,w5,w20],[w61,w14,w3,w5],[w23,w1,w3,w12,w5,w20],[w14,w35,w3,w5],[w1,w2,w0,w47,w5,w21],[w87,w39,w1,w2,w3,w5],[w43,w39,w1,w2,w3,w5],[w43,w1,w2,w3,w66,w5],[w19,w11,w1,w2,w0],[w19,w11,w1,w2,w0,w12],[w19,w11,w1,w2,w0,w5],[w19,w28,w1,w0,w3,w5],[w19,w33,w1,w0,w3,w5],[w19,w65,w1,w0,w3,w5],[w19,w25,w2,w0,w3,w5],[w19,w41,w2,w0,w3,w5],[w19,w23,w1,w0,w3,w5],[w19,w14,w2,w0,w3,w5],[w19,w14,w2,w3,w12,w5],[w19,w53,w2,w0,w3,w5],[w19,w1,w15,w0,w3,w5],[w19,w1,w15,w3,w12,w5],[w19,w1,w48,w0,w3,w5],[w19,w1,w2,w0,w47,w5],[w11,w65,w1,w0,w12,w5],[w11,w41,w2,w0,w12,w5],[w11,w61,w1,w0,w3,w5],[w11,w53,w2,w0,w12,w5],[w11,w1,w48,w0,w12,w5],[w11,w1,w2,w88,w12,w5],[w11,w1,w2,w0,w30,w12],[w11,w1,w2,w54,w12,w5],[w11,w1,w35,w0,w3,w5],[w60,w28,w1,w0,w3,w5],[w60,w23,w1,w0,w3,w5],[w39,w28,w1,w0,w3,w5],[w39,w23,w1,w0,w3,w5],[w89,w1,w2,w3,w5],[w90,w0,w3,w5,w49],[w28,w1,w0,w54,w3,w5],[w28,w1,w0,w3,w66,w5],[w28,w0,w3,w5,w49],[0x3f3f30303f3f3030,w1,w0,w3,w5],[w41,w15,w3,w12,w5],[w55,w91,w0,w3,w5],[w55,w23,w0,w3,w5],[0x5f5f50505f5f5050,w2,w0,w3,w5],[w61,w1,w0,w3,w5,w21],[w23,w1,w0,w54,w3,w5],[w23,w1,w0,w3,w66,w5],[w23,w0,w3,w92,w5],[w14,w2,w0,w3,w30,w5],[w14,w2,w3,w30,w12,w5],[w53,w2,w0,w3,w30,w5],[w1,w15,w0,w3,w30,w5],[w1,w15,w3,w30,w12,w5],[w1,w48,w0,w3,w30,w5],[w1,w2,w81,w3,w5,w42],[w1,w2,w3,w93,w5,w20],[w1,0xcfcfc0c0cfcfc0c0,w0,w3,w5],[w1,w35,w0,w3,w5,w21],[w1,w35,w3,w12,w5],[w1,w35,w3,w5,w20],[0xafafa0a0afafa0a0,w2,w0,w3,w5],[w89,w1,w2,w3,w5,w20],[w1,w2,w0,w47,w5,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 30) (nx := s13_x_4) (decHints s13_P 362 [0x4420209b1b001b1b,0x100ab1bc00380400,0xcb6b1106b05bb71,0xe40c717b0e0fb110,0xb1002c1c717b2e13,0x774c2e1001e13c76,0x55011220111b5ccc,0xe06c56b1e31e13e0,0x1e104fe00e30e052,0xb1e1ae0dc7e010e0,0xcabfb338b8bec08,0x9c5c8c7c2cbb3ccb,0xdb0bb0abfc2203db,0x1fb0088cac0cb6c0,0x6c017c052c100c50,0x7101b9c05cac103c,0x7c1101208c4c10db,0xd02111bcc1c9c110,0x2240442201dbc100,0x13d4d0e0dc1e02d0,0x1e020200d1e11e01,0x1e11e011222e0dc,0xac54c1e31e12e25e,0x112e02e1003d05d,0x12e02e10e01e4110,0x402d22112e00e61,0x53e15e0433f1e022,0xc0e5cc012e51c015,0x228e09b11e33e0e,0xe2fc9bbc10111e,0xe40e01d9b2b1e22e,0x8b422042201e32]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
theorem s13_n_5 : 91 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := [[w11,w1,w2,w0,w5,w21],[w31,w1,w2,w3,w5,w20],[0xf0000000f0000,w1,w2,w0,w3,w5],[w1,w2,w0,w3,w5,w42],[w94,w28,w0,w3,w5],[w43,w11,w1,w2,w0,w3,w5],[w43,w31,w1,w2,w3,w5],[w43,w1,w2,w0,w3,w5,w21],[w43,w1,w2,w3,w12,w5],[w95,w23,w0,w3,w5],[w67,w14,w2,w3,w5],[w67,w1,w15,w3,w5],[w67,w1,w2,w3,w5,w20],[w11,w28,w1,w0,w3,w5],[w11,w33,w1,w0,w3,w5],[w11,w25,w2,w0,w3,w5],[w11,w23,w1,w0,w3,w5],[w11,w14,w2,w0,w3,w5],[w11,w1,w15,w0,w3,w5],[w11,w1,w2,w0,w3,w5,w20],[w11,w1,w2,w0,w12,w5],[w31,w28,w1,w0,w3,w5],[w31,w33,w1,w0,w3,w5],[w31,w25,w2,w0,w3,w5],[w31,w23,w1,w0,w3,w5],[w31,w14,w2,w0,w3,w5],[w31,w1,w15,w0,w3,w5],[w31,w1,w2,w0,w3,w5],[w31,w1,w2,w0,w3,w5,w21],[w28,w14,w0,w3,w5],[w28,w1,w0,w3,w12,w5],[w28,w1,w0,w3,w5,w20],[w28,w1,w0,w3,w5,w21],[w33,w25,w0,w3,w5],[w33,w14,w0,w3,w5],[w33,w1,w0,w3,w12,w5],[w33,w1,w0,w3,w5,w20],[w33,w1,w0,w3,w5,w21],[w25,w15,w0,w3,w5],[w25,w2,w0,w3,w12,w5],[w25,w2,w0,w3,w5,w20],[w25,w2,w0,w3,w5,w21],[w23,w14,w0,w3,w5],[w23,w62,w0,w3,w5],[w23,w1,w0,w3,w12,w5],[w23,w1,w0,w3,w5,w20],[w23,w1,w0,w3,w5,w21],[w14,w15,w0,w3,w5],[w14,w2,w0,w3,w12,w5],[w14,w2,w0,w3,w5],[w14,w2,w0,w3,w5,w20],[w14,w2,w0,w3,w5,w21],[w14,w2,w3,w12,w5],[w1,w15,w0,w3,w12,w5],[w1,w15,w0,w3,w5,w20],[w1,w15,w0,w3,w5,w21],[w1,w15,w3,w12,w5],[w1,w2,w37,w0,w3,w5,w21],[w1,w2,w37,w3,w5,w20],[w1,w2,w0,w3,w5,w20],[w1,w2,w0,w3,w5,w20,w21],[w1,w2,w3,w12,w5,w20],[w87,w1,w2,w0,w3,w5,w21],[w19,w1,w2,w0,w3,w12,w5],[w19,w1,w2,w0,w3,w5],[w11,w1,w2,w88,w0,w3,w5],[w11,w1,w2,w0,w54,w3,w5],[w60,w1,w2,w0,w3,w5],[w31,w96,w2,w0,w3,w5],[w31,w1,0xc0c0ccccc0c0cccc,w0,w3,w5],[w31,w1,0xcfcfcccccfcfcccc,w0,w3,w5],[w31,0xafafaaaaafafaaaa,w2,w0,w3,w5],[w39,w1,w2,w0,w3,w5],[w39,w1,w2,w0,w3,w5,w21],[w90,w14,w0,w3,w5],[0x2a2a2a2a2a2a2a2a,w1,w0,w3,w5],[w65,w1,w0,w3,w12,w5],[0x3333303033333030,w1,w0,w3,w5,w20],[w41,w2,w0,w3,w12,w5],[0x5555505055555050,w2,w0,w3,w5,w20],[w55,w14,w2,w0,w3,w5],[w55,w1,w2,w0,w3,w5],[w61,w1,w0,w3,w5],[w91,w14,w0,w3,w5],[0x8a8a8a8a8a8a8a8a,w1,w0,w3,w5],[w14,w2,w0,w3,w5,w49],[w96,w2,w0,w3,w5],[w53,w2,w0,w3,w12,w5],[w53,w2,w0,w3,w5],[w97,w2,w0,w3,w5],[w97,w2,w0,w3,w5,w20],[w1,w48,w0,w3,w12,w5],[w1,w82,w0,w3,w5,w20],[w1,w2,w81,w0,w3,w5,w21],[w1,w2,w0,w54,w3,w5],[w1,w2,w0,w3,w47,w5],[w1,w2,w0,w3,0xff0f0000ff0f0000,w5],[w1,w2,w0,w3,w66,w5],[w1,w2,w0,w3,w92,w5],[w1,w2,w0,w3,w30,w12,w5],[w1,w2,w0,w3,w30,w5],[w1,w2,w0,w3,w93,w5],[w1,w2,w0,w3,w5,0xffff00aaffff00aa],[w1,w2,w0,w3,w5,0xffff00f0ffff00f0],[w1,w2,w0,w3,w5,w49],[w1,w2,w0,w3,w5,w21,w42],[w1,w2,w0,w47,w5],[w1,w35,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 91) (nx := s13_x_5) (decHints s13_P 1672 [0xfb6b2b9b68b662e1,0x6001e5661e04e311,0x2b442b2b0066220e,0xbcb62e50e62e302b,0x50552525505055b,0x51b336b0e345455,0xb31e105fe02200fe,0xe061f601b8c661a,0x1b0e4b4d2e66d2e6,0x55b0114e01b7d01b,0x668c1b0e41e22e05,0xe108fe071f3e1be0,0x9e01e10afe019e01,0x3366551e10afe01,0xe23e2b000e32e23e,0x8d3e160681f00e10,0x505e7116110c0e61,0x77c2c0e713e72b05,0x605500442e6772b7,0x5c2c3c6610e60e7b,0x2665e17b7b67b7b,0x16619d3e160691f0,0x8b05507e16119c61,0xe1ac16c70e163e1,0x3c3e19b05507e18b,0x119b0e11c14c1177,0x1e716bcc71611b66,0xc1100ab6b00bdad4,0x1ddcd5c1ac6c10c9,0xccc11fded7c11c4c,0x230f20f10f6b00f8,0x16a1f1060e05e42e,0x2b1f2b2b000e66e2,0x660555e04e30e02e,0x57e04e30e02e4c1f,0x1f1060e05e22e405,0xf05000e6008e216d,0xe34e04e30e02e4e1,0x4e3f1f050e02e202,0xea51e02e202e36e0,0x556e00eeb0e50e00,0xee05dde05b1773b0,0xf3e01e11e06e102f,0xe26e0111e25e012,0xb60c10e0dc0e11e0,0xe23e022f3e0640fb,0xb10e61e0dc224e02,0x2e132f0e10050f1b,0xe160f0bb02e13b3b,0xc7fc714fe0110e60,0x11e71e01e70cfe02,0xe26e00e70e10e02e,0x70f52b7c70e01e52,0xe3225e0f1f52e05,0x7fc2e71e1004e300,0x110e2b77330521e,0xd10e0ec2e02d10fe,0xd00e10e011e03c11,0xc7b0e01e52e47e02,0xe1f54e0580f565,0x4e3000e3445e0ec,0x40fc1d3e3b10e3b0,0x110e67b7b3305440,0xe142f6e1ae00dde0,0x23e10cfe01e11e03,0x2111e46e07e14e02,0x3d0e11e20225e01e,0x9e0690fcb69c10e0,0xe03d222e022002e4,0xe100a0f1cb10e61,0x3b3b113b3b2e152f,0xe1b0f0cb23b3b2e1,0xe01e10efe0110e60,0xe73e17b7b4e01e11,0x50500e15e42e02,0xffe05c0f562f6c1,0xc1f52e01e11e01e1,0x1004e3000e3445e0,0x1330504e72e17b0e,0xe7ce17bde18b18b1,0x15d0f572fac2e104,0x2e0774e25e02d05e,0xf582f4c1e30500e1,0xf54e23e0ec3e05e0,0xd0e1004e3000e3b1,0xb11330505e172e11,0x79e192f01fe19b19,0xf0f5a2f1c2e103e1,0xf1e6b2f4220e0635,0xb4ba57e29e061f13,0x3b1001e4b0e50e04,0xd1b1b4b4bbc15071,0x5544511505500dc3,0x1e562e3cc1e31150,0xb1b01f0334d00511,0xf21f11fd0f5b5b01,0x205510f541f31ff0,0xe051f1e5b0044002,0xc0f40f90f551b1b0,0xf0e1b5570fe0f80f,0x66bd1ab66530f20,0x440022016bad7161,0xfa0f1b1b4b4b4e3,0x772b2b1e23bc3e35,0x2e20555e04e30e0,0xe40555e04e30e40e,0x4555e44e30e07662,0x55e24e30e21e41e0,0x50e450e050e25525,0x360fb0f0e5b4e300,0x1f501773bfb37d4e,0xe1c2fee05d3e0fb0,0x5e10dfe21e11e06,0x70e10e413e41e11e,0xe41e52e42e71e40e,0xe44e0541f52bfd70,0x4e3440e32e4750,0xe292f20e10e213e2,0xf56dd30e21e52e47,0xe3445e2002e2521,0x14e03e4db004e322,0x113e0db2e0d2f5e,0xe14e01e4003e6110,0x4fe0114e04e242f5,0x52f16e24e06e20d0,0x2f6e1ee00d3e09d1,0x9fe21e11e03e1d,0xc2f1e01e16e24e,0x11447e0db0db2e1,0x1e07e118fe05e13e,0xe02e51e76e01e122,0x8fe0511f5e2fcd10,0x11e01e112fe01e11,0xe3755e0222e01e,0x11e26e03e1004e30,0xed10e03e30e41e01,0x442e27e0531f5f2f,0xf003f5004e3000e3,0x5252550505581f91,0x4b661e3454550505,0xb4d1b0efe01b1b3e,0x46e06e21b1b33ab1,0x366330e00e34e00e,0xe3020e3a1fd1f03e,0xe5b2e66d5e3041,0xe60e00e63e071f0,0xf72f5e18e00e71e0,0x31b1b2bf2fa2f6e2,0xe662f66551b00f03,0x56600e5b3e2b82f2,0x2f06fe0552e5b1e6,0x4fe00eeb0e60e0b,0x2f3e03e304fe05e1,0x48e22e0221e00e20,0x3f713b6e13e0114,0x1b18fe01b1bbc6b5,0xae25d8e0ab51f23f,0x10e022f2e012fee0,0x8d132f]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
theorem s13_n_6 : 108 = s13_d_6.length := rfl
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := [[w94,w1,w2,w0,w3,w5],[w43,w1,w2,w0,w3,w5],[w95,w1,w2,w0,w3,w5],[w67,w1,w2,w0,w3,w5],[w11,w1,w2,w0,w3,w5],[0xa0a0a0a0a0a0a0a,w1,w2,w0,w3,w5],[w31,w1,w2,w0,w3,w5],[w28,w1,w0,w3,w5],[w33,w1,w0,w3,w5],[w25,w2,w0,w3,w5],[w23,w1,w0,w3,w5],[w14,w1,w2,w0,w3,w5],[w14,w2,w0,w3,w5],[w62,w1,w2,w0,w3,w5],[w1,w15,w0,w3,w5],[w1,w2,w37,w0,w3,w5],[w1,w2,w0,w3,w12,w5],[w1,w2,w0,w3,w5,w20],[w1,w2,w0,w3,w5,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 108) (nx := s13_x_6) (decHints s13_P 744 [0xe0bb04e84e104fe0,0xfe01e104fe087e16,0xf00991e053f43f05,0x1bcb6e0fb12fe0a0,0x3f1e103fe0db1b8c,0x8ee00c0e073f0e06,0x903fe01e108fe02e,0xc6e093f0e083f0e0,0x3c00101fe07cde02,0x71e12626111e90e0,0xf9b6a3f02f06111e,0x5c11ac11e96b90a1,0x10e62e16c6164c11,0x990e2b2e19c7171c,0x6b9966dbcc60e9bc,0xb2e0a2e0fd0e00e9,0x14fe200225e13e00,0x8c1f2001e11e01e1,0x2f40012f092f0228,0x8b50b0bd2f044aa4,0xeb9b5b3f3ebeba0f,0xec00dc002d1e0eb,0xe00d22e60201d0e,0xb5001e32e2b040fc,0xea0e0b635d6cb008,0x2bb9e84d25eac3f2,0x16d1dc07d01001f2,0x5ea0e0bf1f2ea5c,0x22022e730f0e010f,0x70f7fc040f07020f,0x41f07e8fd5e89c7,0xf44040404030f0e,0x90f7b1d021f07b08,0xb03f2e0b0ea6c7b,0xd0f110c5e8c0f05e,0x2d0e0f01011f01e8,0xa2e00b3e0ac1f0f1,0xf2f0e0d3f5e15e0,0x1887e04d2e0c0f0e,0x11e01e1ee200227e,0x18800d1f00b2f01e,0xe031f0a2f032f2e,0xcd51f44042e110f,0x4c19d1ec0dd012c,0xe0d0f00e84e104fe,0xf1e0b1e107fe088e,0x2e141f0e031f0071,0xaded07e0baa2202,0x1c100f10d0bd017c,0x3d0010e0e3f26fe0,0x65b8d61e050f3e0,0xcd51f0e101f0011f,0x2f0e101e980f0100,0x208e2f220022e1f2,0x120f0100aded1220,0x440bf3f000e941,0x10990e4040a62f44,0xe90033fb0b0f502e,0xfc2fab514f04fbc2,0xd007d00e0f09b581,0x2020202021f0e0d,0x82f22002213f23f0,0x40404040f0e0bd08,0xf4400440b24f0040,0xf0053c0b0f33a72,0x360f38b3d58b5005,0x1f34b4bab54b4bcc,0x9d116d11f0f10e0b,0x3b13b2e190f3b13b,0xf13b3b113b3b11,0x77117172e170f717,0xd8c60f8d0e90e711,0x1f061fab44f034f5,0xe16b996b3e952f9]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
theorem s13_n_7 : 19 = s13_d_7.length := rfl
set_option maxRecDepth 16384 in
def s13_d_8 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 19) (nx := s13_x_7) (decHints s13_P 46 [0xb83c7c0b8caa2c0b,0xb86b85c89b890c8d,0xba0ba0bfba0ba9c0,0xb4c6c9abac9a0ba0,0xbb91c9cb8]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := toC16 s13_d_8
set_option maxRecDepth 16384 in
theorem s13_n_8 : 1 = s13_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def stop_T : Nat := 3674654713160031774
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14),(4,10,26),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[3,4,1,0,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(4294967295,9,[3,4,1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,9,10,11,12,14,17,18,19,20,25,28,33,34,35,36,37,38,39,41,42,43,44,45,46,47,49,50,51,52,53,54,55,57,60,61],[0,5,6,7,8,13,15,16,21,22,23,24,26,27,29,30,31,32,40,48,56,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,16,512,1024,2048,4096,16384,131072,262144,524288,1048576,33554432,268435456,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,32,64,128,256,8192,32768,65536,2097152,4194304,8388608,16777216,67108864,134217728,536870912,1073741824,2147483648,4294967296,1099511627776,281474976710656,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w1,w2,w0,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [208864]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s14_T : Nat := 782213299694140122
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (858993459,6,[0,3,2,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(858993459,6,[0,3,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,6,7,9,11,12,13,14,15,17,19,20,22,23,25,27],[0,2,5,8,10,16,18,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,4194304,8388608,33554432,134217728]
def s14_QM : List Nat := [1,4,32,256,1024,65536,262144,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_6 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [143328]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 772942080207620794
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,128,512,2048]
def s15_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9870352142957185274
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9262356915991249034
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,128,32768]
def s17_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s17_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9259681804200247178
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (2863311530,4,[4,3,2,1],true) := mkSlice (w := 1) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(2863311530,4,[4,3,2,1],true),(3435973836,4,[0,2,3,4],false),(16711935,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,8,9,10,11,12,13,14,15,23,31],[0,2,4,5,6,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,256,512,1024,2048,4096,8192,16384,32768,8388608,2147483648]
def s18_QM : List Nat := [1,4,16,32,64,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0,3,1,4,2]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w1,w15,w0,w3,w5],[w1,w2,w0,w5,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 2 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
def s18_d_5 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 2) (nx := s18_x_4) (decHints s18_P 6 [0x43211e0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 53128109808730044
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(1431655765,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s19_s_0
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,7,8,9,10,11,12,13,15,18,19,20,21,23],[0,1,6,14,16,17,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,128,256,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,8388608]
def s19_QM : List Nat := [1,2,64,16384,65536,131072,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_6 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [118752]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
theorem s19_n_6 : 1 = s19_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 49465636575755452
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(1431655765,6,[1,3,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,16,17,18,19,21,23],[0,1,6,8,9,14,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s20_QM : List Nat := [1,2,64,256,512,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s20_d_6 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
theorem s20_n_6 : 1 = s20_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 781949416903412442
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (255,4,[1,0,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(255,4,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,6,7,9,11],[0,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,64,128,512,2048]
def s21_QM : List Nat := [1,4,32,256,1024,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s21_d_4 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1504]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
theorem s21_n_4 : 1 = s21_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 52918103087775932
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (255,4,[0,1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,128]
def s22_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2016]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12317344915006685168
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(1431655765,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s23_s_0
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,27,29,31],[0,1,2,3,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,4,8,1048576,16777216,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s23_d_6 : List (List Nat) := [[w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [143328]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
theorem s23_n_6 : 1 = s23_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def cap_T : Nat := 3674654713160031774
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[2,5,1,3,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,4,3,0,5],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (219043332147,4,[5,0,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (4294967295,9,[3,4,1,0,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (18374966859414961920,7,[5,0,2,1,4],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (18446462603027742720,7,[5,0,2,3,1],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (13889313184910721216,4,[5,0,3,4],false) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (56075093029632,4,[5,0,2],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,5,1,3],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (365072220245,4,[5,1,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,3,4],false) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (17361376567555522560,4,[1,3,0,5],true) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (14355223815585792,4,[5,0,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (23925373025976320,4,[5,1,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (18374686483949813760,5,[5,0,2,1],false) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (281470681808895,7,[5,3,1,0,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (3674937296789962752,4,[5,0,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (65535,6,[3,1,0,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(6148914691236517205,7,[2,5,1,3,4],false),(17361641481138401520,6,[1,4,3,0,5],true),(219043332147,4,[5,0,2],false),(4294967295,9,[3,4,1,0,2],false),(18374966859414961920,7,[5,0,2,1,4],false),(18446462603027742720,7,[5,0,2,3,1],false),(13889313184910721216,4,[5,0,3,4],false),(56075093029632,4,[5,0,2],false),(6148820867675914240,5,[2,5,1,3],false),(365072220245,4,[5,1,2],false),(252641280,3,[0,1,3],false),(4629771061636907072,3,[5,3,4],false),(251662080,3,[0,1,4],false),(17361376567555522560,4,[1,3,0,5],true),(14355223815585792,4,[5,0,2],false),(23925373025976320,4,[5,1,2],false),(18374686483949813760,5,[5,0,2,1],false),(281470681808895,7,[5,3,1,0,2],false),(3674937296789962752,4,[5,0,2],false),(65535,6,[3,1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,2,3)]),(3,[(0,0,2),(0,2,3),(1,4,6)]),(0,[(0,2,4)]),(3,[(0,1,2),(0,2,3),(1,4,6)]),(3,[(0,2,3),(1,4,5)]),(0,[(0,3,4)]),(3,[(0,0,1),(0,2,3),(1,4,6)]),(4,[]),(5,[]),(3,[(0,2,3)]),(3,[(0,2,3),(1,2,3)]),(3,[(0,2,3),(0,0,2),(1,2,3)]),(6,[]),(3,[(0,2,3),(1,2,4)]),(0,[(1,0,2)]),(3,[(0,2,3),(0,0,2)]),(3,[(0,2,3),(0,1,2)]),(7,[]),(8,[]),(3,[(0,2,3),(0,0,1)]),(5,[(1,1,4)]),(3,[(0,3,4),(1,2,3)]),(9,[]),(3,[(0,3,4),(0,0,2),(1,2,3)]),(3,[(0,3,4),(0,1,2),(1,2,3)]),(3,[(0,3,4),(1,2,3),(0,0,6)]),(3,[(0,3,4),(1,2,3),(0,1,6)]),(3,[(0,3,4),(1,2,3),(0,0,1)]),(1,[(0,1,2)]),(10,[]),(3,[(1,2,3),(1,1,3)]),(3,[(1,2,3),(1,3,4)]),(3,[(0,0,2),(1,2,3),(1,3,4)]),(3,[(0,1,2),(1,2,3),(1,3,4)]),(0,[(0,0,2)]),(3,[(1,3,4),(1,2,3),(0,4,6)]),(3,[(0,2,4),(1,3,5)]),(3,[(1,3,4),(1,2,3),(0,0,6)]),(3,[(1,3,4),(1,2,3),(0,1,6)]),(3,[(1,3,4),(0,0,1)]),(3,[(0,0,3),(1,2,3)]),(3,[(0,0,3),(0,0,2),(1,2,3)]),(11,[]),(3,[(0,0,3),(0,1,2),(1,2,3)]),(3,[(1,2,3),(1,0,3)]),(12,[]),(3,[(1,2,3),(0,0,1),(1,0,3)]),(3,[(1,2,3),(1,0,3),(0,1,6)]),(13,[]),(14,[]),(3,[(0,0,2),(1,2,3),(1,1,3)]),(3,[(0,1,2),(1,2,3),(1,1,3)]),(3,[(0,0,1),(0,1,2),(1,3,6)]),(3,[(1,2,3),(0,1,5),(1,1,3)]),(3,[(1,2,3),(0,1,2),(1,3,6)]),(3,[(0,1,2),(1,3,5)]),(3,[(1,2,3),(1,1,3),(0,4,6)]),(3,[(1,2,3)]),(3,[(0,2,4),(1,2,3)]),(3,[(0,2,4),(0,0,2),(1,2,3)]),(3,[(0,2,4),(0,1,2),(1,2,3)]),(3,[(1,2,3),(1,2,4)]),(3,[(1,2,3),(0,0,1),(0,2,6)]),(3,[(0,0,2),(1,2,3),(0,0,1)]),(3,[(0,0,2),(1,2,3),(1,2,4)]),(3,[(0,0,2),(0,1,5),(1,2,3)]),(3,[(0,1,2),(1,2,3),(1,2,4)]),(3,[(1,2,3),(1,2,4),(0,0,6)]),(3,[(1,2,3),(1,2,4),(0,1,6)]),(3,[(1,2,4),(0,0,1)]),(3,[(0,0,2),(1,2,3)]),(3,[(0,0,2),(1,2,3),(1,0,2)]),(3,[(0,0,2),(0,1,2),(1,2,3)]),(15,[]),(3,[(0,0,2),(1,2,3),(1,4,6)]),(3,[(0,0,2),(1,2,3),(0,1,6)]),(3,[(0,0,2),(1,2,3),(1,0,6)]),(3,[(0,0,2),(1,2,3),(1,0,4)]),(3,[(0,0,2),(0,3,5),(1,2,3)]),(3,[(0,0,2),(1,2,3),(1,4,5)]),(3,[(0,0,2),(1,2,3),(0,4,6)]),(3,[(0,0,2),(1,2,3),(0,4,6),(1,4,6)]),(3,[(1,2,3),(1,0,2)]),(3,[(0,1,2),(1,2,3),(1,0,2)]),(3,[(1,2,3),(1,0,2),(0,1,6)]),(3,[(0,1,2),(1,2,3)]),(3,[(0,1,2),(1,2,3),(1,1,2)]),(3,[(0,1,2),(1,2,3),(1,4,6)]),(3,[(0,1,2),(1,2,3),(0,0,6)]),(3,[(0,1,2),(1,2,3),(1,1,6)]),(3,[(0,1,2),(1,2,3),(1,1,4)]),(3,[(0,1,2),(1,2,3),(1,4,5)]),(3,[(0,1,2),(1,2,3),(0,4,6)]),(3,[(0,1,2),(1,2,3),(0,4,6),(1,4,6)]),(3,[(0,1,2),(1,2,3),(1,0,6)]),(3,[(0,1,2),(1,2,3),(1,0,4)]),(3,[(1,2,3),(1,1,2)]),(3,[(1,2,3),(1,1,2),(0,0,6)]),(3,[(1,2,3),(0,4,5)]),(3,[(1,2,3),(0,4,5),(1,4,5)]),(3,[(0,0,1),(1,2,3),(0,5,6)]),(3,[(0,0,1),(1,0,1),(1,2,3),(0,0,7)]),(3,[(0,0,1),(1,2,3),(0,5,6),(0,0,6)]),(3,[(0,0,1),(0,1,2),(1,3,6),(0,1,7)]),(16,[]),(3,[(1,2,3),(1,4,5)]),(3,[(1,2,3),(0,0,5),(1,4,5)]),(3,[(1,2,3),(0,1,5),(1,4,5)]),(3,[(1,2,3),(1,4,5),(0,0,6)]),(3,[(1,2,3),(1,4,5),(0,1,6)]),(3,[(0,0,1),(1,2,3),(1,4,6)]),(17,[]),(3,[(1,2,3),(0,0,5)]),(3,[(1,2,3),(0,0,5),(0,0,1)]),(3,[(1,2,3),(0,0,5),(0,1,6)]),(3,[(1,2,3),(0,0,5),(0,1,5)]),(3,[(1,2,3),(1,0,5)]),(3,[(1,2,3),(1,0,5),(0,1,6)]),(3,[(1,2,3),(0,1,5)]),(3,[(1,2,3),(0,1,5),(1,3,6)]),(3,[(1,2,3),(1,1,5)]),(3,[(1,2,3),(1,1,5),(0,0,6)]),(3,[(1,2,3),(0,0,4)]),(3,[(0,0,4),(1,2,3),(1,5,6)]),(3,[(1,2,3),(0,0,4),(0,0,1)]),(3,[(1,2,3),(1,0,4)]),(3,[(1,2,3),(1,0,4),(0,2,6)]),(3,[(1,2,3),(1,0,4),(0,1,6)]),(3,[(1,2,3),(0,1,4),(1,3,6)]),(3,[(1,2,3),(0,1,4)]),(3,[(0,1,4),(1,2,3),(1,5,6)]),(3,[(1,2,3),(1,1,4)]),(3,[(1,2,3),(1,1,4),(0,2,6)]),(3,[(1,2,3),(1,1,4),(0,0,6)]),(18,[]),(3,[(1,2,3),(0,0,1)]),(3,[(1,2,3),(1,0,1)]),(3,[(0,0,2),(0,0,1),(0,3,4),(1,2,7)]),(3,[(0,0,2),(0,3,4),(1,2,6)]),(3,[(0,1,2),(0,0,1),(0,3,4),(1,2,7)]),(3,[(0,1,2),(0,3,4),(1,2,6)]),(3,[(0,0,1),(0,3,4),(1,2,6),(0,0,7)]),(3,[(0,3,4),(1,2,5),(0,0,6)]),(3,[(0,0,1),(0,3,4),(1,2,6),(0,1,7)]),(3,[(0,3,4),(1,2,5),(0,1,6)]),(3,[(0,3,4),(1,2,5)]),(3,[(0,0,1),(0,3,4),(1,2,6)]),(3,[(0,3,4)]),(3,[(0,3,4),(1,3,4)]),(3,[(0,3,4),(0,0,2),(1,3,4)]),(3,[(0,3,4),(0,1,2),(1,3,4)]),(3,[(0,3,4),(1,2,4)]),(3,[(0,3,4),(0,0,2)]),(3,[(0,3,4),(0,1,2)]),(3,[(0,3,4),(0,0,1)]),(3,[(1,3,4),(1,0,3)]),(3,[(1,3,4),(0,0,1),(1,0,3)]),(3,[(1,3,4),(1,0,3),(0,1,6)]),(3,[(1,3,4),(1,1,3)]),(3,[(1,3,4)]),(3,[(0,2,4),(1,3,4)]),(3,[(1,3,4),(0,2,5)]),(3,[(0,0,1),(1,3,4),(0,2,6)]),(3,[(0,0,2),(1,3,4)]),(3,[(1,3,4),(0,0,1),(0,2,6)]),(3,[(0,0,2),(1,3,4),(0,0,1)]),(3,[(0,0,2),(1,3,4),(1,5,6)]),(3,[(0,0,2),(0,1,5),(1,3,4)]),(3,[(0,0,2),(0,1,2),(1,3,4)]),(3,[(1,3,4),(1,0,2)]),(4,[(1,1,2)]),(3,[(1,3,4),(1,0,2),(0,1,6)]),(3,[(1,3,4),(0,1,2),(1,3,6)]),(3,[(0,1,2),(1,3,4)]),(3,[(0,1,2),(1,3,4),(1,5,6)]),(3,[(1,3,4),(1,1,2)]),(3,[(1,3,4),(1,1,2),(0,0,6)]),(3,[(0,0,4),(1,3,4)]),(3,[(0,0,4),(1,3,4),(0,0,1)]),(3,[(0,1,4),(1,3,4)]),(3,[(1,3,4),(0,0,5)]),(3,[(1,3,4),(0,0,5),(0,0,1)]),(3,[(1,3,4),(0,1,5)]),(3,[(0,0,1),(1,2,5)]),(3,[(1,3,4),(1,0,1)]),(3,[(0,0,2),(0,0,1),(0,0,3),(1,2,7)]),(3,[(0,0,2),(0,0,3),(1,2,6)]),(3,[(0,1,2),(0,0,1),(0,0,3),(1,2,7)]),(3,[(0,1,2),(0,0,3),(1,2,6)]),(3,[(0,0,3),(1,2,5)]),(3,[(0,0,3)]),(3,[(0,0,3),(1,2,4)]),(3,[(0,0,3),(0,0,2)]),(3,[(0,0,3),(0,1,2)]),(3,[(0,0,3),(0,0,1)]),(3,[(1,0,3)]),(3,[(1,2,4),(1,0,3)]),(3,[(1,0,3),(1,2,4),(0,0,6)]),(3,[(1,0,3),(1,2,4),(0,5,6)]),(3,[(0,0,1),(1,0,3),(1,2,4),(0,6,7)]),(3,[(1,2,4),(0,0,1),(1,0,3)]),(3,[(1,2,4),(1,0,3),(0,1,6)]),(3,[(1,0,3),(0,0,1),(0,2,6)]),(3,[(0,0,2),(1,0,3)]),(3,[(0,0,2),(0,0,1),(1,0,3),(0,1,7)]),(3,[(0,0,2),(1,0,3),(0,1,6)]),(3,[(1,0,3),(0,2,5)]),(3,[(0,0,1),(1,0,3),(0,2,6)]),(3,[(0,1,2),(1,0,3)]),(3,[(1,0,3),(0,4,5)]),(3,[(0,0,1),(1,0,3),(0,4,6)]),(3,[(0,0,1),(1,0,3)]),(3,[(1,0,3),(0,1,5)]),(3,[(0,0,2),(0,0,1),(0,1,3),(1,2,7)]),(3,[(0,0,2),(0,1,3),(1,2,6)]),(3,[(0,1,3),(1,2,5),(0,0,6)]),(3,[(0,1,3),(1,2,5)]),(3,[(0,1,3)]),(3,[(0,1,3),(1,2,4)]),(3,[(0,1,3),(0,0,2)]),(3,[(1,1,3)]),(3,[(0,0,2),(1,1,3)]),(3,[(0,1,2),(1,1,3)]),(3,[(1,1,3),(0,2,5)]),(3,[(1,1,3),(0,4,5)]),(3,[(0,0,1),(1,1,3)]),(3,[(0,0,1),(0,0,3),(1,5,6)]),(3,[(1,1,3),(0,0,5)]),(3,[]),(3,[(0,0,2),(0,2,4),(1,3,6)]),(3,[(0,1,2),(0,2,4),(1,3,6)]),(3,[(0,0,1),(0,2,4),(1,3,6)]),(3,[(0,2,4)]),(3,[(0,0,2),(0,4,5)]),(3,[(0,0,1),(0,0,2),(0,4,6)]),(3,[(0,2,4),(1,2,4)]),(3,[(0,2,4),(0,0,2)]),(3,[(0,2,4),(0,1,2)]),(3,[(0,2,4),(0,0,1)]),(3,[(1,2,4),(0,3,5)]),(3,[(0,0,1),(1,2,4),(0,3,6)]),(3,[(1,2,4)]),(3,[(0,0,1),(0,0,2),(1,3,6)]),(3,[(1,2,4),(0,0,1),(0,2,6)]),(3,[(0,0,2),(1,2,4)]),(3,[(0,0,2),(1,2,4),(0,0,1)]),(3,[(0,0,1),(0,2,5),(0,0,2),(1,3,7)]),(3,[(0,0,2),(0,1,5),(1,2,4)]),(3,[(0,0,2),(0,0,1),(1,2,4),(0,1,7)]),(3,[(0,0,2),(1,2,4),(0,1,6)]),(3,[(1,2,4),(0,1,2),(1,3,6)]),(3,[(0,1,2),(1,2,4)]),(3,[(0,1,2),(0,0,1),(1,2,4),(0,0,7)]),(3,[(0,1,2),(1,2,4),(0,0,6)]),(3,[(0,0,1),(0,0,4),(1,3,6)]),(3,[(0,0,4),(1,2,4)]),(3,[(0,0,4),(1,2,4),(0,0,1)]),(3,[(1,2,4),(0,0,5),(1,3,6)]),(3,[(0,0,1),(1,2,4),(0,0,6),(1,3,7)]),(3,[(0,0,1),(1,2,4),(0,5,6)]),(3,[(1,2,4),(0,0,5)]),(3,[(1,2,4),(0,0,5),(0,0,1)]),(3,[(1,2,4),(0,0,5),(0,1,6),(1,3,6)]),(3,[(1,2,4),(0,0,5),(0,1,6)]),(3,[(1,2,4),(0,1,5)]),(3,[(0,0,2),(1,3,5)]),(3,[(0,0,2)]),(3,[(0,0,2),(0,1,5),(1,4,5)]),(3,[(0,0,2),(1,4,5)]),(3,[(0,0,2),(1,4,5),(0,0,1)]),(3,[(0,0,2),(0,1,5)]),(3,[(0,0,4),(0,0,1),(0,2,6)]),(3,[(0,0,2),(1,0,2)]),(3,[(0,0,2),(0,0,1),(1,0,2),(0,1,7)]),(3,[(0,0,2),(1,0,2),(0,1,6)]),(3,[(0,0,2),(0,1,2)]),(3,[(0,0,4),(0,0,2)]),(3,[(0,0,2),(1,0,4)]),(3,[(0,0,2),(0,0,1),(1,0,4),(0,1,7)]),(3,[(0,0,2),(1,0,4),(0,1,6)]),(3,[(0,0,2),(0,0,1)]),(3,[(0,0,1),(1,0,1),(0,0,2),(1,5,7)]),(3,[(0,0,1),(0,0,2),(1,5,6)]),(3,[(0,0,2),(0,0,1),(1,2,6)]),(3,[(0,0,2),(1,0,1)]),(3,[(0,0,2),(0,3,5)]),(3,[(0,0,2),(0,1,5),(1,3,5)]),(3,[(0,0,2),(0,0,1),(1,3,5),(0,1,7)]),(3,[(0,0,2),(1,3,5),(0,1,6)]),(3,[(0,0,2),(0,4,5),(0,1,5)]),(3,[(0,0,2),(0,0,1),(1,4,5),(0,1,7)]),(3,[(0,0,2),(1,4,5),(0,1,6)]),(3,[(0,0,2),(0,0,1),(0,1,5),(1,3,7)]),(3,[(0,0,2),(0,1,5),(1,3,6)]),(3,[(0,0,2),(0,0,1),(0,1,5),(1,4,7)]),(3,[(0,0,2),(0,1,5),(1,4,6)]),(19,[(0,0,1)]),(3,[(0,0,2),(1,1,5)]),(3,[(0,0,2),(1,1,2)]),(3,[(0,0,2),(1,1,4),(0,5,6)]),(3,[(0,0,2),(1,1,4)]),(3,[(1,0,2)]),(3,[(0,1,2),(1,0,2)]),(3,[(1,0,2),(0,4,5),(1,3,6)]),(3,[(1,0,2),(0,4,5)]),(3,[(1,0,2),(0,1,5)]),(3,[(0,1,2),(1,3,5),(1,4,6)]),(3,[(0,1,2)]),(3,[(0,1,2),(1,4,5)]),(3,[(0,1,2),(1,1,2)]),(3,[(0,1,2),(1,1,4)]),(3,[(0,1,2),(0,0,1),(0,0,4),(1,6,7)]),(3,[(0,1,2),(1,1,4),(0,0,6)]),(3,[(0,1,2),(1,0,1)]),(3,[(0,1,2),(0,0,1),(1,4,5),(0,0,7)]),(3,[(0,1,2),(1,4,5),(0,0,6)]),(3,[(0,1,2),(1,0,5)]),(3,[(0,1,2),(0,0,1),(0,0,4),(1,2,7)]),(3,[(0,1,2),(0,0,4),(1,2,6)]),(3,[(0,0,4),(0,1,2)]),(3,[(0,1,2),(1,0,4)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,4,5),(1,3,6)]),(3,[(1,1,2),(0,4,5)]),(3,[(0,0,1),(1,1,2)]),(3,[(1,1,2),(0,0,5)]),(3,[(0,0,4),(1,3,5)]),(3,[(0,0,4)]),(3,[(0,0,4),(1,2,5)]),(3,[(0,0,4),(1,0,4)]),(3,[(0,0,4),(0,0,1)]),(3,[(0,0,1),(0,0,4),(1,5,6)]),(3,[(0,0,4),(0,0,1),(1,4,6)]),(3,[(1,0,4)]),(3,[(1,0,4),(0,2,5),(1,3,6)]),(3,[(1,0,4),(0,2,5)]),(3,[(1,0,4),(0,1,5)]),(3,[(0,1,4),(1,3,5)]),(3,[(0,1,4)]),(3,[(0,1,4),(1,2,5)]),(3,[(0,1,4),(1,1,4)]),(3,[(1,1,4)]),(3,[(1,1,4),(0,2,5),(1,3,6)]),(3,[(1,1,4),(0,2,5)]),(3,[(0,0,1),(1,1,4)]),(3,[(1,1,4),(0,0,5)]),(3,[(0,0,1),(1,3,5)]),(3,[(0,0,1)]),(3,[(0,0,1),(1,4,5)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,2,5)]),(3,[(1,0,1),(0,4,5)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [1581057,3989890,16708554,7123918,16666946,7921985,16666945,3465602,7123790,16700233,7115598,16446410,6861774,16404801,6861646,16404802,16438089,6853454,16708558,1589569,7082308,7090500,1892738,16666948,16700238,1314818,7081988,6823940,1327490,16666956,7913793,16446414,6820164,6819844,16438094,6828356,3989828,7922050,7922049,3989889,3465601,3465537,3465540,16675267,8278337,8319946,8278340,15618369,15659978,15618372,16700236,7717250,3457410,7180609,7704897,7180612,16404804,16471380,3990345,3989825,1847617,7090497,16733524]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[2,1312,2783,25,15,2999,474,690,1528,1076,538,479,695,1292,4507,754],[4723,1321,1,1537,672,544,1804,760,671,1588,3064,4529,887,2848,888,4512],[1336,4745,0,20,2037,2253,4728,2746,3156,4731,1357,3372,666,1552,2618,1141],[3668,3884,2554,4508,2962,2770,10,2834,4515,1274,1215,3519,1869,1319,1735,611],[1210,3,11,1730,675,1140,1129,4377,616,1794,4039,999,5,2920,1653,4724],[3303,4524,1449,1267,4644,1345,1213,1519,21,2738,4593,3823,1191,4740,52,609],[1058,1584,434,4513,1800,882,1407,564,32,31,8,2448,429,4528,499,1013],[1514,1928,4772,493,1578,2232,4759,114,3433,2036,4556,1031,825,627,4,4462],[607,1927,45,994,1276,2250,629,608,2791,1711,1725,2255,1356,621,4144,3928],[1311,1266,3888,4333,2985,1458,3649,681,1712,1535,48,2039,4117,107,1095,51],[808,2034,4519,809,1184,4562,4666,4652,1313,3697,482,4545,1131,2527,4343,1195],[1332,1136,2755,3480,1183,698,823,4649,546,2252,1715,2883,490,4209,1651,1656],[1525,4468,626,2720,4522,2691,3293,2592,27,2174,3805,2231,6,14,480,2719],[554,4467,68,3416,299,9,4104,1291,1186,674,4559,7,3007,73,88,562],[1012,13,66,3481,898,1278,2675,3993,824,1473,3440,435,65,991,2799,18],[115,1790,4479,55,3220,19,1402,706,4463,273,770,3960,2482,2785,4544,3093],[2644,4376,2808,137,3437,3632,1287,1524,1056,28,23]]
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := [([w1,w18,w7,w13,w10,w4],5,2),([w1,w18,w7,w13,w16,w4],5,2),([w1,w18,w13,w10,w3,w4],5,2),([w1,w18,w13,w16,w3,w4],5,2),([w1,w7,w13,w10,w9,w4],5,2),([w1,w7,w13,w16,w9,w4],5,2),([w7,w13,w16,w5,w26,w4],5,2),([w8,w13,w22,w10,w3,w4],5,2),([w8,w13,w22,w16,w3,w4],5,2),([w8,w13,w16,w3,w26,w4],5,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := loopM_ok (cuts := cap_cuts) (D := []) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok (LevelM_nil cap_T) cap_d_7 (decHints cap_H 292 [0xf3a1dfd34df3a1df,0xdf822df3a1df8e4d,0xdf3c1df65f65f3a1,0xbdfdf3dfdf4df9e1,0xe4df9e3df9e1dfdf,0xdf9e9df9e1dfe1f9,0xef3611ef302df3e1,0x6611ef5611ef4611,0xf3df4611ef7611ef,0x8e4df8e4dfd34dfd,0xadf65f9a1df9a1df,0xf3dfdf4df8a1df8a,0x9e3df8a1dfdfbdfd,0x9df8a1dfe1f9e4df,0x11ef302df3e1df8a,0xef5611ef4611ef86,0x4611ef9611ef6611,0xf3a1dfd34df3a1df,0xdf0f4df3a1df822d,0x1df3a1dfba1df3a1,0xf3dfdf4df9e1df3c,0x9e3df9e1dfdfbdfd,0xf3e1df9e9df9e1df,0xdf302df3e1dfbe1d,0xef3611ef0badf9e4,0x7611efb611efa611,0xb3dfa611efc611ef,0x9a1df9a1dfdb3dfd,0xf0f4df8e4df8e4df,0xdfdf4df8a1df8aad,0x3df8a1dfebbdfeb3,0xe1df8a9df8a1df8a,0x302df3e1dfbe1df3,0x8611ef0badf9e4df,0x11efd611efa611ef,0xdfa611efc611ef96,0x2df3a1df8e4df3a1,0x1df65f65f3a1df82,0xe1df3c1df3a1dfbb,0xdf3df9e4df9e3df9,0x4df9e1dfe1f9e4df,0xe1df9e9df9e1dfdf,0x302df3e1dfbf1df3,0x3611ef0cadfdf3df,0x11ef6611ef5611ef,0xdf4611ef4611ef76,0x1df9a1df8e4df8e4,0xf65fd34dfdf3df9a,0xdf9e3df8a1df8aad,0xe1f9e4dfdf3df9e4,0xf8a1dfdf4df8a1df,0xdfbf1df3e1df8a9d,0xadfdf3df302df3e1,0xef5611ef8611ef0c,0x4611ef9611ef6611,0x9e3df8a1df4611ef,0xf8e4dfd34df9e4df,0xa1dfe1f9e4df8e4d,0x9a1df9a1df8a5df8,0xbf0bf8a9df8a1df,0x2df3e1df65f3e1df,0xf65f8badfd34df30,0x711efdbf44f8aad,0x11ef0711ef4611ef,0xe4df8e5df9e1df46,0x9badfd34dfd34df9,0xf822df822df3a1df,0xdf9e9df9e1df9e3d,0x1df3a1df0f4df3a1,0xe1df3c1df3a1dfba,0x302df3e1dfbe1df3,0xa611ef0badf9e4df,0x11ef3611ef1711ef,0x8a1dfa611ef69f27,0xfdb3df9e4df8e5df,0xdf9a1df9badfdb3d,0x1df8a3df8a1df9a1,0xe4df8e4df8a9df8a,0x3e1df8aadf0f4df8,0xf302df3e1dfbe1df,0xfa611ef0badf9e4d,0x9f0711ef0711ef68,0xe5df8a1dfa611ef6,0xdb3dfdb3df9e4df8,0xf8a3df8a1df9badf,0xdf8a1df9a1df9a1d,0x3e1dfbb1df0bf8a9,0x8e4df3d1df0bf0bf,0xf0badf9e4df8e4df,0xfa611ef8aadf0f4d,0xef69f69f0711ef68,42513]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_0 : List EntM := [([w1,w18,w7,w2,w13,w0,w4],6,2),([w1,w18,w7,w2,w0,w16,w4],6,2),([w1,w18,w7,w13,w6,w0,w4],6,2),([w1,w18,w7,w6,w0,w10,w4],6,2),([w1,w18,w7,w6,w0,w16,w4],6,2),([w1,w18,w2,w13,w0,w3,w4],6,2),([w1,w18,w2,w46,w0,w10,w4],6,2),([w1,w18,w2,w0,w16,w3,w4],6,2),([w1,w18,w13,w6,w0,w3,w4],6,2),([w1,w18,w6,w0,w10,w3,w4],6,2),([w1,w18,w6,w0,w16,w3,w4],6,2),([w1,w7,w2,w13,w0,w9,w4],6,2),([w1,w7,w2,w0,w16,w9,w4],6,2),([w1,w7,w13,w6,w0,w9,w4],6,2),([w1,w7,w13,w10,w3,w5,w4],6,2),([w1,w7,w13,w10,w5,w4],6,2),([w1,w7,w13,w16,w3,w5,w4],6,2),([w1,w7,w13,w16,w5,w4],6,2),([w1,w7,w6,w0,w10,w9,w4],6,2),([w1,w7,w6,w0,w16,w9,w4],6,2),([w1,w8,w13,w10,w3,w5,w4],6,2),([w1,w8,w13,w10,w3,w4],6,2),([w1,w8,w13,w16,w3,w5,w4],6,2),([w1,w8,w13,w16,w3,w4],6,2),([w1,w2,w13,w52,w24,w0,w4],6,2),([w1,w2,w13,w52,w0,w3,w4],6,2),([w1,w2,w13,w24,w0,w9,w4],6,2),([w1,w2,w13,w17,w9,w3,w4],6,2),([w1,w2,w13,w10,w9,w3,w4],6,2),([w1,w2,w13,w16,w9,w3,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_0 (decHints cap_H 1361 [0x3f4f4df13f36f13f,0x94f13f94f13f94f1,0x5fc9f04fdc1df94f,0x81f070cdfc9fc9f2,0x3fc3bdf81f81f25f,0x2df83f361df83f38,0xd82df25fe1f79fd0,0xfdbfdbf44fd611ef,0x8f36f78f44f7bf7b,0xf33f94f78f4f4df7,0xbcf72f27adf78f72,0x3f3df72f70cdf04f,0x4f33f72fc3bdf81f,0xe1f79f1cf72fbaf2,0xfdbfdbf44f0811ef,0x6f04f44f69f1811e,0x4f25f94f365f65f3,0x25fc9f04fe1f94f9,0xf81f070cdfc9fc9f,0x79fcbadf81f81f25,0xd02df83f461dfe1f,0x4f2711efd82df25f,0xf04f44f0e7bfdbf4,0xf34af33f65f65f36,0x4fbcf33fe1f94f94,0x1f3f3df33f70cdf0,0xf333f361dfcbadf8,0x3f9df33fbaf24f24,0xf44f2711efe1f79f,0x711ef2811efdbfdb,0x65f65f36f04f44f1,0xf72fe1f94f0bf0bf,0x3df72f70cdf04fbc,0xf461dfcbadf81f3f,0x1f79f1cf72fbaf24,0xdbfdbf44f2711efe,0xf13f44f69f1811ef,0x13f94f13fed13f36,0xdf13f5b1df13f94f,0xfc9f25fc9f04fdc1,0xdf83f383f70cdfc9,0xdf83f5f1df83f561,0x25fe1f1bf81f0d02,0xcc81fd82df25fb4f,0xe7bf44f44fd611ef,0x4f742df742df44f0,0x4f4df3c2f33f65f2,0xdfbcf33fe1f4f4df,0xaf81f24f84adf842,0x1f3c2f33fbaf24f4,0xf3f9df33fe1f81f8,0x1ef2711efe1f9f0d,0x11ef69f3811ef381,0x8f3811ef4811ef28,0xf72f33fed78f36f7,0xf27adf78f274df78,0x72f70cdf04fbcf72,0xaf24f374df24f33f,0x1cf72f2b3df72fb,0xefcce1fe1f1bf81f,0x1811ef44f44f0811,0xc3df44f6711ef69f,0x5fed25fed37c3df7,0x9f8c3dfe1fed65f6,0x8cbdfc9fc9f25fc,0x3f661dfe1f1bf81f,0x5fd02df83f5f1df8,0xc81fd82df25fb4f2,0x5811ef68f2711efc,0xaf33f36f04f68f1e,0xfe1fed65f65fed34,0x1df70cdf04fbcf33,0x74df24f24f333f56,0xf3f3df33fbaf24f3,0x1f1bf81f03f9df33,0xf68f2711efcce1fe,0xef1711ef2811ef68,0xc3df7c3df68f6711,0xfed65f65f0bf0bf7,0xbdf8c3dfbcf72fe1,0xf374df24f661df8c,0x72f2b3df72fbaf24,0xe1fe1f1bf81f01cf,0xef68f68f2711efcc,0x68f6711ef69f1811,0x3f94f13f4f4df13f,0x1df94f94f13f94f1,0x5f81f0dc1df13f5c,0xbdf81f04f81f81f2,0x3f761df83f383fc3,0x4fd02df83f502df8,0x2df25fe1f7afc9f0,0xadf04fd82df25f58,0xbfdbfdbfd611efac,0x4df78f44f44f7bf7,0x8f72f33f94f78f4f,0xf72f27adf78f36f7,0xbdf81f04f81f3f3d,0x4f04f24f33f72fc3,0x1cf72fbcf72fbaf2,0xadfe1fe1f7af04f0,0xefdbfdbf0811efac,0x65f44f44f69f1811,0x94f94f25f94f365f,0x1f8c7dfe1f94f36f,0x81f04f81f81f25f8,0x1f7afc9f04fcbadf,0x3f502df83f861dfe,0x5f582df25fd02df8,0xefacadf04fd82df2,0xf44f0e7bfdbf2711,0x13f4af13fed13f44,0xdf13f5b1df13f94f,0xdf33fdc1df13fdb1,0x788df04f561dfa34,0x4dfc34df33fcbcdf,0x83f3f9df33fbcfc3,0x83fdf1df83f5f1df,0xe1f04f761dfd02df,0xd611ef2cadf04fcc,0xf1711ef0711efdbf,0x3f81f44f44f6711e,0xf94f94f846df13f1,0x4f94f4af13f13f33,0x4f94f413f13f83f9,0xf844df13f13f04f9,0x3f3fadfdb5dfdb5d,0xc9dfdc9dfe1f13f1,0xdf706df706df33fd,0x1f361df81f81fc34,0x6df706df04f81f8,0xfc3ddf81f81fe1f7,0xf33f04f72edf72ed,0x4306df306dfc9f33,0x43f9df4e1f33f33f,0xdfdf5df04f83f83f,0xadfe1f83f83f4df5,0x4f04fe1fd0adfd0,0xf72cdf72cdf2cedf,0x1e7bfdbfdbf69f69,0xf0bf0bfeded1e44f,0x1f94f36f94f94f74,0x4f661dfa34df72fe,0xdf72fcbcdf8c7df0,0xf1cf72fbcf72f2b3,0xfdf1df83f5f1df83,0xf04f861dfd02df83,0x11ef2cadf04fcce1,0xef69f0711efdbf27,0x74f81f44f44f6711,0x3f94f94f8c5df65f,0x4f94f94f72f0bf43,0x61df844df94f94f0,0xf94f94f3fadf36f9,0x5df72fe1f450dfe1,0xf81fc34df8c5df8c,0x4f81f81f461df81,0x81fe1f8c5df8c5df,0xddf8eddfc3ddf81f,0xdfc9f72f72f04f8e,0xf72f72f42c5df2c5,0x4f83f83f41cf4e1,0x3f83f4df5dfdf5df,0x1fd0adfd0adfe1f8,0x2cdf2cedf04f04fe,0xfdbf69f69f72cdf7,0xf65f1e44f1e7bfdb,0xf94f94f34af33f65,0x3f3df33fe1f94f36,0xdfcbadf81f04f81f,0x4f24f24f333f761,0xf33fbcf33fbaf24f,0x1fe1f7af04f03f9d,0xfdbf2711efacadfe,0x4f1711ef2811efdb,0xbf0bf65f65f44f4,0xf72fe1f94f36f04f,0xadf81f04f81f3f3d,0x24f04f24f861dfcb,0x1cf72fbcf72fbaf,0xcadfe1fe1f7af04f,0x1efdbfdbf2711efa,0xf13f44f44f69f181,0xed13f4af13fbe01e,0xdb1df13f5b1df13f,0x306df33fdc1df13f,0xedf788df706df81f,0x6df33f3f3df33f4c,0xf83f3f9df306df30,0xf83fdf1df83f5f1d,0x6df706df81fd02d,0x611ef2cadfe1fcc7,0x1711ef5711ef68fd,0xf04f68f68f6711ef,0xfa61df844df13f13,0xed4af13f13f33f36,0xeded413f13f83fed,0xdf846df13f13f81f,0x13f3fadf5b3df5b3,0xdc9dfdc9dfe1f13f,0x9f306df04f04f33f,0xf81f561df81fc9fc,0x4fe1f04f04f706d,0xcdf72cdf30fdf04f,0x81f33f33f706df72,0x3f33f4a34dfa34df,0x3f83f43f9df4e1f3,0x3f83f443f43f81f8,0x1fd0adfd0adfe1f8,0x2edfabcdf81f81fe,0xf68f69f69f72edf7,0x68f68f3e5811ef68,0x65f0bf0bf7c7dfed,0xfe1fedc61dfed65f,0xf706df81f306df72,0xb3df72f4cedf8c7d,0x83f1cf72fa5f72f2,0x83fdf1df83f5f1df,0x6df706df81fd02df,0x11ef2cadfe1fcc70,0xef69f7711ef68f27,0xded04f68f68f6711,0x7c3dfb61df8c3dfe,0x1feded72f0bf433f,0xeded846df65f74f8,0x60dfe1feded3fadf,0xc3df8c3df72fe1f0,0xf81fc9fc9f306df8,0xc3df706df81f661d,0xdf8c3dfe1f8c3df8,0xbdf8ebdf30fdf8c3,0x81f72f72f706df8e,0x2f72f4ab3dfab3df,0xf83f83f41cf4e1f7,0xf83f83f443f43f81,0xfe1fd0adfd0adfe1,0xf72edfabcdf81f81,0x68f68f69f69f72ed,0x3f68f68f3e5811ef,0xf36f94f94f13fed1,0x94f94f13f4f4df13,0x3fce01ef83fdc1df,0x1ef83f81f83f04f8,0x9f04fd02df83fce0,0x25fe1f960df81f0c,0x1f25f70cdfc9fc9f,0xefd82df25fcc81f8,0x44f7bf6811efd611,0xf44f7811ef6711ef,0x36f94f94f13fed13,0x3f5b1df13f94f13f,0xfce01ef83fdc1df1,0x3fce01ef83f04f83,0x4fd02df83f5f1df8,0xe1f760df81f0c9f0,0x5f70cdfc9fc9f25f,0xc81fd82df25fb4f2,0x7bf6811efd611efc,0xf6711ef7811ef44f,0x13f94f13fed13f44,0xdf94f94f13f4f4df,0xef83fdc1df13f5c1,0x1ef83f81f83fce01,0xdf83f502df83fce0,0xdfc9f04f81f0d02,0x4f81f81f25fe1f86,0x5f582df25fcc81f0,0xef70cdf04fd82df2,0xf0e7bf6811efd611,0xf332dfed83f44f44,0xf81f844df04f332d,0x4af72fe1f94f4f4d,0x504df83f8c7df83f,0xd02df83f5f1df83f,0x2f2b3df72fc9f72f,0xf25f844df25f1cf7,0xcdf04fd82df25fb4,0x1ef2711efcc81f70,0xf8811ef0711ef681,0xed13f44f6711ef44,0x4f94f13f332df13f,0x3f5b1df13f5c3df9,0x61df4af4afdc1df1,0x88df81f761df04f5,0xf33fbcf33f4badf7,0xf25f3f9df33f3f3d,0xd82df25fb4f25f04,0x1efcc81f70cdf04f,0x11ef0711ef68fd61,0xed44f6711ef44f48,0x1f36f04f72f33fed,0xf72fe1f94f4f4df8,0xf861df04f661df33,0xf72f4badf8c7df81,0x1cf72f2b3df72fbc,0xf25fb4f25f04f25f,0xc81f70cdf04fd82d,0x711ef68f2711efc,0x44f6711ef44f69f]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_1 : List EntM := [([w1,w2,w52,w24,w0,w16,w4],6,2),([w1,w2,w52,w0,w16,w3,w4],6,2),([w1,w2,w24,w0,w16,w9,w4],6,2),([w1,w2,w46,w0,w10,w9,w4],6,2),([w1,w2,w70,w0,w10,w9,w4],6,2),([w1,w2,w0,w73,w10,w9,w4],6,2),([w1,w2,w0,w78,w10,w79,w4],6,2),([w1,w2,w0,w111,w10,w9,w4],6,2),([w1,w2,w0,w10,w79,w9,w4],6,2),([w1,w2,w0,w16,w9,w32,w4],6,2),([w1,w2,w0,w16,w3,w59,w4],6,2),([w7,w13,w6,w0,w5,w26,w4],6,2),([w7,w6,w0,w16,w5,w26,w4],6,2),([w8,w2,w13,w22,w0,w3,w4],6,2),([w8,w2,w22,w0,w16,w3,w4],6,2),([w8,w13,w22,w6,w0,w3,w4],6,2),([w8,w13,w6,w0,w3,w26,w4],6,2),([w8,w22,w6,w0,w10,w3,w4],6,2),([w8,w22,w6,w0,w16,w3,w4],6,2),([w8,w6,w0,w16,w3,w26,w4],6,2),([w2,w13,w27,w22,w0,w3,w4],6,2),([w2,w13,w22,w0,w3,w5,w4],6,2),([w2,w13,w16,w3,w5,w26,w4],6,2),([w2,w27,w22,w0,w16,w3,w4],6,2),([w2,w22,w0,w16,w3,w5,w4],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_1 (decHints cap_H 1005 [0xdf78f36f78fed78f,0x7adf78f72f33f4f4,0x72f81f24f04f24f2,0xfbcf72fbaf24f33f,0xf2b3df72f70cdf04,0xf960df1cf72fcc81,0x4f9811ef0811efe1,0x69f1811ef6711ef4,0x3f36f78fed78f44f,0xf78f274df78f72f3,0x33f72f04f24f27ad,0x2fbaf24f374df24f,0xf72f70cdf04fbcf7,0xdf81f01cf72f2b3d,0x811efcce1fe1f760,0x1811ef44f9811ef0,0xd78f44f6711ef69f,0xf72f33f4f4df78fe,0x24f27adf78f36f78,0xf04f24f33f72f81f,0x81f2b3df72fbaf24,0x2fbcf72fcc81f04f,0xe1f860df04f01cf7,0xef0811ef70cdfe1f,0x1811ef6711ef9811,0xf65f24f44f44f69f,0x4f4df4f4df3c2f33,0x24fe1f4f4df742df,0x4f842df24f4af81f,0x1f81f3c2f33fbaf2,0xf33fe1f81f842df8,0x842df03f9df33fbc,0x84adfe1fe1f5f0df,0xf69f9811ef2711ef,0x811ef4811ef2811e,0x13f65f13f3811ef3,0x13f332df13f274df,0xf5c1df274df274df,0xc374df24fdc1df13,0xfbaf24f702df24f8,0x33fe1f81fc9f702d,0x2df8c3f9df33fc9f,0x70adfe1fe1fd2f70,0x11ef9811efd611ef,0x3811ef3811ef0ea8,0x4df3c2f33f65f24f,0x74df842df274df27,0xf374df24f4afe1f2,0x33fbaf24f702df24,0xf9df33fc9fc2fc2f,0x1f842df81f81f8c3,0xf101df702df0e1f8,0xb811ef70adfe1fe1,0xf69f2811ef9811ef,0x811ef3811ef4811e,0x2dfc2f33f65f24f3,0x4df274df3742df74,0x842df24f4afe1f27,0x3fbaf24f374df24f,0x9dfc2fc2f33fbcf3,0x1f8c84adf842df3f,0xfe1f81fe1f901df8,0x811ef9811efb811e,0x69f3811ef3811ef2,0xf13f65f13f3811ef,0x4df13f274df13fc2,0xf13f5c1df274df27,0xf374df24f4afdc1d,0x33fbaf24f842df24,0xf9df33fbcfc2fc2f,0xce1f81f842df81f3,0x1fe1fac0df842df8,0x11efd611ef84adfe,0xefa811ef2811ef98,0x3811ef3811efa811,0x4df3c2f33f65f24f,0x74df742df274df27,0xf374df24f4afe1f2,0x33fbaf24f842df24,0xf9df33fbcfc2fc2f,0x1df842df081f8c3,0xf81f842df81fe1f5,0xb811ef84adfe1fe1,0x11ef2811ef9811ef,0x811ef3811ef69f48,0x2df72f33f65f24f3,0xfe1f274df742df74,0x24f842df24f33f72,0xcf72fbaf24f374df,0xdf01cf72f72f33fb,0xe1fe1ff5f81f0842,0x811efe1f81f84adf,0x69f1811ef9811efb,0xf3811ef69f3811ef,0x4df78f72f33fed78,0x27adf78f36f78f27,0x4f374df24f33f72f,0x3df72fbaf24f04f2,0xf01cf72fbcf72f2b,0xf81fe1ff5f04f081,0xf2cadf04fcc81f04,0x811ef9811ef0811e,0x44f44f6711ef69f1,0x1f81f25f81f7c5df,0xadf81f65f65f36f8,0xdf94f3b6ddf36fcb,0xdb1df961dfe1f530,0xdf83f94f83fdb1df,0x4f25fd76df25fd02,0xcadf36fd82df25f9,0x1ef8711efe1f94f2,0x4fa711ef44f0ec81,0xf36f81f3f3df72f4,0x1dfcbadf81f65f65,0x4f94f24f36f24f96,0xbf0bfa5f72fbaf2,0xdf94f036f01cf72f,0x4f2cadfe1fe1f530,0x8711ef8711efe1f9,0xf44fa711efd811ef,0xb6ddf36f44fa711e,0x6f36f81fb6ddf25f,0xfed13f11f83f08f3,0xf5f1df83fa61df83,0x6df94f13fd02df83,0x4f13fe1f8bf81f70,0xc1df13f5b1df13f9,0xfd82df25fb4f25fd,0xc811ef44f44fcc81,0x11efe811efd611ef,0x6f81fccf72f44fd7,0xf72fed78f08f36f3,0xbaf24f374df24f33,0x8f274df78f72f33f,0x2f2b3df72f27adf7,0x1fe1f8bf81f01cf7,0xf0811ef44f44fcce,0x711efa711efd811e,0x5fbecdf7c3df44fd,0xdf7c3df81fbecdf2,0x1f706dfed377f7c3,0x5fed25fe1f930df8,0x3fb61dfe1fed65f6,0x5fd02df83f5f1df8,0xc81fd82df25fb4f2,0xa711eff811ef68fc,0x11efe811efa711ef,0xfbecdf7c3df68fd7,0xf7c3df81fbecdf25,0x381f706df77f7c3d,0xfc61dfe1f630dfed,0xb1df83f5c1dfdb1d,0x4f25fdd1dfdb1dfd,0x82df25fd72df25fb,0x1fedcc81f65f65fd,0x11ef1ef811ef68fe,0x81f2f5df33f68fa7,0xf4af33f77f36f36f,0xfe1fed65f65fed11,0x24f24f11f33fa61d,0xdf33fbaf24f374df,0xf81f03f9df33f3f3,0xf68fcce1fe1f930d,0x911efa711efa711e,0x68fd711efc711ef0,0x7c3df81f2f5df72f,0x5f0bf0bf77f7c3df,0x4fb61dfe1fed65f6,0xf72fbaf24f374df2,0xdf81f01cf72f2b3d,0xef68fcce1fe1f930,0xd811efa711efa711,0xf68fd711efa711ef,0xf7c3df81f2f5df72,0xf24fc61df77f7c3d,0xfbaf24fed24f374d,0x72f0bf0bf2b3df72,0xf630dfed081f01cf,0xfedcc81f65f65fe1,0xefd811ef68f68fe1,0xd711efd711efa711,0xf83fbe01ef83f68f,0xbe01ef83fed13f36,0xd02df83f5f1df83f,0xdf94f13fb6ddf36f,0x5fe1fa60df81f706,0xf36f36f81fb6ddf2,0x1df13f94f13f2cad,0xb4f25fdc1df13f5b,0x1efcc81fd82df25f,0x11ef44fc811ef681,0x4fd711efe811efd6,0xfed13fbe01ef83f4,0x5f1df83fbe01ef83,0xd02df83fdf1df83f,0x6f81f706df94f13f,0xf13fe1f8bfb6ddf3,0x1df13f5b1df13f94,0xb4f25fdc1df13fdb,0xd82df25fd72df25f,0xdf36fcc81f36f81f,0xfc811ef6811ef2ca,0x711efe811efd611e,0x1df33f72f44f44fd,0xded36fc61df81f96,0xdf72f4badf7c7dfe,0xf72f33fa5f72f2b3,0xdb1dfb4f25f1cf72,0xdf25f94f25fdb1df,0xf4df81f36f81fd82,0x4f2cadf36fcc81f4,0x1ef9711ef68fe1f9,0x11ef44fd711efa71,0xed78f36f24f44fa7,0x4f374df24f33f72f,0x36f81fa5f72fbaf2,0x8f72f33f2cadf36f,0x2f27adf78f274df7,0x81f01cf72f2b3df7,0x1efcce1fe1fa60df,0x11ef0811ef44f981,0x4fd711efa711efd8,0xf24f33f72fed78f4,0xbaf24f36f24f374d,0x8f274df78f72f33f,0xf72f27adf78f36f7,0x1cf72fa5f72f2b3d,0x1fe1f8bf36f081f0,0xcadf36fcc81f36f8,0x1ef0811ef9811ef2,0xfd711efa711efd81,282436]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := (cap_d_8_0 ++ cap_d_8_1)
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append cap_l_8_0 cap_l_8_1)
set_option maxRecDepth 16384 in
def cap_d_9_0 : List EntM := [([w98,w7,w6,w0,w5,w4],7,2),([w23,w7,w6,w0,w5,w4],7,2),([w14,w1,w2,w0,w10,w9,w3,w4],7,2),([w14,w15,w2,w17,w3,w5,w4],7,2),([w14,w7,w2,w6,w0,w5,w4],7,2),([w14,w7,w2,w0,w17,w5,w4],7,2),([w14,w7,w6,w0,w5,w4],7,2),([w14,w8,w2,w6,w0,w3,w4],7,2),([w14,w8,w2,w0,w17,w3,w4],7,2),([w14,w8,w6,w0,w3,w4],7,2),([w14,w2,w56,w0,w3,w5,w4],7,2),([w14,w2,w24,w6,w0,w5,w4],7,2),([w14,w2,w27,w6,w0,w3,w4],7,2),([w14,w2,w6,w0,w9,w3,w4],7,2),([w14,w2,w0,w17,w9,w3,w4],7,2),([w99,w1,w2,w0,w10,w9,w3,w4],7,2),([w44,w7,w6,w0,w5,w4],7,2),([w44,w8,w6,w0,w3,w4],7,2),([w1,w63,w18,w2,w0,w4],7,2),([w1,w63,w2,w0,w36,w5,w4],7,2),([w1,w63,w2,w0,w9,w4],7,2),([w1,w15,w7,w6,w0,w5,w4],7,2),([w1,w15,w7,w0,w10,w5,w4],7,2),([w1,w15,w8,w6,w0,w3,w4],7,2),([w1,w15,w8,w0,w10,w3,w4],7,2),([w1,w15,w2,w0,w17,w9,w3,w4],7,2),([w1,w15,w40,w0,w3,w5,w4],7,2),([w1,w15,w0,w10,w9,w3,w4],7,2),([w1,w68,w2,w0,w17,w9,w3,w4],7,2),([w1,w68,w6,w0,w3,w5,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_0 (decHints cap_H 3084 [0x906b6bb0f00b00b0,0xb6b20a0f04d06b6b,0x92ddf150dfd3f06,0xf55fb0f0ccfccf0b,0xfccf9055f55f0055,0xdfd3f055f55f20cc,0xf661d74f41edf41e,0x3f906600dbdb0b74,0x66150df150df53f5,0xc00b0b907d7d274f,0x50df150dfc1fc1f5,0x920cccc274f0b0b1,0xff911efdcdc02f09,0xeeb11ef1e8df911e,0xb6b31f055f055f03,0x6b6b42f00b00b06,0x6b20a0f04d06b6b9,0xb02cf29f16bdf06b,0x5f55fb0f0ccfccf0,0xcfccf9055f55f005,0xedfd3f055f55f20c,0xb0b4661d441edf41,0xf53f53f906600dbd,0x7d7d229f6629f29,0x9fc1fc1f5c00b0b9,0xcccc229f0b0b29f2,0x11efdcdc02f09920,0x11ef1e8df911eff9,0x8c18af9c0f9b3eeb,0xf6e2f6c4fc0f622c,0xdfaf1df6f6f62f3d,0x88f9b96f9b99b4b8,0x3c8fabdcfab57fab,0x143cdf22e10df139,0xb0c0c0efb11efd4f,0xb6b40b0bc4f3bdd3,0xb0b16b6b40b0ba6,0xaf0b0b901f01fcaf,0x2f20b0b2cc1fc1f8,0xdf41c4fc4feb27fd,0x76df5cc4fc4f9064,0x42cc4fc4f2076df0,0xa49c9c7baa606adf,0xf93f9aa452f52f1a,0x166eb3d3d2caa293,0x3f53f4d66984f84f,0x911f5f7d7d2667b5,0x925d5d51f112ebeb,0x1f3cf3cfdcdc02f9,0x6bcaf1011e07f5e6,0xb96b6b60f0060f6b,0x6b6b2c87f38af6b6,0x114ebebab2a10df2,0x5dd3f112ebeb9113,0x9334ab4ab1d41d5d,0xd2cf42c2a10df294,0xf53f9664ab4ab661,0xcabab97d7d266453,0xccc2abab462f62f5,0xcf3cfdcdc02f992c,0xb11e07f0c0c3e8d3,0xfdbdba6b6bcafdbd,0x4f8afdbdb96b6b60,0x890df2dbdb2ce4fe,0xeb6114ebebc4f49f,0x112ebeb9113114eb,0xb9bc4faa45d5dd3f,0x93f9aa49b9b4aa69,0xc4f93d3d2caa293f,0x4076df076df5cc4f,0x66906adf42c4fc4f,0x7d7d266453f53f4d,0x3cf3cfdcdc02f992,0x60f1e07f1e0c1e8d,0xb6b91fdf60f55f01,0x38af60f6b6b960f6,0x260f6b6b2c60f87f,0xccfccf39f32a10df,0xccfccf9311331134,0xedf41edfd3f31123,0x39b9b39f4661d441,0xa10df53f53f94663,0xf937d7d2466a10df,0x5df0f5df5c439f39,0xf39fa10dfa10df0f,0x2f39923cccc2439,0xc1e8d3cf3cfdcdc,0x38af6b6b91e07f0c,0xb6b11f20f011f87f,0xb6b2c6b6bcaf1016,0xc5c62f99ab2d8f26,0xdc75f99299eb1315,0x1334ab4ab1d41ddc,0x61d2cf42c2d8f214,0x84f84f1664ab4ab6,0xf1ababeb7d7d2664,0x2cccc2abab4d9fd9,0xf3cf3cf5d5d51f11,0xddd0c0c1e3b07f07,0x38afdbdb907f07fd,0x16b6b11fdbdba87f,0xb2c12f12fcafdbdb,0x9c4f49f990df2dbd,0x4d49965c5c076df9,0xc75f99299eb1314d,0xaa69b9bc4faa4dcd,0x252f52f1aa49b9b4,0xc4fc4feb3d3d2caa,0x42c4fc4f4064df41,0x84f84f166eb06adf,0x5d51f1127d7d2664,0x3b07f07f3cf3cf5d,0x7f07fdddd1e0c3b,0xf11f20f20f5af11f,0xf0111f81ddf391dd,0x1f20f20fcaf11f55,0xd8f211f20f20f2c1,0xc62f45af5af39f32,0x5af5afeb313135c5,0x1cdf75f35af5af23,0xb39f4661d441cdf4,0xf84f84f1466339b9,0xeb37d7d2466d8fd8,0x8fd9fd9f1439f39f,0xcccc2439f39fd8fd,0xf3cf5d5d51f31123,0xdd0c0c1e2c11ef3c,0xa2c11ef2c11efdd,0x6bcaf1016b6bc0fa,0x87fd2f8af6b6b96b,0x7caa62d2f26b6b2c,0xfc0fc4faa1d9c9c,0xf9aa452f52f1aa4c,0x1d3d3d2caa293f93,0xf166ebc4f7cc4f66,0x53f53f4d66984f84,0xc4fc4feb7d7d2664,0x5cc4fc4f9d9fd9f1,0x4fc4f4076df076df,0xebeb911f5fcccc2c,0x2f9925d5d51f112,0x4c3b3b3cf3cfdcdc,0xf1e07fdddd0c0c4c,0x1016b6bc0f20f0e3,0x38af6b6b96b6bcaf,0xf2ecf26b6b2c87f,0xfe3f1de3fe3f10e6,0x3f9334c0fc0fabe3,0x1ef2ce3fe3f2e3fe,0x4ebebab4101ef410,0x51f112ebeb911311,0x664ab4ab661d5d5d,0x97d7d266453f53f9,0xbab462f62f5cabab,0xdcdc02f992cccc2a,0xc1edd3b3b3cf3cf,0xf20f0e3f1e07f0c,0x7f38af6b6b96b6bc,0xb6b2c6b6bcaf1018,0x3f90e11f2d10df26,0xfabe3fe3f1de3fe,0xf2e3fe3f1334c0fc,0x1ef4101ef2ce3fe3,0x315c5c62f99ab410,0xddcdc02f99299eb1,0xf84f1664ab4ab661,0xababeb7d7d266484,0xccc2abab4d9fd9f1,0xcf3cf5d5d51f112c,0x7fdddd0c0c3e3b3,0xb6bc0f20f0e3f07f,0x10187f38af6b6b96,0xdf26b6b2c6b6bf2f,0xfabe3fe3f1d2e10,0xe3e3fe3f90e3c0fc,0xce3fe3f2e3fe3f10,0x61d4101ef4101ef2,0xf66f9663abe2fab6,0x10df84f84f166366,0xf5cabab97d7d266e,0xf1abab32b8df2b8d,0xc2ababe10dfd9fd9,0x112dcdc37f992ccc,0xcf3cfd4fe10df51f,0xd07f07f0c0c1e3b3,0xfdbdba07f07fddd,0x9f8afdbdb96b6bc,0x2f12ff2fdbdb109f,0x5f49ff5f2dbdb2c1,0xe2faa69b9bc4faaf,0x1aa39c9c9aa39b9b,0x93d3d2caa252f52f,0xf3535df35cc4fc4f,0xfe2f064df31c4fc4,0x6906adfe2f2c4fc4,0x84f166366f66f4d6,0x9927d7d266e2f84f,0xf5f51f112dcdc37f,0xe0c3b3b3cf3cfd4f,0x7f07fdddd07f07f1,0xc14d942fabc0f9b0,0x6e2f42f6c0f622c8,0xfaf1df6f6f62f3df,0xb88f9b96f9b99b54,0x93c8fabdcfab57fa,0xf143cdf223f0df13,0xfa11ef0efb11efd4,0x55f055f03bdd3b0c,0x1f00b00b06b6b9c0,0xf04d06b6b906b6b0,0x20df51f06b6b20a0,0xf0ccfccf0b0d4fc,0x55f55f0055f55fb,0x55f55f20ccfccf9,0x74f41edf41edfd3f,0x600dbdb0b74f661d,0xdfc20df53f53f906,0x7d7d2c20df66c20,0xdfc1fc1f5c00b0b9,0x20df0b0bc20dfc20,0xdc02f09920cccc2c,0x8df911eff911efdc,0xf20f903eeb11ef1e,0xb00b05af043f020,0xf20f2020f20f01f0,0xb051fe20df51f020,0x5c5c62f043f43f0,0x43f43feb055f055f,0xf4cf75f043f43f20,0xdb0b74f661d74f4c,0x52f52f55f06600db,0x274f66e20dfe20df,0xf55f00b0beb07d7d,0xbe20dfe20df01f01,0x55f20cccc274f0b0,0x911ef5d5d51f055f,0xf1e3c11eff911eff,0xfdddd4c11ef4c11e,0x66103c11ef3c11e,0xb4f066c2f06b6b3,0x36b6b3066a0472df,0x662c3dbdb0b366ab,0x5c011c2f07d7d23,0xf421dfd3f011205c,0xc00c2fc2f0b096bd,0x5cf00c2fc2f205c5,0x9b9bab0aa0b05cf,0xf421df3d3d2c0aa2,0xcc2421df0b0b421d,0x1e3b61f61f4c4ccc,0x6bcaf6613b3b0c0c,0xf66dcf6b6b466a6b,0xb31f66ebdbdb164d,0x2c53f53f4d669dbd,0xf45f5c1197d7d266,0xa045f45fd3f11245,0xb9bebaa09b9bdcfa,0x2caa293f93f9aa09,0xfdf5cdcfdcf93d3d,0xf2dcfdcf445fdf45,0xbeb90e045fdf45fd,0x2f9925d5d2ebeb4e,0x3b5e61f4c4cdcdc0,0x66a06b6b3066101e,0xb0b366ab36b6b9c0,0x66fb4f066c2f0dbd,0xf07d7d23662c366f,0xf011205c05c011c2,0xa0b096bdfde0dfd3,0xc2f0aa009b9bab0a,0x3d3d2c0aa209c9c,0x6f06f5c00b0bc2f,0x2d2f0b0bde0dfd2f,0x37f0c2fc2f20cccc,0xb3e61f4c4c5cf5cf,0x8f1016b6b40e01e3,0x6b6b0b1d41d6b6b5,0xb6b2ca0f04d6b6b9,0x158f058f2e30df26,0x42c2025c05c90910,0x1011058f58f0b2cf,0xdfd3f11258f58f91,0xb40baa1d51edf51e,0xd2aa493f93f9aa00,0xc1fc1f5c0b0b93d3,0x2f992cccc20b0b4,0xe3b5e61f4c4cdcdc,0x31f6616b6b4669b1,0xdbdb54f6674f6b6b,0x53f4d669dbdb466a,0x9beb7d7d2662c53f,0xfd5f5c9b9b91019b,0x54f88f42c9b9b2d5,0x2ebeb9110110ebeb,0x54f54f95d5dd3f11,0x54f4f66dff66df5c,0x3f9aa0f5adf4254f,0xf9923d3d2aa493f9,0xb5e61f4c4cdcdc02,0x6b96b6b420f001e3,0xb1d41d5af043f6b,0x2c6b6b31f1016b6b,0xf043f2f30df26b6b,0x2101eb0eb5c05c43,0x43f43f0b2cf42c20,0x43f43feb1015c5c0,0x4cf4cf75f43f43f2,0x52f1aa00b40baa1d,0xb0beb3d3d2aa452f,0xcc20b0b401f01f10,0x4c4c5d5d51f112cc,0xdd0c0c1e3b61f61f,0x96b6b4669b3b3bdd,0x54f6674fa0f04d66,0xf661dbdb466adbdb,0xd7d2662c84f84f31,0xb9beb5c05c9b9b97,0x8f42c9b9b296f019,0xeb1015c5c09954f8,0x4febdcdc75f99299,0x4764df764df154f5,0xaa0f5adf4254f54f,0x23d3d2aa452f52f1,0x61f4c4c5d5d51f11,0xbdddd1e0c3b3b61f,0xddbf5f6ba6bdb3b3,0x135c949fdb97fdb4,0xa234dfa9ca54f2c2,0xf0b5c0ba32dfad7f,0x2f5f104d927f0b2b,0xda11efd4f143cdf2,0xf667c3bdd3b1e61f,0xd6b6b9c66a6b6bc0,0x31f6616b6b54f661,0x3f53f4d66984f84f,0x1eb3eb7d7d2662c5,0xfc0f5c939c0fc0f,0x1dc0fc0f2c2d2f2c,0x2f1aa454f7b54faa,0xa493f93f9aa452f5,0xf154f54feb3d3d2a,0x54f54f9764df764d,0x54f4f66dff66df5c,0xeb911f5fcccc254f,0xf9925d5d51f112eb,0xb5e61f4c4cdcdc02,0xdf6b6bc0f669b1e3,0xc66adbdb54f664b8,0x66f66f4d669dbdb9,0x2662c84f84f8c661,0x3fa3f5c9b9b97d7d,0x9b2a3fa3f19b9b0a,0x8d01ef8d01ef2c9b,0xdf4b8df5c54f54f9,0x764df154f54f04b8,0xf254f54fe2f764df,0xc9aa04d01ef4d01e,0xe2f52f52f1aa09c9,0xcdc37f9923d3d2aa,0x4c4cd4f8c51f112d,0xb3bdddd3b3b3e61f,0xb4ddbc4f6ba6bdb3,0xd942f0b49fdb97fd,0xfae2f42f0b2c2134,0xba32dfad7fa234d,0x4d927f0b2bf0b5c,0x4f143cdf225a0df1,0x1ef5c11efda11efd,0xbdd3b4cea11ef5c1,0xd6b6b9ce3fe3f7c3,0x1016b6b0be3fe3f1,0x3f4d6b6b96b6b31f,0x101ef26b6b2ce3fe,0x42f9c9c0b4101ef4,0x9c9c1eb0ebc0fc0f,0x2c9c9c29c9c4d909,0xb7b0baa1d16f16f,0x3f9aa052f52f1aa0,0xbeb3d3d2aa493f9,0x5c0b0b901f01f10b,0xcccc20b0b4c1fc1f,0x5d51f112ebeb9110,0x4c4cdcdc02f9925d,0xdddd0c0c1e5c11ef,7739]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_1 : List EntM := [([w1,w18,w7,w2,w6,w0,w4],7,2),([w1,w18,w7,w2,w0,w17,w4],7,2),([w1,w18,w7,w2,w0,w77,w4],7,2),([w1,w18,w7,w2,w0,w36,w4],7,2),([w1,w18,w7,w2,w0,w10,w4],7,2),([w1,w18,w7,w2,w0,w107],7,2),([w1,w18,w7,w2,w77,w4],7,2),([w1,w18,w7,w6,w0,w4],7,2),([w1,w18,w2,w46,w0,w4],7,2),([w1,w18,w2,w6,w0,w3,w4],7,2),([w1,w18,w2,w29,w0,w4],7,2),([w1,w18,w2,w0,w17,w3,w4],7,2),([w1,w18,w2,w0,w36,w3,w4],7,2),([w1,w18,w2,w0,w10,w3,w4],7,2),([w1,w18,w2,w0,w32,w4],7,2),([w1,w18,w6,w0,w3,w4],7,2),([w1,0xcc00c000cc00c000,w2,w0,w5,w4],7,2),([w1,w7,w8,w2,w6,w0,w4],7,2),([w1,w7,w8,w2,w0,w17,w4],7,2),([w1,w7,w8,w2,w0,w36,w4],7,2),([w1,w7,w8,w2,w0,w57,w4],7,2),([w1,w7,w8,w2,w0,w10,w4],7,2),([w1,w7,w8,w6,w0,w4],7,2),([w1,w7,w2,w13,w0,w3,w5,w4],7,2),([w1,w7,w2,w13,w0,w5,w4],7,2),([w1,w7,w2,w56,w0,w5,w4],7,2),([w1,w7,w2,w40,w0,w5,w4],7,2),([w1,w7,w2,0xeeaa0000eeaa0000,w0,w4],7,2),([w1,w7,w2,w46,w0,w10,w5,w4],7,2),([w1,w7,w2,w27,w6,w0,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_1 (decHints cap_H 3057 [0xb3101a0f04d6b6b9,0xb6b0bab3ab0e06b6,0x990b279f26b6b2c6,0xbdcdc09925c5c0,0x79fd3f11211b0f0b,0x61dfab0b00b96bdf,0x1d2cf79f2c202ab6,0xb461df0b1d361df,0xb0b79f279f20e79f,0x8d3b3b4c4ccccc20,0xddbdb93b3b0c0c3e,0xba6b6b3dbdb14d34,0xb2cc4f336b6b3dbd,0x990b49faa0df2dbd,0x9924d4d39905c5c3,0x11b0f0b30bdcdc3,0xaa0dfd3f11211303,0x9b9b42faa0b96bdf,0xcaa29b9b461dfaa0,0xf20b0baa0df3d3d2,0xf79faa0df27faa0d,0xb3b4c4c2aa0df279,0x65c3b3b1e0c1e8d3,0x6b6b366187f08af6,0xdbdb36636b6b366a,0xd7d2662cdbdb3663,0xf89f05c5c257f007,0xf112111e0111e089,0xaa096bdfa21dfd3,0xcaa29b9b0aa09b9b,0xf921dfa21df3d3d2,0xa21df2a21df2a21d,0xc4c2a21df279f79f,0xb3b1e0c1e8d3b3b4,0x6b3661a0f04d6693,0xb0f6636b6b366a6b,0x662cdbdb3663dbdb,0x25c5c099b0f7d7d2,0xf112dcf00dcdc099,0xfaa096bdfe01dfd3,0xa29b9b0aa09b9bb0,0xfb0fe01df3d3d2ca,0x9fe01df2e01df2b0,0xb4c4c2e01df279f7,0x93b3b1e0c1e8d3b3,0x961df661a0f04d66,0xb6b661df669b6b6b,0xf663dbdb42f66ab6,0xd7d2662cdbdb461d,0xdc09925c5c099ab7,0xf11211b0fab0abdc,0x4f0096bdfaf0dfd3,0x88faf0df2c9b9b25,0xfaf0df2ababaf0df,0xdf279f79faf0dfc8,0x1e8d3b3b4c4c2af0,0x6643cdf03b3b1e0c,0x661047cdf057cdf0,0x6b6b3066a06b6b30,0x62c3dbdb0b366ab3,0xf43cdf0b07d7d236,0x83ddf83ddf0043cd,0x112011b0f00b00b0,0xa0b096bdfebfd3f0,0xd2c0aa209b9bab0a,0x99f0b0b99f99f3d3,0xc11ef6c11efcccc2,0x1ef1e7c11ef3b3b6,0x7f03b3b8c11ef8c1,0x49ddf059ddf0665,0xb3066a06b6b30661,0x3dbdb0b366ab36b6,0xf57f207d7d23662c,0xb045ddf45ddf0057,0xf0112011b0f00b00,0xa0b096bdfa21dfd3,0xd2c0aa209b9bab0a,0xb0ba21df921df3d3,0xc11efcccc2a21df0,0xc11ef3b3b9c11ef9,0xbbc11efbc11ef1ea,0xa0f34d36b6b903b3,0x3ab36b6b3355f010,0xb6b2c36b6b0b339f,0x5c33990b0279f236,0x30b0dcdc3399205c,0xd3f3112011b0f30b,0xa1d561df9eadf79f,0xf79f9b9b0b761dfa,0xf79f3d3d279faa79,0x4ccccc279f0b0b79,0x3b0c0c1e8d3b3b4c,0xf3b4f3d6fd6f903b,0xd6fd6f33a0a0472d,0x3d6fd6f0b3ab3ab3,0x2121df23d6fd6f2c,0x5c5c33b4fb4f0b0,0xdf59adf33b4fb4f2,0xaa0b01313aa0059a,0xfaa209b9bab961df,0xab3ab33d3d2c121d,0x21df23112c3110b3,0xb0b121df9f0df21,0x3f4c4ccccc2121df,0x3f23f0c0c4c4c1e2,0xf00a0f04d6b6b92,0xc1016b6b0bab3ab2,0x21bf26b6b2c6b6b8,0xcdc09925c5c0990b,0xabc61dfab0b00bd,0x2cf1bf2c20210130,0xa61df0b1d861df1d,0xbf20e1bf1010e00b,0xbf01f01f10b0b021,0x51f112cccc20b0b1,0xc0c3e3b4c4cd4f8c,0x66c2f03b3bdddd0,0xb3066a0472df0b4f,0x312f12f3066106b6,0x662c3dbdb0b366ab,0xc2fc2f107d7d23,0xc00c2fc2f0b05c5c,0x5cf00c2fc2f205c5,0xb096f010aa005cf,0x2c0aa209b9bab0aa,0x11df51f011203d3d,0xb211df211dfd4f2,0x4c4ccccc2211df0b,0xdb93b3b1ef3f1e3b,0xb6b3dbdba4d34ddb,0xf12f3dbdb1c4f336,0x9f7a0df2dbdb2c12,0x4d39905c5c3990b4,0x2faa0bdcdc39924d,0xb9ba61dfaa09b9b4,0x2caa252f52f1aa39,0x1f01f10b0b33d3d,0xf7a0df20b0b7a0df,0xbf7a0df18c100327,0x1f11227a0df21bf1,0xe3b4c4cd4f7a0df5,0x6693b3bdddd1e0c1,0x636b6b366aa0f04d,0xdbdb3663dbdbb0f6,0x2662c84f84f8c661,0x925c5c099b0f7d7d,0x9b9bb0faa0dcdc09,0xd7f01aa09b9b0aa0,0xf1dcf003d3d2caa2,0xb0fb0fe01dfb0fb0,0x1df1010e02e01df2,0x22e01df21bf1bfe0,0x3b4c4cd4f8c51f11,0x693b3bdddd1e0c1e,0xc61df669ba0f04d6,0x3dbdb42f66ab6b6b,0x8c661dbdba61df66,0xb7d7d2662c84f84f,0xdcdc09925c5c099a,0x296f019b9b054f00,0xb088f6f0df2c9b9b,0xb6f0dfb0fb0f1aba,0x10e0c8f6f0df2aba,0xdf21bf1bf6f0df10,0xcd4f8c51f11226f0,0xbdddd1e0c1e3b4c4,0xb4f8cf6ff6f903b3,0xcf6ff6fa0472df8c,0x6ff6fab3d6fd6f38,0xf6f2c397f97f0b3f,0x20adf20adf23f6f,0x5c5c8c8cb4fb4f0b,0x9adf8c8cb4fb4f20,0xbab8caa0b059adf5,0x52f52f18caa009b9,0xb38c3d3d2c8caa20,0xfdc0df0b0b18caba,0xcc2dc0df0b0bdc0d,0x4c28c28c112c8ccc,0xf4c4c0c0c1e23f4c,0x3f320f20f9023f23,0xf0b339f3ab35af34,0xf38c55f01020f20,0xf2320f20f2c320f2,0x5c3343f43f0b021b,0xf4cf3343f43f205c,0xd61dfaa1db61df4c,0x52f18caa309b9b0b,0xd21bfaa1bf1bf52f,0xf01f18c0b0b303d3,0x21bf0b0b1bf1bf01,0x1bf51f8c1120cccc,0xc0c1e82f4c4cd4f,0xf0661082f82fdddd,0x6b6b3066a06b6b31,0x65c0dbdb0b466ab3,0x662c353f53f8af06,0x100ebeb0b07d7d23,0x1120ebeb5c011001,0xab0aa0b05d5dd3f0,0x3f93f5c0aa009b9b,0xb003d3d2c0aa209,0xe21dfc1fc1f5c00b,0xcccc240b0be21df,0xc89f89f02f05c5c2,0xf1011e3b3e61f4c4,0xf04d6b6b96b6b31,0xc6b6b0bab4ab0e0a,0x91102b40df26b6b2,0x211b0febeb0bebeb,0x62f990b5d5dd3f11,0xbdcdc75f9925c5c,0xcf42c202ab4ab0b0,0x40df40b40b1d41d2,0xc20b0b4242b40dfb,0xc3e3b8d8d4c4cccc,0xb31fdbdb13b3b0c0,0xdba4d34ddbdb96b6,0xdb2cc4f436b6b4db,0xb911349fba0df2db,0xb011b0febeb0bebe,0x5d5dd3f112114ebe,0x9905c5c176df990b,0xbdcdc75f9924d4d4,0x9b4aa09b9b42faa0,0xb0b43d3d2caa29b,0xb40dfb40df427f42,0xc1e3b8d8d4c4c242,0xb6bcaf6613b3b1e0,0x6b466aa0f04d6696,0x4663dbdbb0f6636b,0x1107d7d2662cdbdb,0xf112dcf0045f45f9,0x5c099b0f45f45fd3,0xcdc75f992991e05c,0xb0aa09b9bb0faa0d,0xb0f43d3d2caa29b9,0x40dfb40df4242b0f,0x1e3b8d8d4c4c242b,0x6b31f6613b3b1e0c,0x66a87f08af665c6b,0xb176df6662f6b6b4,0x2662cdbdb4663dbd,0x62febeb5c1107d7d,0xf112111e0110ebeb,0x5c5c257f005d5dd3,0xb62faa089f89f75f,0x2caa29b9b0aa09b9,0xf424262f62f43d3d,0x4c4c242b40dfb40d,0x3b3b1e0c1e3b8d8d,0x4d6696b6b31f661,0x66ab6b6b4669ba0f,0xcdbdb4663dbdb42f,0xebeb91107d7d2662,0x3f11211b0febebab,0x5c5c62f99ab5d5dd,0x254f00dcdc75f992,0x2abab488f42c9b9b,0x2b40dfb40df4c8f4,0xc1e3b8d8d4c4c24,0x31f355f0103b3b1e,0xf34d36b6b906b6b,0x36b6b0b439f3ab3a,0x302b40df236b6b2c,0x4ebeb0b0ebeb9011,0xd5dd3f3112011b0f,0x205c5c62f4990b05,0x4aa1d4dcdc75f399,0xb40dfb40df9b9b0b,0xdfb40df3d3d24aa,0x4c4ccccc240b0bb4,0x3b3b0c0c1e3b8d8d,0xf6f66b66b66b66b6,0xf41d40af1df618f6,0xdfa60fad3f29861d,0xa32dfa59fad7f171,0xde9f1d234f5c9bd0,0xe61dfa7f1daa2df1,0xda911ef3bf9d4f29,0xf6613b3b0e61f8d8,0xf6b6b466a6b6b31,0xb6b4661d6b6b0666,0x662c53f53f4d6696,0xb1d114ebeb07d7d2,0xeb911361df114ebe,0xfaa05d5dd3f112eb,0x71df44aa1d60f460,0x2caa293f93f9aa42,0x34f45c45c9093d3d,0x6df5c1d1d924234f,0xccc21d1d4aa6dfaa,0xd4c4cdcdc02f992c,0xf1011e3b1e61f1e8,0x1d6b6b4a0a6b6b31,0xd6b6b96b6b0bc4f4,0x8e0df26b6b2c4d04,0xfebeb0b110ebeb02,0xf112ebeb911011b0,0xb60f40aa05d5dd3,0x93f9aa054f442faa,0xd41d3d3d2caa293f,0x4d04d9090b60f0b1,0xc0b0b924234f34f4,0xccc20b0b4c1fc1f5,0xd4c4cdcdc02f992c,0x11e3b0c0c4c4c1e8,0xf6660f6b6b31f66,0xb6b6b06660f6b6b6,0xf4d6696b6b42f66a,0xab7d7d2662c53f53,0xbeb911311b0febeb,0x4f41d5d5dd3f112e,0xdf2949334ab4ab5,0xab1d41d2cf42c2c8,0x34f34f4949004ab0,0x62f62f5cabab9242,0x2f992cccc2abab4,0xc0c3e8d4c4cdcdc,0x6b6b31f066101e3b,0xd066906b6b3066a0,0xbdb0b366ab3a0f04,0x11007d7d23662c3d,0x1f31f0b031f31f90,0xfd3f0112011b0f03,0x90aa0059edf59ed,0xa209b9bab0aa0b09,0x1f0990b03d3d2c0a,0xcdc02f099205c5cc,0xf0b0b321df221dfd,0xe8d4c4ccccc2321d,0xd6f3b3b0c0c3b3b1,0x6b6b60f42fab6b9b,0x1df164dfab26ba0f,0x4f49b96bdf31f996,0xf42fab88f9b99b5,0x8fab57fab22c9046,0x1ef3bf225f0df90c,0xb0cfa11ef0e8df91,0xe06b6b31f1013b3,0xab4aba0f04d6b6b9,0xdf26b6b2c6b6b0b,0xbeb0bebeb91102e4,0x5d5dd3f11211b0fe,0xab4ab0b00b909300,0xc1f990b2cf42c202,0x1ddcdc02f9925c5c,0xdfe40df40b40b1d4,0xcccc20b0b4242e40,0xc0c1e3b1e8d4c4c,15163]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_2 : List EntM := [([w1,w7,w2,w27,w0,w4],7,2),([w1,w7,w2,w6,w0,w9,w4],7,2),([w1,w7,w2,w37,w0,w20,w4],7,2),([w1,w7,w2,w0,0xf8f0f8f0f8f0f8f0,w5,w4],7,2),([w1,w7,w2,w0,w71,w5,w4],7,2),([w1,w7,w2,w0,w74,w5,w4],7,2),([w1,w7,w2,w0,w104,w5,w4],7,2),([w1,w7,w2,w0,w17,w9,w4],7,2),([w1,w7,w2,w0,w108,w36,w4],7,2),([w1,w7,w2,w0,w108,w4],7,2),([w1,w7,w2,w0,w77,w5,w4],7,2),([w1,w7,w2,w0,w36,w9,w4],7,2),([w1,w7,w2,w0,w50,w10,w4],7,2),([w1,w7,w2,w0,w50,w4],7,2),([w1,w7,w2,w0,w57,w5,w4],7,2),([w1,w7,w2,w0,w10,w9,w4],7,2),([w1,w7,w2,w0,0xfefafefafefafefa,w5,w4],7,2),([w1,w7,w2,w0,w16,w3,w5,w4],7,2),([w1,w7,w2,w0,w16,w5,w4],7,2),([w1,w7,w2,w0,w59,w4],7,2),([w1,w7,w2,w0,w64,w4],7,2),([w1,w7,w2,w0,w30,w4],7,2),([w1,w7,w2,w0,w5,w107],7,2),([w1,w7,w2,w77,w5,w4],7,2),([w1,w7,w13,w6,w0,w3,w5,w4],7,2),([w1,w7,w13,w6,w0,w5,w4],7,2),([w1,w7,w40,w0,w5,w4],7,2),([w1,w7,w83,w0,w5,w4],7,2),([w1,w7,w27,w6,w0,w4],7,2),([w1,w7,w101,w0,w5,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_2 (decHints cap_H 3334 [0x66a06b6b31f06610,0xf04d066906b6b30,0x2c3dbdb0b466ab3a,0xeb9011007d7d2366,0x11b0f0ebeb0b0eb,0xaa005d5dd3f0112,0x9b9bab0aa0b0909,0x990b03d3d2c0aa2,0xc02f099205c5cc1f,0xb0be40dfe40dfdcd,0xb1e8d4c4ccccc240,0xb31013b3b0c0c3b3,0xb6b0bab3ab0e06b6,0x6b2ca0f04d6b6b96,0x1b0f0b00b27af26b,0x7afd3f1129091101,0x71dfab0b00b96bdf,0xaf2c202909300ab5,0xf0b1de61df1d2cf7,0xe7af9090e00bf61d,0x6f5c0b0b927af20,0x2cccc20b0b7af06f,0xe8d4c4cdcdc37f99,0xb31f6611e3b0c0c3,0xf665c6b6b466a6b6,0xf66aa2dfe4fe4f8a,0xbdb4d669dbdbfd5d,0xf5c1107d7d2662cd,0x7febebaa2df45f45,0xdd3f1121190e0115,0xdfd5fd5f5caa05d5,0x9aa09b9b57faaaa2,0x5c23d3d2caa29b9b,0xa2df489f89f02f5c,0xcadfacadf2aa2dfa,0xe8d4c4cdcdc2994a,0x6613b3b1e0c3b3b1,0xb6b60f66a6b6bcaf,0x60fdbdbb0f6660f6,0x3f4d669dbdb60f66,0xeb07d7d2662c53f5,0x110ebeb011b0feb,0xd5dd3f112ebeb911,0xb0aa09b9bb0faa05,0xaa293f93f9aa09b9,0x5cb0fb0f93d3d2c,0xd909242b0fb0f45c,0x9224234f34f44d04,0x1e8d4c4cdcdc02f9,0x6b31f6611e3b1e0c,0x660f6b6b60f66a6b,0x60f6660fdbdb42f6,0xc53f53f4d669dbdb,0xfebeb42f7d7d2662,0x9110110ebeb011b0,0xa05d5dd3f112ebeb,0x9b9b0aa09b9b42fa,0xd2caa293f93f9aa0,0x76df5c42f42f93d3,0x242f42f34f176df1,0x4d04d90916adf34f,0x2f992234f20e34f,0x1e0c1e8d4c4cdcdc,0x6a6b6bcaf6611e3b,0x2bf6660f6b6b60f6,0xdbdb60f6660fdbdb,0x2662c53f53f4d669,0x11b0febeb2bf7d7d,0xebeb9110110ebeb0,0xfaa2bf5d5dd3f112,0xa09b9b0aa09b9bb0,0xd3d2caa293f93f9a,0xffe7df5c2bf2bf93,0x92422bf2bf4fe7d,0x24234f34f44d04d9,0x8d4c4cdcdc02f992,0x31f6611e3b1e0c1e,0xf6b6b60f66a6b6b,0xf6660fdbdbc1f666,0xfe4f8af669dbdb60,0xebc1f7d7d2662ce4,0x110110ebeb0110eb,0xf5d5dd3f112ebeb9,0xaa09b9b176dfaac1,0x293f93f9aa09b9b0,0xc1f5c9093d3d2caa,0x909242c1fc1f4c1f,0x224234f34f45c05c,0xe8d4c4cdcdc02f99,0xb3dbdb11e3b1e0c1,0xf336b6b3dbdba6b6,0xc09f09f4ddbdb9c4,0xb49f8a0df2dbdb2,0x1311303011b0f0b3,0xf8a0dfd3f1129391,0x9b9b42faa0b96bd,0x39aa39b9bf61dfaa,0xb0b93d3d2caa24af,0xb8a0df06f06f5c0,0x4d90927f8a0df20b,0xf27af7af8a0df4d3,0xcdcdc37f99228a0d,0x11e3b1e0c1e8d4c4,0xb6b466a6b6bcaf66,0x4d669dbdbb0f6636,0x2cdbdb4663e4fe4f,0x9110dcf007d7d266,0xf45fd3f11245f45f,0x9aa09b9bb0faa045,0xa29b9b0aa0d5fd5f,0x5cb0fb0f93d3d2ca,0x92242b0fb0f457f0,0xdf521df4dcdc02f9,0xc1e8d4c4c242621,0x103b3b0c0c3b3b0c,0x3066a06b6bcaf066,0xdbdb0b466ab36b6b,0x2c3e4fe4f4d06690,0xf00b00b07d7d2366,0x45f45f90110011b0,0xb045f45fd3f01120,0x90aa009b9bab0aa0,0xd3d2c0aa20d5fd5f,0xdf57f05c00b0b903,0xcc240b0b621df521,0x4cdcdc02f09920cc,0x611e3b0c0c1e8d4c,0x6b6b466a6b6bcaf6,0xdb46660fdbdb4663,0xc53f53f8af665cdb,0x45fdf007d7d2662,0xf45f5c110111e011,0xa045f45fd3f11245,0xa09b9b0aa09b9b0a,0x3d2caa293f93f5ca,0xdf457f05c57f003d,0x5c0e0242a21df921,0x5c224234f34f45c0,0xd4c4c89f89f02f5c,0xb36611e3b1e0c1e8,0xf6636b6b366a6b6,0x669dbdb3663dbdbb,0xd7d2662c66f66f4d,0xf112909110dcf007,0xfaa096bdf011dfd3,0xa09b9b0aa09b9bb0,0x93d3d2caa24af09a,0x11df57f05cb0fb0f,0xe02011df2b0fb0f0,0x27af7af011df9090,0xdcdc37f9922011df,0x1e3b1e0c1e8d4c4c,0xb4669b6b6b31f661,0x69dbdb42f66ab6b6,0xbdb4663e4fe4f4d6,0xebebab7d7d2662cd,0x112ebeb911011b0f,0xb9b054f005d5dd3f,0x42c9b9b2d5fd5f99,0x62f62f5cabab988f,0x2f992c8f42abab4,0x2cf0dfbf0df4dcdc,0x3b0c0c1e8d4c4c24,0xa06b6b31f066103e,0xb466ab36b6b3066,0x4fe4f4d06690dbdb,0xb0b07d7d23662c3e,0xb90110011b0f0ebe,0x5d5dd3f01120ebe,0xaa009b9bab0aa0b,0x3d2c0aa20d5fd5f9,0x2f62f5c00b0b903d,0x40b0bcf0dfbf0df6,0xcdc02f09920cccc2,0xe3b0c0c1e8d4c4cd,0xb466a6b6b31f6611,0xbdb176df6662f6b6,0xf665cdbdb46660fd,0xd7d2662c53f53f8a,0x111e0110ebeb62f7,0xdd3f112ebeb5c110,0xaa09b9b62faa05d5,0xd5fd5f5caa09b9b0,0x5c57f003d3d2caa2,0x24262f62f462f62f,0x234f34f45c05c0e0,0x89f89f02f5c5c224,0x1e3b1e0c1e8d4c4c,0x669b6b6b481df661,0x42f66ab6b6b571df,0xdbdbf61df663dbdb,0x2662c66f66f4d669,0x1011b0fab0ab7d7d,0xf8f0dfd3f1129091,0x99b9b054f0096bd,0x88f8f0df2c9b9b29,0x8f0df57f05cabab9,0xe0c8f8f0df2abab,0xf27af7af8f0df909,0xcdcdc37f99228f0d,0x11e3b1e0c1e8d4c4,0xdbdba6b6b31fdbdb,0xdbdb0bc4f436b6b4,0xb2ce4fe4f4ddbdb9,0x1f0b49f9a0df2dbd,0x31f911311b0f31f3,0xdf59edfd3f11231f,0xa09b9b42faa0b59e,0x93f93f9aa49b9b4a,0x5c0b0b93d3d2caa2,0x27f420b0b4c1fc1f,0x24234f34f4949004,0x8d4c4cdcdc02f992,0xdb6bdb1e3b1e0c1e,0xa0fdb97fdb0bab6b,0x9a61dfb0f0b49fdb,0x9b99b96fab0bd3f2,0xf0b57f0b2bf0b88f,0xf61df234f90bd027,0xdda11ef3bf9d4f29,0xb3bdd4cea11ef8d8,0xb9b6b6b31fdbdb13,0xb0bab4ab6b6b4dbd,0xe4fe4f4ddbdb9dbd,0xb49fd40df2dbdb2c,0x1461df11b0febeb0,0x5d5dd3f112ebeb91,0x9b9b49b9bab0b40b,0xf42c9b9b2d5fd5f9,0x4c1fc1f5c0b0b988,0x494900427f420b0b,0xc02f99224234f34f,0xb1e0c1e8d4c4cdcd,0x6b6b31f066101e3,0xb366ab36b6b3066a,0xf5df4d06690dbdb0,0xd7d23662c32f5df2,0x11b0f031f31f0b07,0x112031f31f901100,0xb059edf59edfd3f0,0x90aa009b9bab0aa0,0x3d3d2c0aa204af0,0xdfc1fc1f5c00b0b9,0xd0df0b0b0d0dffc0,0xdc02f09920cccc20,0x3b0c0c1e8d4c4cdc,0xa06b6b31f066101e,0xb466ab36b6b3066,0x6f66f4d06690dbdb,0xb0b07d7d23662c36,0xb90110011b0f0ebe,0x5d5dd3f01120ebe,0xaa009b9bab0aa0b,0xaa20236df236df9,0xf5c00b0b903d3d2c,0xb511df411df62f62,0x5f09920cccc240b0,0xc0c1e8d4c4cdcdc7,0xb6bcaf066101e3b0,0x66ab36b6b3066a06,0x4f4d06690dbdb0b4,0x7d7d23662c3e4fe,0x110011b0f00b00b,0xfd3f0112045f45f9,0xb9bab0aa0b045f45,0xa20d5fd5f90aa009,0xc00b0b903d3d2c0a,0x911df2b6df2b6df5,0xcccc240b0ba11df,0xd4c4cdcdc02f0992,0x66101e3b0c0c1e8,0xb3066a06b6b57edf,0xdbdb0b366ab36b6,0x53f57cdf06643cdf,0xb07d7d23662c353f,0x1b0f043edf43edf0,0x43edf43cdf011001,0xedfd3f0112043edf,0xbab0aa0b043edf43,0x93f43cdf0aa009b9,0xf03d3d2c0aa2093f,0x1f83ddf00b0b43cd,0x9f0b0b99f99fc1fc,0xdf02f02020cccc29,0xef6c11ef43cdf43c,0x11ef1e7c11ef6c11,0x66101e3b8c11ef8c,0x3066a06b6b59fdf0,0xdbdb0b466ab36b6b,0xf53f59ddf06657f0,0xb07d7d23662c353,0x7f0110011b0f00b0,0x112045fdf45fdf5,0xb045fdf45fdfd3f,0x7f0aa009b9bab0aa,0x3d2c0aa2093f93f5,0xfc1f57f00b0b003d,0xb0ba21df921dfc1,0xf057f57f20cccc24,0x11ef45ddf45ddf02,0x1eac11ef9c11ef9c,0x1e3bbc11efbc11ef,0xf6b1d6b60f20f20f,0xf9c26ba0f6b6b74,0xdf9c9b61dfc0f1dc,0x71df229f5c9409ec,0xda32dfa59fad7fa3,0xa7f1daa2df1de9f1,0xef3bf9d4f29071df,0x13b3b1e61f8df911,0x60f6b6b58f55f74f,0xb41d41d6b6b460f4,0xfc81df4d6b6b96b6,0x2350df26b6b2ca0,0x8f58f1d11458f58f,0xf58f911561df1145,0xedf51edfd3f11258,0x9f29f45c45c90951,0xf9aa4471df442422,0x1d93d3d2aa493f93,0xd4aa6dfaa6df5c1d,0xdc02f992cccc21d1,0xb3e61f8d8d4c4cdc,0xb31f60f66160f1e3,0xb60f60f66a60f6b6,0x54f60f66ab60f6b6,0xf4d60f66960f6b6b,0x260f662c60f53f53,0x1b0f4ebebab37d7d,0x31123ebeb9311331,0xbab4aa1d45d5dd3f,0xf93f93f94aa339b9,0xd3d24aad80dfc80d,0x62f62f5c4abab933,0x24ababd80dfc80df,0xdcdc02f39923cccc,0x1e3b0c0c1e8d4c4c,0x66a06b6b31f06610,0xf66ab60f6b6b60f0,0xf4d06690dbdb0b60,0x260f662c60f53f53,0x1b0f0ebeb0b07d7d,0x1120ebeb9011001,0xbab0aa0b05d5dd3f,0x93f93f90aa009b9,0xb0b903d3d2c0aa2,0xdfcb0dfc1fc1f5c0,0x920cccc240b0bdb0,0xe8d4c4cdcdc02f09,0x355f0101e3b0c0c1,0x4d36b6b906b6b58f,0x6b0b439f3ab3a0f3,0xe40df236b6b2c36b,0xb058f58f9011302,0x112011b0f458f58f,0xb051edf51edfd3f3,0x399205c5cc1f4990,0xb0b4aa1d4dcdc02f,0x4aae40dfe40df9b9,0xbe40dfe40df3d3d2,0xd8d4c4ccccc240b0,0x6103b3b0c0c1e3b8,0xf066a06b6b58f06,0xb60f66ab60f6b6b6,0x18f04d06690dbdb0,0x7d7d260f662c60f,0x11b0f058f58f0b,0xf0112058f58f9011,0xa0b051edf51edfd3,0x3f90aa009b9bab0a,0x3d3d2c0aa2093f9,0xdfc1fc1f5c00b0b9,0xcc240b0b9d0df8d0,0x4cdcdc02f09920cc,0x1e3b0c0c1e8d4c]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_3 : List EntM := [([w1,w7,w6,w0,w17,w5,w4],7,2),([w1,w7,w6,w0,w36,w5,w4],7,2),([w1,w7,w6,w0,w10,w3,w5,w4],7,2),([w1,w7,w6,w0,w10,w5,w4],7,2),([w1,w7,w6,w0,w16,w3,w5,w4],7,2),([w1,w7,w6,w0,w16,w5,w4],7,2),([w1,w7,w6,w0,w9,w4],7,2),([w1,w7,w6,w0,w38,w5,w4],7,2),([w1,w7,w6,w0,w69,w5,w4],7,2),([w1,w7,w6,w0,w12,w5,w4],7,2),([w1,w7,w0,w9,w75,w4],7,2),([w1,w100,w2,w0,w9,w4],7,2),([w1,w48,w6,w0,w3,w5,w4],7,2),([w1,w8,w2,w13,w0,w3,w5,w4],7,2),([w1,w8,w2,w13,w0,w3,w4],7,2),([w1,w8,w2,w56,w0,w3,w4],7,2),([w1,w8,w2,w40,w0,w3,w4],7,2),([w1,w8,w2,w24,w6,w0,w4],7,2),([w1,w8,w2,w24,w0,w4],7,2),([w1,w8,w2,w22,w0,w10,w3,w4],7,2),([w1,w8,w2,w29,w0,w12,w4],7,2),([w1,w8,w2,w0,w71,w3,w4],7,2),([w1,w8,w2,w0,w74,w3,w4],7,2),([w1,w8,w2,w0,w85,w57,w4],7,2),([w1,w8,w2,w0,w85,w4],7,2),([w1,w8,w2,w0,w34,w10,w4],7,2),([w1,w8,w2,w0,w34,w4],7,2),([w1,w8,w2,w0,w36,w3,w4],7,2),([w1,w8,w2,w0,w86,w3,w4],7,2),([w1,w8,w2,w0,w16,w3,w5,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_3 (decHints cap_H 3113 [0xf6b6b58f55f60f1,0xd34d6b6b939f60f6,0xb2320df26b6b2c4,0xebeb011b0f58f58f,0x11258f58f9113114,0xaa451edf51edfd3f,0xa49b9b4aa49b9b0b,0x3d3d2aa493f93f9a,0xb4c1fc1f5c0b0b9,0x44d44d90927f420b,0xc02f99224229f29f,0xb1e0c1e8d4c4cdcd,0xb6b91fdf55f011e3,0xf460f6b6bb0f3436,0xf34d6b6b96b6b460,0x2250df26b6b2ca0,0xfdf91fdf9113dcf4,0xfdf91fdfd3f11291,0x4aa49b9bb0faa491,0xa493f93f9aa49b9b,0x45cb0fb0f93d3d2a,0x304242b0fb0f457f,0x99224229f29f4949,0xc1e8d4c4cdcdc02f,0xfab20f20f1e3b1e0,0xba0f6b6b06b60f54,0x29c61df764dfab26,0xb60fab171df9ecdf,0xab88f9b99b96f9b9,0x40c8fab57fb0fb0f,0xd4f29571df229f90,0xef8d8df911ef3bf9,0x3b3bdde911effa11,0xb4ab6b6b31f55f01,0x460f460f6b6b54fa,0xf32f4d6b6b96b6b,0xab2340df26b6b2ca,0x11661df11b0febeb,0x45d5dd3f112ebeb9,0x460f9b9bab271df4,0x5f99b9b49b9b460f,0xb988f429b9b4d5fd,0xabab462f62f5caba,0xf29f4949304c8f42,0xcdcdc02f99224229,0xf1e3b1e0c1e8d4c4,0x6b74f39f39f20f20,0xf764df0b26ba0f6b,0x71df9ecdf9c9d61d,0xb88f9b99b96f9b3,0x4027f0b57f0b2bf,0x9d4f29671df229f9,0x1ef8d8df911ef3bf,0xf74f13b3bdd4cea1,0xb39f4ab6b6b58f55,0x81df4d6b6b96b6b0,0xd40df26b6b2ca0fd,0xdf11b0f58f58f0b2,0xf11258f58f911761,0xdf4451edf51edfd3,0x4d5fd5f99b9b4471,0x5c0b0b988f429b9b,0x27f420b0b4c1fc1f,0x24229f29f4949304,0x8d4c4cdcdc02f992,0x55f0101e3b1e0c1e,0xb339f3ab36b6b9c3,0xf34d36b6b906b6b0,0x27af236b6b2c3a0,0x113011b0f39c9c0b,0x6fd3f311209c9c90,0x1dfaa1d071df16f1,0xf393aa309b9b0b67,0x3d27afaa7af7af4a,0x6f06f5c30b0b903d,0xc27af0b0b7af7af0,0xcdcdc37f39920ccc,0x11e3b0c0c1e8d4c4,0xbab4ab6b6b31f10,0xb6b96b6b40e06b6b,0xdf26b6b2ca0f04d6,0x11b0febeb0b2a40,0xd5dd3f112ebeb911,0x6f96f0bd7fd7f1d5,0xfd7f0d7fd7f40e09,0x7f4236df236df9d7,0x24adf24adf2d7fd,0x5c0b0b9abab40b0b,0xcccc20b0b4c1fc1f,0x22cf42c202909300,0xe8d4c4cdcdc02f99,0x8f55f013e3b0c0c1,0xb6b0b39f4ab6b6b5,0xb2ca0f8c4d6b6b96,0xf58f0b2f40df26b6,0xf58f9118c11b0f58,0xedf51edfd3f11258,0xf96f0bd7fd7f1d51,0xf236df9d7fd7f496,0x4adf2d7fd7f4236d,0xb0b41d1d424adf2,0xb4c1fc1f5c0b0b9,0x9f4949304cccc20b,0xcdc02f99224229f2,0xc4c0c0c1e8d4c4cd,0x6b6b9c55f011e3b4,0xf6b6b2bfe9f4e9f,0xd6b6b96b6b460f46,0xdf26b6b2ca0f8c4,0xc11b0f9c9ce9f205,0xdfd3f1129c9c9118,0x2bfaae9f91fdf91f,0x9aa49b9b4aa49b9b,0xf93d3d2aa493f93f,0xb6df2b6df5ce9fe9,0xdf2cadf2e9fe9f42,0x29f29f49493042ca,0xc4cdcdc02f992242,0x6101e3b1e0c1e8d4,0xb366ab36b6b9c06,0x66f4d0664af0dbdb,0x2c36b6b3066a066f,0x9c9c0b07d7d2366,0xc9c90114af011b0f,0x16f16fd3f011209,0x6f06f5c00b0b4af,0x1dfabab9b00b0ba0,0xe11df0b0be11dfe1,0x7f04af4af20cccc2,0xaa2025adf25adf3,0xdc11ef4c4c3d3d2c,0x103e3b0c0cdc11ef,0x3066a0d6fd6f3066,0xdb0b366ab3d6fd6f,0x66f66fb4f06690db,0xb00b07d7d23662c3,0xb4f011001142f00,0xdf16bdf01120b4f,0xbab0aa0b016bdf2d,0x4af0b4f0aa009b9,0xbb4f03d3d2c0aa2,0x2d0df06f06f5c00b,0xc22d0df0b0b2d0df,0xf37f0b4fb4f20ccc,0x1ef4c4c59adf59ad,0x7c1e23f0c0c1e5c1,0xb1d41d6b6b9c20f0,0x96b6bcaf1016b6b0,0x6b6b2ca0f04d6b6b,0xb0f9c9c0b2180df2,0x9c9c160f00c0fc0f,0xf2c9c9c29c9c9300,0xb7b0baa1d16f16,0x3f93f9aa0d7f01aa,0xf10b0b03d3d2aa49,0xfc1f5c0b0b901f01,0x9110cccc20b0b4c1,0xf45f51f11245f45f,0x4c4cdcdc02f99245,0x1e3bdddd0c0c1e8d,0x6b66b620f6691df6,0x40af1df618f6f6f6,0xfa11fa75f2eb141d,0x32dfa59fd7fa771d,0x9f1d219f70f01eba,0xeb1a7f1daa2df1de,0xba911ef3bf2d4feb,0xd6693b3b0e61f3b3,0xb6b466aa0fe81df4,0x4661d6b6b06611f6,0x84f84f31f6616b6b,0xc5c49907d7d2662c,0x861df15c5c4991d5,0xdcdc75f99299eb1,0xf44aa1d11f411faa,0xa252f52f1aa4871d,0x4141eb0eb3d3d2ca,0x11d1deb24219f19f,0xcccc21d1d4d9fd9f,0x3b4c4c5d5d51f112,0x6b6b93b3b3e61f1e,0x41d6b6b4a0a4d04d,0xb31f1016b6b0bc4f,0x29e0df26b6b2c6b6,0x76df990b4d4d0990,0xf99299eb1015c5c1,0xb11f40aa0dcdc75,0x52f1aa054f442faa,0xd41d3d3d2caa252f,0x101eb0eb0b11f0b1,0xb0beb24219f19f4,0xccc20b0b401f01f1,0xb4c4c5d5d51f112c,0xbdddd0c0c4c4c1e3,0x611fa0f34d6693b3,0x6b06611f6b6b11f6,0x6616b6b42f66ab6b,0x7d2662c84f84f31f,0x1315c5c62f99ab7d,0x1ddcdc75f99299eb,0x2141334ab4ab54f4,0xd41d2cf42c2e80df,0x19f4141004ab0ab1,0xb0f1ababeb24219f,0x112cccc2abab4b0f,0xc3e3b4c4c5d5d51f,0x6b6b93b3bdddd0c0,0x1f10120f00a0f04d,0x6b6b0bab4ab6b6b3,0x1012b50df26b6b2c,0x25c5c62f990b99eb,0xb101300dcdc75f99,0xf42c202ab4ab0b00,0x1121101febeb0b2c,0xb40b1d41d5d5d51f,0x4242b50dfb50df40,0xe3b4c4ccccc20b0b,0x6903b3b0c0c1edd1,0x6b3066a0a0f04d06,0xb36b6b31f066106b,0x3662c3dbdb0b466a,0xb099eb010107d7d2,0x99205c5c62f0990,0x1010aa00dcdc75f,0xaa209b9bab0aa0b,0x1f0ebeb0b03d3d2c,0xf5d5d51f01120110,0xc240b0bb50dfb50d,0xcdddd1e3b4c4cccc,0x91df9ba0f3b3b0c0,0xf1f81df11f42fab2,0xd4d162fab22c476d,0x6f9b54f49b17bdf4,0x1411f42fab88f9b9,0xc8fabdcfab22ceb,0x3b3b76fd4f228bf1,0x693bdd0cfa11ef4c,0x16b6b466aa0f04d6,0x66e9f12f12fcaf66,0xdb31f66ebdbdb2bf,0x5f9917d7d2662cdb,0xc45fdf99e9f5c5c4,0x75f99299eb0e05c5,0xae9f96f01aa0dcdc,0xb9bebaa09b9bdcfa,0x51f1123d3d2caa29,0xdf2e9fe9f445f45f,0x5d2ebeb42cadf2ca,0xb3ef3f1e3b4c4c5d,0x1f66a4d04d6693b3,0xbdb42f6611f6b6b1,0x661dbdb11f6611fd,0x7d2662c84f84f31f,0x5c5c176df9942f7d,0x299eb1014d4d0990,0xb42faa0dcdc75f99,0xf1aa09b9b0aa09b9,0xeb3d3d2caa252f52,0x19fb0fb0f142f42f,0xb16adf19f242f42f,0x19f20e19f101eb0e,0xb4c4c5d5d51f1122,0x93b3bdddd1e0c1e3,0xb6b11f66a4d04d66,0x11fdbdb01f6611f6,0xfcaf661dbdb11f66,0x1f7d7d2662c12f12,0x4d4d09905c5c0990,0xcdc75f99299eb101,0xaa09b9bb0faa01fd,0x252f52f1aa09b9b0,0xf12bf0eb3d3d2caa,0xb24201f01f401f01,0x4219f19f4101eb0e,0xb4c4c5d5d51f1122,0xc3b3bdddd1e0c1e3,0x6b466a87f08af665,0xdbdb176df6662f6b,0x466312f12f31f661,0xf007d7d2662cdbdb,0x5c5c25c5ceb10157,0xb62faa089f89f75f,0xb0aa096f01aa09b9,0x2feb3d3d2caa29b9,0x4262f62f410162f6,0x31df45d5d51f1122,0xe3b4c4c242e31dfd,0xc03b3b1ef3f0c0c1,0x66a087f08af0665,0xbdb0b466ab36b6b3,0x312f12f31f06610d,0xb00b07d7d23662c,0xceb010105c5c62f0,0x89f75f05c5c205c5,0x9b9bab0aa0b089f,0x2c0aa2096f010aa0,0xf10100b0beb03d3d,0xc240b0be31dfd31d,0xc5d5d51f01120ccc,0x3ff3f0c0c1e3b4c4,0x9ba0f04d6693b3bf,0xdb42f66ab6b6b466,0x6312f12f31f661db,0xb7d7d2662cdbdb46,0x9eb1015c5c62f99a,0x54f00dcdc75f9929,0xc9b9b296f019b9b0,0xfb0f1ababeb88f42,0xf112c8f42abab4b0,0x1dfff0df45d5d51,0xc0c1e3b4c4c2420,0x4d066903b3b1ef3f,0xb36b6b3066a0a0f0,0xf06610dbdb0b466a,0xd23662c312f12f31,0x5c5c62f0990b07d7,0x5f0992099eb01010,0xb9bab0aa0b0dcdc7,0xaa2096f010aa009,0xf100b0beb03d3d2c,0xb001dfff0dfb0fb0,0x1f01120cccc240b0,0xc0c1e3b4c4c5d5d5,0x4d6693b3bf3ff3f0,0xf6636b6b466aa0f0,0xdbdb46611fdbdbb0,0x662c84f84fcaf661,0x5c5c099b0f7d7d2,0xf9929945f101991e,0x9b9bb0faa0dcdc75,0xd7f01aa09b9b0aa0,0xf1dcf003d3d2caa2,0x242b0fb0f4b0fb0,0x224219f19f41010e,0xb4c4c45f45f51f11,0xc3b3bdddd1e0c1e3,0xdbdbaa0f34ddbdb5,0xdb0bc4f462f6b6b4,0x12f12f31fdbdb1db,0xb49f1b0df2dbdb2c,0xb1315c5c62f4d4d0,0xcdf75f4d4d24d4de,0x9b42faa0b59cdf59,0x2f1aa49b9b4aa09b,0xbeb3d3d2caa252f5,0x20b0b401f01f10b0,0x9f19f414100427f4,0x4c5d5d51f1122421,0x3bdddd1e0c1e3b4c,0xab20fdb991dfdb3b,0xdbf96dfdb97fdb0b,0xb75f2eb162f0b49f,0xf9b0a6df96f9bab0,0xbfd5df0b2bf0b88,0xeb1219f70f01027f,0xbda11ef3bf2d4feb,0xb3bdd4cea11ef3b3,3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_4 : List EntM := [([w1,w8,w2,w0,w16,w3,w4],7,2),([w1,w8,w2,w0,w51,w4],7,2),([w1,w8,w2,w0,w58,w4],7,2),([w1,w8,w13,w6,w0,w3,w5,w4],7,2),([w1,w8,w13,w6,w0,w3,w4],7,2),([w1,w8,w40,w0,w3,w4],7,2),([w1,w8,w24,w6,w0,w4],7,2),([w1,w8,w83,w0,w3,w4],7,2),([w1,w8,w6,w0,w17,w3,w4],7,2),([w1,w8,w6,w0,w57,w3,w4],7,2),([w1,w8,w6,w0,w10,w3,w5,w4],7,2),([w1,w8,w6,w0,w10,w3,w4],7,2),([w1,w8,w6,w0,w16,w3,w5,w4],7,2),([w1,w8,w6,w0,w16,w3,w4],7,2),([w1,w8,w6,w0,w3,w38,w4],7,2),([w1,w8,w6,w0,w3,w69,w4],7,2),([w1,w8,w6,w0,w3,w12,w4],7,2),([w1,w8,w6,w0,w3,w45,w4],7,2),([w1,w8,w6,w0,w3,w84,w4],7,2),([w1,w8,w6,w0,w3,w20,w4],7,2),([w1,w8,w0,w105,w3,w4],7,2),([w1,w8,w0,w10,w3,w38,w4],7,2),([w1,w82,w6,w0,w3,w5,w4],7,2),([w1,w2,w13,w24,w0,w3,w5,w4],7,2),([w1,w2,w13,w24,w0,w5,w4],7,2),([w1,w2,w13,w27,w0,w3,w5,w4],7,2),([w1,w2,w13,w27,w0,w3,w4],7,2),([w1,w2,w13,w6,w0,w9,w3,w4],7,2),([w1,w2,w13,w0,w9,w3,w5,w4],7,2),([w1,w2,w13,w0,w9,w3,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_4 (decHints cap_H 3010 [0xba0ff81df4ddbdb9,0xbab4ab6b6b4dbdb9,0x12f31fdbdb1dbdb0,0xfa50df2dbdb2c12f,0xdf15c5c62f990b49,0xdc75f99299eb1a61,0x9b49b9bab0b40bdc,0xf42c9b9b296f419b,0x401f01f10b0beb88,0x414100427f420b0b,0xd51f11224219f19f,0xd1e0c1e3b4c4c5d5,0xf04d066903b3bddd,0xbd1f6b6b3066a0a0,0xf06610dbdb0b466a,0xd23662cd1f6b6b31,0x5c5c62f0990b07d7,0x5f0992099eb01010,0xb9bab0aa0b0dcdc7,0x34df234df10aa009,0xbeb03d3d2c0aa202,0x9f99fb0fb0f100b0,0x1120cccc240b0b9,0xc1e3b4c4c5d5dd3f,0x665c03b3b8d8d0c0,0x6b3066a087f08af0,0xdbdb0b466abd1f6b,0x1f12f12f31f06610,0xb00b07d7d23662cd,0xeb010105c5c62f00,0x9f75f05c5c205c5c,0x9b9bab0aa0b089f8,0xc0aa204af010aa00,0xdf100b0beb03d3d2,0x1dfa31df2b4df2b4,0x1120cccc240b0bb3,0x1e3b4c4c5d5d51f0,0xf3b3bf3ff3f0c0c,0xf20f1d20f11fe3f2,0x20f191df20f55f55,0x9ceb1c0f1dc0f9c2,0xdf2d8f401eb1fedf,0x32dfa59fad7fa971,0xf1daa2df1de9f1da,0xef3bf2d4febeb1a7,0xf1e2b11ef82ff911,0xf43f20f20f982f82,0xf411f411f5af091d,0xf20f41d41d20f20,0xf20f31f55f74f12,0x2f50df220f20f2c2,0x3f1d5c5c443f43f0,0x1b61df15c5c443f4,0xf43f43f243f43feb,0x141eb0eb4cf4cf75,0x71df44242d8fd8f4,0xd2aa452f52f1aa4a,0xd9fd9f11d1deb3d3,0x51f112cccc21d1d4,0xef82f82f4c4c5d5d,0x911f82f82f5e2b11,0x6a11fa0f34d11f66,0x11f20f20f11f11f6,0x20f20f54f11f66ab,0xf84f31f11f66111f,0xd7d211f662c11f84,0x135c5c62f499ab37,0xc75f3992399eb313,0x39b9bab4aa1d4dcd,0xe80df52f52f14aa3,0xeb33d3d24aaf80df,0x764df764df14abab,0x24ababf80dfe80df,0x5d5d51f31123cccc,0xddd0c0c1e82f4c4c,0x320f20f9082f82fd,0x1f355f0105af343f,0xb439f3ab320f20f3,0x20f20f2c320f20f0,0xfeb013102b50df23,0xf443f43f0b043f43,0xf343f43f205c5c62,0x4ebeb0b04cf4cf75,0xd5d51f311201101f,0xdf9b9b0b4aa1d45,0xf3d3d24aab50dfb5,0xc240b0bb50dfb50d,0xedd82f82f4c4cccc,0x669082f82f0c0c1,0xf11f066a05af043f,0xb11f66ab11f20f20,0x20f31f06610dbdb0,0x7d211f662c11f20f,0xc62f043f43f0b07d,0x43f43feb010105c5,0xf4cf75f043f43f20,0x9b9bab0aa0b04c,0xc0aa2052f52f10aa,0x1f100b0beb03d3d2,0xbfb0dfeb0df01f0,0x51f01120cccc240b,0xc0c1e82f4c4c5d5d,0xf20f982f82fdddd0,0xf11f11f43f343f20,0xf20f31f55f11f139,0x420df220f20f2c20,0x5c176df43f43f0b2,0xb13143f43f49905c,0x5f43f43f243f43fe,0x9b9b0baa44cf4cf7,0xf52f1aa49b9b4aa4,0xb0beb3d3d2aa452,0x7f420b0b401f01f1,0xd8fd8f4141eb0eb2,0xc4c5d5d51f112242,0x2fdddd1e0c1e82f4,0x1ddf20f20f5c82f8,0xdf62f462f81ddf39,0x11f411f20f20f176,0xf31f55f0120f20f4,0xdf220f20f2c20f20,0x5ceb13157f402e50,0xf91ddf75f5c5c25c,0xa49b9b62faa491dd,0x52f52f1aa49b9b4a,0x62f62feb3d3d2aa4,0x30424262f62f4141,0x112242d8fd8f4141,0x1e82f4c4c5d5d51f,0xf82f82fdddd1e0c,0xf20f11f54fab6cf2,0xb220f32f20f55f55,0x1df1fedf2eb162fa,0x9b96f9b9b11fab77,0xbdcfab88f9b0a6df,0x8f4010c8f62f62fa,0xef3bf2d4febeb12d,0xfa11ef82f82ff911,0xf982f82fdde911ef,0xba0f291df4d20f20,0x11f20f20f54fab4a,0x55f0120f20f411f4,0xf20f2c20f20f31f,0xc62f99ab2540df22,0x9299eb1c61df15c5,0xb871df44dcdc75f9,0xb9b411f411f9b9ba,0x9b9b496f419b9b49,0x64df1ababeb88f42,0xc8f42abab4764df7,0x242d8fd8f4141304,0x2f4c4c5d5d51f112,0x2f82fdddd1e0c1e8,0x55f39f39fe3f20f8,0xb220f491df20f55f,0xdf1fedf9ceb162f0,0xb0a6df9b96f9b971,0xfd5df0b2bf0b88f9,0xeb12d8f401027f0b,0xff911ef3bf2d4feb,0xfdd4cea11ef82f82,0xf43f20f20f982f82,0xf0b39f4ab5af391d,0xf31f55f74f120f20,0xdf220f20f2c20f20,0xc62f43f43f0b2a50,0xf43feb1d61df15c5,0xf4cf75f43f43f243,0x419b9b4a71df444c,0xbeb88f429b9b496f,0x20b0b401f01f10b0,0x8fd8f414130427f4,0x4c5d5d51f112242d,0xfdddd1e0c1e82f4c,0x43f20f20f982f82,0x20f20f0bab4ab5af,0x40e020f20f31f101,0xf220f20f2c20f20f,0x62f43f43f0b2650d,0x243f43feb1015c5c,0xd4cf4cf75f43f43f,0x7f000b40b52f52f1,0xf52f40e052f52f1d,0xf24cdf252f52f452,0x1f01f10b0beb24cd,0xb0b4abab40b0b00,0x25d5d51f112cccc2,0xe82f4c4c2cf42c20,0x982f82f1edd0c0c1,0xab5af8c43f20f20f,0x5f0120f20f0b39f4,0xf20f2c20f20f31f5,0x3f43f0b2160df220,0x3feb18c15c5c62f4,0xcf75f43f43f243f4,0xb40b52f52f1d4cf4,0xdf252f52f4d7f040,0xf10b0beb24cdf24c,0x40b0b41d1d401f01,0xd51f112cccc20b0b,0xc4c242d8fd8f45d5,0x2f1edd0c0c1e82f4,0x8c43f20f20f982f8,0x20f01fd9f4d9f5af,0xf20fcaf55f0120f,0xc20f20f411f411f2,0x1f2260df220f20f2,0x18c15c5c443f43f0,0x43f434043f43f45f,0x4cf75f43f43f243f,0x49b9b01faad9f4cf,0xb9b4aa452f52f1aa,0xf4e9f043d3d2aa49,0x2ccdf2ccdf201f01,0xd8f445f45f51f112,0xc1e82f4c4c242d8f,0x6b982f82f1edd0c0,0xb0bab4aba0f04d6b,0xf006b6b31f1016b6,0xdf26b6b2c6b6b420,0x15c5c62f990b2950,0xdcdc75f99299eb10,0xf0a6df0b59f59f1d,0x34df159f59f00a6d,0x59f59f40e0234df2,0xadfa4adf259f59f4,0x1f01f10b0beba4,0xc20b0b4abab40b0b,0xd51f112110300ccc,0x4c4c2cf42c2025d5,0x1e3bdddd0c0c1e3b,0x5affcf43f20f20f9,0x120f20f0b39f4ab,0xf2c20f20f31f55f,0x43f0b2c50df220f2,0xfeb1315c5c62f43f,0xf75f43f43f243f43,0xf0b59f59f1d4cf4c,0x59f59f40a6df0a6d,0xf59f4234df234df1,0xbeba4adfa4adf259,0x41d1d401f01f10b0,0x40cccc20b0b40b0b,0xf45d5d51f1121143,0xe82f4c4c242d8fd8,0xc82f82f1edd0c0c1,0xfe3ffcf9c20f20f5,0xffd5dfaa2df4aa2d,0x20f31f55f0120f20,0xf20f411f411f20f,0x2d50df220f20f2c2,0x5c5c62f9c9caa2df,0x5f5c5c25c5ceb131,0xaa2df91ddf91ddf7,0xf1aa49b9bfd5dfaa,0xaa49b9b4aa452f52,0xa2dfaa2dfeb3d3d2,0x2df42b4df2b4df1a,0xadfacadf2aa2dfaa,0x5d51f112114340ac,0x4c4c242d8fd8f45d,0xc0cdddd0c0c1e82f,0xf04d0669082f82f0,0xa0dbdb0b466ab3a0,0x6696f012f12f3066,0x3662c384f84f31f0,0xdf62f0990b07d7d2,0x96f096f08b4df8b4,0xcdc75f0992099eb0,0xb0abab9b00b0ba0d,0xdf764df96f00b0be,0xb0b141df041df764,0xf96f0aa00cccc240,0x3d3d2c0aa2052f52,0x5d5d51f096f96f20,0xec11efec11ef4c4c,0xec11efec11ef0c0c,0xec11efec11efdddd,0x42f66aba0f04d669,0x6fdbdb46652fdbdb,0x669b84f84f31f669,0x7d7d2662c84f84f4,0xb4df8b4df62f99ab,0xf99299eb96f096f8,0xf96fababebdcdc75,0x9b54f00764df764d,0xc8f42abab4abab,0xb0e052f52f96fd7f,0xf252f52f452f52f9,0x96f96f224cdf24cd,0xf42c9b9b25d5d51f,0x11efec11ef4c4c88,0xec11ef1edd1e0cec,0x6b9c20f07cec11ef,0x1016b6b0b1d41d6b,0x8af6b6b5c6b6b31f,0x780df26b6b2c87f0,0xc0fc0f62f9c9c0b2,0xc5c11f009c9c1300,0x16f16f2c9c9c29c9,0x2f1aa00b7b0baa1d,0xaa459f05caa052f5,0xf01f10b0beb3d3d2,0x4c1fc1f5c0b0b001,0xeb5c110cccc20b0b,0xc5c25d5d51f112eb,0x1f4c4c89f89f02f5,0xb66b620f61e3b5e6,0x1df618f6f6f66b66,0xfac0f9c9cac0faaf,0x4040a32dfa59fad7,0x9c71df41d2ecf5c9,0xaa2df1de9f1d51f2,0xf51f29d71dfa7f1d,0xb11efa911ef3bf51,0xb9c66a3b3b1e61f3,0x6616b6b06660f6b6,0x6b6b4661d6b6b31f,0x2662c53f53f4d669,0xc0fc0f60faa07d7d,0xc0f4aa1d9c9c1aa4,0xaa293f93f9aa4c0f,0x9141eb0eb3d3d2c,0x242ecfecf45c45c9,0x11b71df114ebeb1d,0x95d5d51f112ebeb9,0xaa6dfaa6df5c1d1d,0x2f992cccc21d1d4,0xe61f3b3b4c4cdcdc,0xdf6b6b620f61e3b3,0xf618f6f6f66b6691,0xc0f9c9cac0faaf1d,0x40a32dfa59fad7fa,0xb141d2d10df401eb,0xa2df1de9f1d02f2e,0xf2d4febeb1a7f1da,0x1f3b11efa911ef02,0xa3b3bdd4b11ef3b6,0x6b06611f6b6b9c66,0xda0f591df4d6696b,0x4f31f6616b6b4661,0xaa07d7d2662c84f8,0xc9c9aa4c0fc0f11f,0x1aa4c0fc0f4aa1d9,0x93d3d2caa252f52f,0x4141eb0eb5c45c90,0x91d242d10dfd10df,0x9eb1c71df15c5c49,0xd1debdcdc02f9929,0xcc21d1d4d9fd9f11,0x4c4c5d5d51f112cc,0xc3b3b61f61f3b3b,0xf2f20f3b3bdddd0c,0xbd6f1a0f6b6b1d6b,0x61dfc0f1dc0f9c26,0x5c92cf9c1071df9b,0x1df081df2e10df10,0xf1d2f5f1d71df9c7,0xf9a7f1de9f1d2b4d,0x2ff911efd4f143cd,0x20f63bdd3b0e61f8,0x6f6f666f6b6b66b6,0xdfac0faaf1df618f,0xfa59fad7fa9ca4b8,0x2a9f70f01040a32d,0xdf1de9f1d2b8df1d,0x35df37f2a7f1daa2,0xfa911ef3bf2d4f10,0xbdd3b61f61f3b11e,0x6f2f6b6b9c66a3b3,0xbe71df661d6b6b06,0x6166f66f4d6696b6,0xd2662c84f84ff5f6,0xdc0fc0ff2faa07d7,0xdfc0fc0ff71dfaa1,0xae61df9c9c9aa861,0xd3d2caa252f52f1a,0xd2f5c26f5c9093,0x5f2a9fa9ff5f1bd1,0xdf2b8df5c1d1d92f,0x9fd9f11d1dd2f2b8,0x992cccc21d1df5fd,0xf5f51f112dcdc37f,0x1e61f3b3b4c4cd4f,0x3b3bdddd3b3b]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_5 : List EntM := [([w1,w2,w13,w17,w3,w5,w4],7,2),([w1,w2,w13,w10,w3,w5,w4],7,2),([w1,w2,w13,w16,w3,w5,w4],7,2),([w1,w2,w56,w0,w9,w3,w4],7,2),([w1,w2,w109,w40,w0,w5,w4],7,2),([w1,w2,w109,w0,w5,w4],7,2),([w1,w2,0xecec0000ecec0000,w40,w0,w3,w4],7,2),([w1,w2,w40,w0,w9,w3,w4],7,2),([w1,w2,w52,w24,w6,w0,w4],7,2),([w1,w2,w52,w24,w0,w4],7,2),([w1,w2,w52,w6,w0,w3,w4],7,2),([w1,w2,0xee00cc00ee00cc00,w0,w5,w4],7,2),([w1,w2,w24,w27,w6,w0,w4],7,2),([w1,w2,w24,w27,w0,w4],7,2),([w1,w2,w24,w6,w0,w9,w4],7,2),([w1,w2,w24,w0,w17,w5,w4],7,2),([w1,w2,w24,w0,w10,w5,w4],7,2),([w1,w2,w24,w0,0xfef0fef0fef0fef0,w5,w4],7,2),([w1,w2,w24,w0,w16,w3,w5,w4],7,2),([w1,w2,w24,w0,w16,w5,w4],7,2),([w1,w2,w24,w0,w9,w4],7,2),([w1,w2,w24,w0,w69,w5,w4],7,2),([w1,w2,w24,w0,w12,w5,w4],7,2),([w1,w2,w46,w0,w10,w3,w5,w4],7,2),([w1,w2,w46,w0,w9,w4],7,2),([w1,w2,0xeee0eee0eee0eee0,w0,w3,w5,w4],7,2),([w1,w2,0xeeeaeeeaeeeaeeea,w0,w3,w5,w4],7,2),([w1,w2,w27,w0,w17,w3,w4],7,2),([w1,w2,w27,w0,w10,w3,w4],7,2),([w1,w2,w27,w0,w16,w3,w5,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_5 (decHints cap_H 3443 [0xbc4f47c6b6b9ca4a,0xb31f1520df16b6b0,0xc4dd2f4d6b6b96b6,0xaa0b2620df26b6b2,0x9c4aa1dc0fc0f42f,0x9aa452f52f1aa49c,0xb3d3d2caa293f93f,0xb0b901f01f10b0be,0x420b0b4c1fc1f5c0,0xd9fd9f11d1deb27f,0xa6dfaa6df4d1d1d9,0xe71dfcccc21d1d4a,0xd5d51f112ebeb911,0xb4c4cdcdc02f9925,0xb8df1e3b3e61f3b3,0x2f66ab6b6bc0f664,0x616b6b4661d6b6b4,0xf4d66984f84f31f6,0x7b7d7d2662c53f53,0xfc0fab4b8df4b8df,0xdf1271df171df4c0,0xdf771df44b8df4b8,0xf24b8df4b8df9871,0xd01ef2c4b8df4b8d,0xf1ababeb4d01ef4,0x2f62f5cabab9b0fb,0x1d1d4c8f42abab46,0x6df91d1d4d9fd9f1,0xccc21d1d4aa6dfaa,0x112ebeb911f71dfc,0xcdc02f9925d5d51f,0x3b3e61f3b3b4c4cd,0xb6b9c20f44b8df1e,0x74f16b6b0bab4ab6,0xf4d6b6b96b6b31f1,0xdf26b6b2ca0f791d,0xfc0fab9c9c0b2660,0x9c1471df371df4c0,0x9c9a71df971df49c,0xb16f16f2c9c9c29c,0xb0b901f01f10b0be,0x420b0b4c1fc1f5c0,0x4d9fd9f11d1d427f,0x4aa6dfaa6df91d1d,0x11081dfcccc21d1d,0x25d5d51f112ebeb9,0xb3b4c4cdcdc02f99,0xb9ca0a1e3b3e61f3,0xb6b0bc4ff5f1d6b6,0x8c1014d04d6b6b96,0xae0df26b6b2c6b6b,0x42faa0b9c9c0aa02,0xa09c9c9aa0c0fc0f,0xd3d2caa252f52f1a,0x90bf2f0b1df5f1d3,0xdf1010e04d04d90,0x92ae0df2a9fa9fae,0xb0b006f06f5c0b0b,0xb0bae0df01f01f10,0xdcdc37f992cccc20,0xb4c4cd4f8c51f112,0xd3b3b0c0c4c4c3b3,0xbc0f6660f3b3bddd,0x60f6b6b31f6616b6,0x6b42f66ab6b6b066,0x62c53f53f4d6696b,0xfc0f10e60f7d7d26,0xc0fc0fab54f41dc0,0x90df2c0fc0f9334,0xfebebabc0fc0f2c2,0xf112ebeb911311b0,0xab0ab1d41d5d5d51,0x90df090df4949004,0x2f62f5cabab92421,0x2f992cccc2abab46,0xe8d3b3b4c4cdcdc0,0xf066a01e3b0c0c1,0xb6b31f066106b6bc,0xbdb0b60f66ab60f6,0xf53f53f4d06690d,0xa007d7d260f662c6,0xb0aa0b0c0fc0f10a,0x3f93f90aa009b9ba,0xb0b03d3d2c0aa209,0xb90110011b0f0ebe,0x5d5d51f01120ebe,0xdfc1fc1f5c00b0b9,0xcc240b0b190df090,0x4cdcdc02f09920cc,0x3b0c0c8d8d3b3b4c,0x696b6bc0f6611f1e,0xb6b06611fa0f34d6,0xf6616b6b42f66ab6,0xd7d2662c84f84f31,0x41dc0fc0f90e11f7,0xf1334c0fc0fab54f,0xf2c2290df2c0fc0,0x15c5c62f99abc0fc,0xdcdc02f99299eb13,0x141004ab0ab1d41d,0xeb242390df290df4,0xabab4b0fb0f1abab,0xc5d5d51f112cccc2,0xbdddd0c0c3e3b4c4,0xf6b6bc0f66f2f3b3,0x42f66ab6b6b066f2,0x166f66f4d6696b6b,0x2662c84f84ff2f66,0xfab54ff5f1d7d7d,0xe3c0fc0f90e3c0fc,0xf2c2f5f2c0fc0f10,0xb0ab1df5f1dc0fc0,0xdf1bd1003939003a,0x2590df2a9fa9f590,0xb8df2b8df5cabab9,0xdfb0fb0f1abab32,0x7f992cccc2abab59,0x590df51f112dcdc3,0xb0c0c1e3b4c4cd4f,0x20f003b3bdddd3b3,0xb3101a0f04d6b6b9,0x2c6b6b0bab3ab6b6,0xc93002570df26b6b,0xc9c0b9c9c13009c9,0x2c9c9c2c0fc0fab9,0xc5c06f990b16f16f,0xb00bdcdc37f9925,0x570df51f1121101f,0xdf0b1db71df1dd4f,0xf960df570df0b181,0x570df2570df2570d,0xe3b4c4ccccc20b0b,0x6a03b3b0c0c1edd1,0x4d066906b6b9c06,0xab36b6b306610a0f,0x23662c3dbdb0b366,0x9c9c90aa007d7d,0xab0aa0b09c9c10aa,0x3d3d2c0aa209b9b,0x99205c5c06f0990b,0xf00b00b0dcdc37f0,0x70df51f011201101,0xb570df960dfd4f5,0x4c4ccccc2570df0b,0x3b3b0c0cdddd1e3b,0xa0f04d6b6b920f00,0x8c1016b6b0bab3ab,0x760df26b6b2c6b6b,0xb9c9c0b9c9c93002,0x29c9c1300c0fc0fa,0x990b16f16f2c9c9c,0xcdc37f9925c5c06f,0x81df0b1dc71df1dd,0xe760df1010e00b2,0x1f10b0b02760df2,0xccc20b0b760df01f,0x4c4cd4f8c51f112c,0x3b3bdddd0c0c3e3b,0x66106b6b9c066a0,0xf66ab60f6b6b31f,0x3f4d06690dbdb0b6,0xd260f662c60f53f5,0xb09c9c10aa007d7,0xf90aa009b9bab0aa,0x3d3d2c0aa2093f93,0x10011b0f0ebeb0b0,0xdd3f01120ebeb901,0xfc1f5c00b0b905d5,0xb0bad0dfad0dfc1,0xdc02f09920cccc24,0xc8d8d3b3b4c4cdc,0x1f10120f001e3b0c,0xa0f04d6b6b96b6b3,0xb6b2c6b6b0bab4ab,0x9c9c13002670df26,0xab9c9c0b9c9c9300,0x16f2c9c9c2c0fc0f,0xbeb0bebeb911016f,0x5d5d51f1121101fe,0x2f9925c5cc1f990b,0x40b40b1d41ddcdc0,0xb4242670df670df,0xd3b3b4c4ccccc20b,0x3b3b0c0c1e3bddd,0xf066106b6b9c066a,0xf04d066906b6b31,0x2c3dbdb0b466ab3a,0x9c10aa007d7d2366,0xa0b09c9c90aa009c,0xd2c0aa209b9bab0a,0xb0ebeb9011003d3,0xf011201101f0ebeb,0xcc1f0990b05d5d51,0xfdcdc02f099205c5,0xc240b0b670df670d,0xbdddd3b3b4c4cccc,0x20f003b3b0c0c3b3,0xb0bab3ab6b6b3101,0x2ca0f04d6b6b96b6,0xc13002470df26b6b,0xfc0fab9c9c0b9c9,0x2c9c9c29c9c9300c,0x1101f0b00b16f16f,0x70df51f112909110,0xf0b1dd71df1dd4f4,0x70df9090e00b381d,0x70df2470df860df4,0xf06f06f5c0b0b924,0x992cccc20b0b470d,0xd3b3b4c4cdcdc37f,0xdbdba1e3b0c0c1ed,0x6b31fdbdb16b6b9c,0xdbdb9c4f60f60f6b,0xf2dbdb2ce4fe4f4d,0xc9c1aa60f49f820d,0x4aa09b9b42faa0b9,0xa293f93f9aa49b9b,0x1febeb0b3d3d2ca,0xeb9113114ebeb011,0xb0b95d5d51f112eb,0x420b0b4c1fc1f5c0,0xfecf44d44d90927f,0xcdcdc02f992242ec,0xb1e0cdddd3b3b4c4,0x616b6bc0f669b1e3,0xb42f66ab6b6b31f6,0x669dbdb46660fdbd,0xd7d2662c53f53f4d,0xf00c0fc0f19b9b07,0xb2d5fd5f99b9b054,0xbebabc0fc0f2c9b9,0xb9110111e011b0fe,0xab95d5d51f112ebe,0x2abab462f62f5cab,0xcfecf49090e0c8f4,0x4cdcdc02f992242e,0x3b1e0cdddd3b3b4c,0xaf6616b6b9c66a1e,0xfdbdb01f6636b6bc,0x3f4d669dbdb46660,0xaa07d7d2662c53f5,0xb9bb0faa01f9c9c1,0x93f9aa09b9b0aa09,0xbf003d3d2caa293f,0x1f11245f45f91102,0x5c01f01f945f45f5,0x24201f01f406f06f,0x242ecfecf49090e0,0x3b4c4cdcdc02f992,0xdb1e3b1e0cdddd3b,0x97fdb0bab6bdb20f,0x9c9c9b49fdba0fdb,0xb88f9b99b96f9bab,0xb51f29281df01f0,0x4027f0b57f01f01f,0x51f29381df2ecf90,0x11efda11ef3bf51f,0x3bdd4cea11efdd6b,0xb16b6b9cdbdb9b3b,0xbab4ab6b6b31fdbd,0xfe4f4ddbdb9dbdb0,0x9fd60df2dbdb2ce4,0xc9c0b9c9c19b9b44,0xd5f99b9b49b9bab9,0x16f16f2c9b9b2d5f,0x181df1101febeb0b,0xd5d51f112ebeb911,0xb4c1fc1f5c0b0b95,0xf494900427f420b0,0xdc02f992242ecfec,0xcdddd3b3b4c4cdc,0xb6b9c066a01e3b1e,0x66ab36b6b3066106,0xf04d06690dbdb0b3,0x7d7d23662c32f1d,0xb0aa0b09c9c10aa0,0x9c9c90aa009b9ba,0xb00b03d3d2c0aa2,0x20909011001101f0,0x90d4f470df51f011,0xdf06f06f5c00b0b,0x470df0b0b470df86,0xcdc37f09920cccc2,0xc0cdddd3b3b4c4cd,0x9cf6ff6fd7f1e3b0,0x6b31ff6ff6f16b6b,0xf97f0bf6ff6fab6b,0x2f5df4df6ff6f997,0xdf2f6ff6f2c2f5df,0x1d7fd7f020adf20a,0x6fabd7fd7f0b9c9c,0x36df9d7fd7f096f9,0xf2cd7fd7f2236df2,0xfebeb0b24adf24ad,0xf112ebeb91101101,0xb0b41d1d45d5d51,0xb4c1fc1f5c0b0b9,0xcf49090e0cccc20b,0xcdc02f992242ecfe,0xc0cdddd3b3b4c4cd,0x6b9c66a1e3b4c4c0,0x6e9f6b6bcaf6616b,0xdb46660fdbdb01f6,0x62c53f53f4d669db,0x9f9c9c1aa07d7d26,0x9b0aa09b9bb0faae,0xcaa293f93f9aa09b,0x101fe9f0e9f3d3d2,0x1f11245f45f91101,0x5ce9fe9f945f45f5,0x9fe9f42b6df2b6df,0x90e02cadf2cadf2e,0xf992242ecfecf490,0xdd3b3b4c4cdcdc02,0xb20f9b1e3b1e0cdd,0x9d6fd6f6b60f42fa,0x9b54fc0f9b26ba0f,0x42fab88f9b99b96f,0xab22c9031f07b60f,0xc8fab57fab164df,0x481df25f0df9031f,0x911ef3bf9d4f31f9,0xcfa11ef4c6b11eff,0x6f9c3a0a03b3bdd0,0xd6f0b3ab3ab3d6fd,0x3b4f3d6fd6f90d6f,0x23d6fd6f2c3472df,0x9c9c13aa0025f0df,0x9b9bab481dfaa0b0,0xaa209c9cb4f0aa30,0xb3ab33d3d2c5f0df,0xf3b4f31130110b3a,0x25f0df23112c3b4,0x6f06f5c30b0bb4f,0xdf0b0b5f0df5f0df,0xb4fb4f20cccc25f0,0x4c59adf59adf37f3,0xc0c4c4c23f23f4c,0x7c6b6b9c66a1e23f,0x6b01f661d6b6b066,0xd6696b6bcaf6616b,0x7d7d2662c53f53f4,0xfaa1d9c9c7caa7b,0x49c9c1aa4c0fc0fb,0x3d2caa293f93f9aa,0x401f7b01f1d41d3d,0xf4970f90041bd100,0x1f11d1d424234f34,0xaa6df5c1d1d901f0,0xccccc21d1d4aa6df,0x51f11245f45f9118,0xdcdc02f99245f45f,0xc0cdddd3b3b4c4c,0xb6b9ca0a1e3bdddd,0x1016b6b0bc4f41d6,0xf04d6b6b96b6b31f,0xb2151df26b6b2ca0,0x42faa0b9c9c7caa7,0xa09c9c1aa0c0fc0f,0xd3d2caa293f93f9a,0x10e00b7b0b1d41d3,0x234f34f49090e010,0x1f01f10b0b31f24,0xb4c1fc1f5c0b0b9,0x1f31f9110cccc20b,0x9edf59edf51f1123,0xb4c4cdcdc02f9925,0xbdddd0c0c4c4c3b3,0xb96b6b9cdbdba1e3,0x4f11f11f4d34ddbd,0xc12f12f31fdbdb1c,0x1f49f920df2dbdb2,0xb42faa0b9c9c9aa1,0xf1aa49b9b4aa09b9,0xb3d3d2caa252f52,0xd4d49905c5cc1f99,0xdc02f99299eb1314,0x401f01f10b0bebdc,0x41eb0eb27f420b0b,0x2242d10dfd10df41,0xe3b4c4c5d5d51f11,0x69b3b3bdddd1e0c1,0xf04d6696b6bc0f6,0x611fdbdb42f66aba,0xf84f31f661dbdb46,0x9b9b07d7d2662c84,0xb9b054f00c0fc0f9,0xf2c9b9b2c0fc0f19,0x5c5c62f99abc0fc0,0xf99299eb101991e0,0xb0f1ababebdcdc02,0xe0c8f42abab4b0f,0x42d10dfd10df4101,0xb4c4c5d5d51f1122,0xb3b3bdddd1e0c1e3,0xb0bab991dfdb20fd,0x49fdbf96dfdb97fd,0xf9b96f9bab9c9c9b,0xb1c1f0b88f9b0a6d,0xfc1f0b2bf0b02f2e,0x12d10df401027fc1,0xa11ef02f2d4febeb,0xcea11ef3b6b11efd,0x3b3bdd4]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_6 : List EntM := [([w1,w2,w27,w0,w16,w3,w4],7,2),([w1,w2,w27,w0,w3,w84,w4],7,2),([w1,w2,w22,w0,w10,w3,w5,w4],7,2),([w1,w2,0xeeeee0e0eeeee0e0,w0,w3,w5,w4],7,2),([w1,w2,0xeeeeeaeaeeeeeaea,w0,w3,w5,w4],7,2),([w1,w2,w6,w29,w0,w9,w4],7,2),([w1,w2,w6,w0,w17,w9,w3,w4],7,2),([w1,w2,w6,w0,w34,w5,w4],7,2),([w1,w2,w6,w0,w50,w3,w4],7,2),([w1,w2,w6,w0,w10,w9,w3,w4],7,2),([w1,w2,w6,w0,w110,w5,w4],7,2),([w1,w2,w6,w0,0xfefe0000fefe0000,w3,w4],7,2),([w1,w2,w6,w0,w16,w9,w3,w4],7,2),([w1,w2,w6,w0,w9,w32,w4],7,2),([w1,w2,w6,w0,w51,w5,w4],7,2),([w1,w2,w6,w0,0xff00ee00ff00ee00,w5,w4],7,2),([w1,w2,w6,w0,w58,w5,w4],7,2),([w1,w2,w6,w0,w3,w59,w4],7,2),([w1,w2,w6,w0,w3,w64,w4],7,2),([w1,w2,w6,w0,w3,0xffee0000ffee0000,w4],7,2),([w1,w2,w6,w0,w3,w30,w4],7,2),([w1,w2,w29,w0,w17,w9,w4],7,2),([w1,w2,w29,w0,w10,w9,w4],7,2),([w1,w2,w29,w0,w9,w76,w4],7,2),([w1,w2,w29,w0,w30,w4],7,2),([w1,w2,w29,w9,w76,w4],7,2),([w1,w2,w70,w0,w10,w3,w5,w4],7,2),([w1,w2,w70,w0,w9,w4],7,2),([w1,w2,w37,w0,w58,w4],7,2),([w1,w2,w0,w71,w9,w3,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_6 (decHints cap_H 3213 [0xbdb96b6b9cdbdb9b,0xab4aba0f891df4dd,0x2f31fdbdb1dbdb0b,0xe60df2dbdb2c12f1,0xc0b9c9c99b9b449f,0xc19b9b49b9bab9c9,0x16f16f2c9b9b29c9,0x81df15c5cc1f990b,0xdcdc02f99299eb12,0xb401f01f10b0beb,0xdf414100427f420b,0x1f112242d10dfd10,0xe0c1e3b4c4c5d5d5,0xf18f59f3b3bdddd1,0xd18f18f96b6b9c18,0xb0b18f18faba0f04,0x3df31f18f18f16b6,0x218f18f2c2f3df2f,0x9f59f0a0adfa0adf,0xab59f59f0b9c9c95,0x9f59f00a6df0a6df,0x59f2234df234df15,0xba4adfa4adf2c59f,0x9eb1015c5cc1f990,0xb0bebdcdc02f9929,0xb41d1d401f01f10,0x11e0cccc20b0b40b,0x10df45d5d51f1121,0xe3b4c4c242d10dfd,0xf9b3b3b1edd0c0c1,0x1991df11f42fab6c,0x9b22ca0fa0f476df,0xb4d9b96f9b54fc0f,0xb17b11f42fab88f9,0x2fabdcfab22c4d0e,0x28bf4d010c8f62f6,0xf76f3bf4dd4f14d1,0xd0cfa11ef4c6b11e,0x7c6b6b9c66a3b3bd,0x6bc1f661d6b6b066,0x5c84f84f31f6616b,0x2662c18fd1f8af66,0x1d9c9c7caa7b7d7d,0xf1aa4c0fc0f62faa,0xa29c9c5caa452f52,0xbc1f1d41d3d3d2ca,0x5c0041bd1004c1f7,0xb24234f34f45c70f,0xd1d4d9fd9f11d1de,0xc21d1d4c1fc1f5c1,0x12ebeb5c1132fccc,0x2f5c5c25d5d51f1,0x1f3b3b4c4c89f89f,0x6b6b9ca0a1e3b3e6,0xf1016b6b0bc4f41d,0xf04d6b6b5c6b6b31,0xb2951df26b6b2ca0,0x42faa0b9c9c7caa7,0x52f52f1aa0c0fc0f,0x3d2caa29c9c4daa0,0xe00b7b0b1d41d3d,0xf34f44d04d0e0101,0xf01f10b0beb24234,0xc1fc1f5c0b0b4d01,0xb4d110cccc20b0b4,0x4d25d5d51f112ebe,0xc59cdf59cdf02f4d,0xd0c0c4c4c3b3b4c4,0x310120f001e3bddd,0xf6b6b0bab3ab6b6b,0xc472df0b4f6b6bc2,0xc9c02f70df26b6b2,0xab9c9c0bc0fc0f19,0x9c9cc2f300c0fc0f,0xe016f16f2c9c9c2,0xbe2f0b1dd2f1d101,0xf70dfc2f0c2f0e00,0xf2f70df2f70dfd2f,0xf51f1125c05c11c2,0x5c0b0bc2fd4ff70d,0xcccc20b0bf70df70,0x5cf5cf37fc2fc2f2,0xe3b1ef3f1e3b4c4c,0x6bd6f14d9c4f20f1,0xf9c13939c054f0b2,0x393e2f00be71df2c,0x2bf0b5c0b2a20df1,0x2e10df104d927f0b,0xf911efd4f143cdf2,0xd3b4cea11ef4c82f,0xb0bab4ab20f003bd,0x6b96b6b31f1016b6,0xf26b6b2ca0f04d6b,0xfc0fab0b00b2640d,0xc0fc0f160f00c0,0xc0f2c202c0fc0f93,0xe00b7b0b1d41dc0f,0x640df49090e01010,0xf10b0beb242640df,0xfc1f5c0b0b9b0fb0,0x9110cccc20b0b4c1,0x925d5d51f112ebeb,0x1e3b4c4cdcdc02f9,0x1e3bf3ff3f0c0c,0xb96b6b0bab4ab20f,0xb31f101a0f04d6b6,0x2740df26b6b2c6b6,0xf00c0fc0fab0b00b,0xc0f1300c0fc0f911,0x1dc0fc0f2c202c0f,0x9090e00b7b0b1d4,0x740df740df41010e,0x62f62f5c0b0b9242,0xb401f01f10b0beb,0x9299eb101cccc20b,0x5d51f112dcdc02f9,0x3b0c0c1e3b4c4c5d,0xfab20f3b3bdddd3b,0xd6f1a0f6b6bf2fc4,0x71df9c61df54f26b,0xf2fabf71df2cf215,0xfab2840df1090e2f,0x1090c8fabdcfab57,0xd4f143cdf22e10df,0xa11ef4c82ff911ef,0xab20f003bdd3b0cf,0xb31f1016b6b0bab4,0x2ca0f04d6b6b96b6,0xc9c0b2f60df26b6b,0xc160f00c0fc0fab9,0x9c9c29c9c93009c9,0xb0b1d41d16f16f2c,0x49090e01010e00b7,0xbeb242f60dff60df,0xc0b0b901f01f10b0,0xccc20b0b4c1fc1f5,0xd51f112ebeb9110c,0xc4cdcdc02f9925d5,0xe3bdddd0c0c1e3b4,0xb6b0bab4ab20f001,0xf101a0f04d6b6b96,0xdf26b6b2c6b6b31,0xfc0fab9c9c0b207,0xc13009c9c911f00c,0x16f16f2c9c9c29c9,0x90e00b7b0b1d41d,0xdf070df41010e09,0xfc1f5c0b0b924207,0x401f01f10b0bebc1,0x99eb101cccc20b0b,0x51f112dcdc02f992,0xc0c1e3b4c4c5d5d,0xb20f3b3bdddd3b3b,0xb26bd6f1a0f90ba,0x9c1671df9d61dfab,0xdf9281df081df2cf,0xb57f0b2170df1381,0xdf109027f0b2bf0,0x1efd4f143cdf22e1,0x4cea11ef4c82ff91,0xfab55f0f2f3bdd3b,0xd6f9d6fd6f0babf2,0xf2c472df8cb4fd6f,0x9c0b2130df2d6fd6,0xf38c8cc0fc0fab9c,0x29c9c138c09c9cb4,0x5f1d16f16f2c9c9c,0xc08c0ba81df0b1df,0xbd138c3b4f8cb4f8,0xf2130dff5f130df1,0x6f5c0b0bb4f2130d,0xdf0b0b1abab306f0,0xb4f2cccc20b0b130,0x59adf59adf37fb4f,0xe23f4c4c28c2112c,0xf4c4c23f23f0c0c1,0xbab4abe3f0023f23,0x96b6b31f1016b6b0,0x6b6b2ca0f04d6b6b,0xfab9c9c0b2460df2,0x9c9c160f00c0fc0,0x6f2c9c9c29c9c930,0xe00b40b1d41d16f1,0xdfd2f49090e01010,0xb0f10b0beb242460,0xc1fc1f5c0b0b9b0f,0xeb9110cccc20b0b4,0xf9925d5dd3f112eb,0xc1e3b4c4cdcdc02,0xb20f001e3b8d8d0c,0x31f1016b6b0bab4a,0xca0f04d6b6b96b6b,0x9c0b2c70df26b6b2,0x160f00c0fc0fab9c,0xc9c29c9c93009c9c,0xb1d41d16f16f2c9,0x49090e01010e00b4,0xb0beb242c70dfd2f,0xf5c0b0b901f01f10,0xcccc20b0b4c1fc1,0xd5d51f112ebeb911,0xb4c4cdcdc02f9925,0x1e3bdddd0c0c1e3,0x16b6b0bab4ab20f0,0xf6b6b5c6b6b31f10,0xdf26b6b2c87f08a,0xfc0fab9c9c0b288,0x9c5c3009c9c1300c,0xd16f16f2c9c9c29c,0x1010e00b7b0b1d41,0x80dfd2f45c05c0e0,0x6f06f10b0beb2428,0xb4c1fc1f5c0b0b00,0xbeb5c110cccc20b0,0x5c5c25d5d51f112e,0xe3b4c4c89f89f02f,0x1e3bf3ff3f0c0c1,0xb6b0babf2fab20f0,0x6b6b96b6b31f1016,0xdf26b6b2ca0f04d,0xfc0fab9c9c0b223,0xc9c93009c9c1300c,0x1d16f16f2c9c9c29,0xe00bb81df0b1df5f,0xf230df9090e01010,0x1f2230df2230dff5,0xb0b901f01f10b0b3,0xb230dfc1fc1f5c0,0x1f31f9110cccc20b,0x9edf59edf51f1123,0xb4c4cdcdc02f9925,0x1e3bdddd0c0c1e3,0x16b6b0bab4ab20f0,0x4d6b6b96b6b31f10,0x750df26b6b2ca0f0,0xc0fc0fab9c9c0b2,0xc9c911f009c9c130,0x1d16f16f2c9c9c29,0xe01010e00b40b1d4,0x242750dff5f49090,0xb901f01f10b0beb,0x20b0b462f62f5c0b,0xf112ebeb9110cccc,0xdcdc75f9925d5d51,0xdddd0c0c1e3b4c4c,0xbab4ab20f001e3b,0xb96b6b31f1016b6b,0x26b6b2ca0f04d6b6,0xfab9c9c0b2870df,0x1f009c9c1300c0fc,0x16f2c9c9c29c9c91,0xe00b40b1d41d16f,0xdff5f49090e0101,0xf01f10b0beb24287,0x4c1fc1f5c0b0b901,0xbeb9110cccc20b0b,0x2f9925d5d51f112e,0xc0c1e3b4c4cdcdc0,0xab20f001e3bdddd0,0xbcaf1016b6b0bab4,0x2ca0f04d6b6b96b6,0xc9c0b2280df26b6b,0xc9c1300c0fc0fab9,0x2c9c9c29c9c93009,0xb7b0b1d41d16f16f,0x5f49090e01010e00,0xf10b0b0242280dff,0xf06f5c0b0b901f01,0x9110cccc20b0b406,0xf45f51f11245f45f,0x4c4cdcdc02f99245,0x1e3bdddd0c0c1e3b,0xdbdb16b6b9cdbdba,0xbc2fc4f3312f12f3,0xdb2c09f09fb4fdbd,0xf1aa349f5b0df2db,0x9b9b42faa0ba3fa3,0xc2faa39b9be2faa0,0xc2f3d3d2caa29c9c,0xdf51f1125c35c11,0xc35c0b0bc2fd4f5b,0xf27fe2f20b0be2f5,0xe2fb4f3b4fc2f0c2,0x2f22e2f2f70dfd2f,0xc4c5cf5cf37fc2fc,0x9b1e3b3ef3f3b3b4,0x81df6616b6bc0f66,0xdb42f66ab12f12f6,0x6c2fdbdbe2f663db,0xd2662c66f66fb4f6,0xa3fa3f19b9b07d7,0xfa3fc2f9b9b054f0,0xf8d01ef2c9b9b2a3,0x25c05c11c2f8d01e,0xc2fd4f301df51f11,0xababe2f5c05cabab,0x2f0c2f0e0c8fe2f2,0xe2f2f70dfd2fe2fc,0xcf5cf37fc2fc2f22,0x3b3ef3f3b3b4c4c5,0xf36616b6b9c66a1e,0x65cdbdb366312f12,0xdb366366f66f8af6,0xf1aa07d7d2662cdb,0xaa09b9b0aa0a3fa3,0xa29b9b0aa09c9c5c,0x25c05c1103d3d2ca,0x700d4ff41df51f11,0x2f2f41dff41dfe2f,0x89f89f37f5c5c22e,0x2e2f2f70dfd2fe2f,0xb3b1ef3f3b3b4c4c,0x9c066a03b3b0c0c3,0xf12fcaf066106b6b,0xdbdb0b7b66ab7b12,0xe4fe4fb4f066c2f0,0xaa007d7d23662c3,0xb7baa0b7ba3fa3f1,0xd5fc2f0aa009b9ba,0xf03d3d2c0aa20d5f,0x12045f45f5c011c2,0xc2f7b45f45f51f01,0x6df2b6df5c7b0b0b,0xccc27b0b0b7b7b2b,0x5cf02f0c2fc2f20c,0x1ef3f3b3b4c4c5cf,0x6b6b9c066a01e3b,0x67012f12f06f0661,0xab366f66ffd7df06,0x23662c3dbdb0b366,0xfa3f10aa06f07d7d,0xb09c9c5c0aa70a3,0x2c0aa209b9bab0aa,0x6f06f5c011703d3d,0xf2d01ef51f011200,0xdad37f077202d01e,0xc2e2f0b0b26f26fa,0xf0d11eff9ff9fccc,0xf3b3bf9ff9f0d11e,0x612f620f61e1d11e,0x618f6f6f612f6c4f,0xeb9b8ca3f9baf1df,0x5c9cafeb88f9b99b,0x8fab5cabdcfab22c,0x581df2d2f98ceb3c,0xa911ef3bf9d4feb9,0xc3b3b1ef3f6b11ef,0x613d6fd6f9c366a8,0x3366ab397f97f336,0x4f366c2f8c97f97f,0x7d23662c366f66fb,0xca3fa3f13aa08c7d,0x9b9bab581dfaa1d8,0x8c9c9cc2f8caa38c,0x8c3d3d2c5d0dfaa2,0x112c35c35c311c2f,0xbabc2f8c25d0df23,0xab5d0dfd2f735c3a,0xc2f28ccccc2d2fab,0xc4c5cf5cf37f3c2f,0xf1e7b11ef23f23f4,0x6b6b9c066a01e23,0x7be4fe4f8af0665c,0xc2f0dbdb0b7b66ab,0xcd1f12f12fb4f066,0x5c0aa007d7d23662,0xab7baa0b7bd5fd5f,0x9c9cc2f0aa009b9b,0xc2f03d3d2c0aa20,0xc5c205c5c45f0c2f,0xc2f7b89f89f02f05,0xb4df2b4df17b0b0b,0xcccc27b0b0b7b7b2,0xf5cf51f0c2fc2f20,0x3f0c0c1e3b4c4c5c,0x6bc0f66a3b3bf3ff,0x2fdbdb42f66f2f6b,0xf4d669dbdbf2f66f,0x4f84ff2f66166f66,0x42faa07d7d2662c8,0x9aa09b9b0aa09b9b,0x52f52f1aa0a3fa3f,0x42f42f93d3d2caa2,0xb0f142f42f05c05c,0xa9f242f42fa9fb0f,0xe04d04d90916adf,0x9922a9f20ea9f101,0xa9f51f112dcdc37f,0xb1e0c3b3b4c4cd4f,0x3b3bdddd3b3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_7 : List EntM := [([w1,w2,w0,w72,w17,w9,w4],7,2),([w1,w2,w0,w72,w9,w4],7,2),([w1,w2,w0,w73,w10,w3,w5,w4],7,2),([w1,w2,w0,w73,w9,w4],7,2),([w1,w2,w0,0xfaeafaeafaeafaea,w3,w5,w4],7,2),([w1,w2,w0,w74,w9,w3,w4],7,2),([w1,w2,w0,0xfafaeaeafafaeaea,w3,w5,w4],7,2),([w1,w2,w0,w17,w9,w3,w75,w4],7,2),([w1,w2,w0,w17,w9,w32,w4],7,2),([w1,w2,w0,w17,w51,w5,w4],7,2),([w1,w2,w0,w17,w3,w59,w4],7,2),([w1,w2,w0,w17,w3,w64,w4],7,2),([w1,w2,w0,w78,w34,w10,w4],7,2),([w1,w2,w0,w78,w34,w4],7,2),([w1,w2,w0,w78,w10,w3,w4],7,2),([w1,w2,w0,0xfc00cc00fc00cc00,w5,w4],7,2),([w1,w2,w0,w85,w5,w4],7,2),([w1,w2,w0,w34,w50,w4],7,2),([w1,w2,w0,w34,w10,w79,w5,w4],7,2),([w1,w2,w0,w34,w10,w9,w4],7,2),([w1,w2,w0,w34,w10,w32,w5,w4],7,2),([w1,w2,w0,w34,w9,w4],7,2),([w1,w2,w0,w111,w10,w3,w5,w4],7,2),([w1,w2,w0,0xfcecfcecfcecfcec,w3,w5,w4],7,2),([w1,w2,w0,w36,w9,w3,w4],7,2),([w1,w2,w0,0xfcfcececfcfcecec,w3,w5,w4],7,2),([w1,w2,w0,w10,w79,w3,w5,w4],7,2),([w1,w2,w0,w10,w9,w32,w4],7,2),([w1,w2,w0,w10,w51,w5,w4],7,2),([w1,w2,w0,w10,w3,w59,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_7 (decHints cap_H 3263 [0xc4f336b6b9cdbdba,0xbc2f12f12f3dbdb1,0xbdb2c09f09f4ddbd,0x2faa0b49f8b0df2d,0xaa09c9c1aa39b9b4,0xc9cc2faa39b9be2f,0x10b0b33d3d2caa29,0xf5c0b0bc2f01f01f,0xe2f20b0be2f06f06,0x1124d34d11c2f27f,0xf0c2fd4f8b0df51f,0xf8b0dfe2f4d34dc2,0xc2fc2f22e2f28b0d,0xb3b4c4c5cf5cf37f,0x6a01e3b1edd0c0c3,0xb366ab36b6b9c06,0x12f12f306610dbdb,0x309f09f4d066c2f0,0xaa0b07d7d23662c,0x9c9c10aa009b9bab,0xaa209c9cc2f0aa00,0xf100b0b003d3d2c0,0x5c00b0bc2f001f01,0x8b0df8b0df06f06f,0xc2f0cccc2e2f0b0b,0x51f011204d04d011,0xc2fc2f20d4f8b0df,0x3b4c4c5cf5cf37f0,0x9b1e3bdddd0c0c3b,0xf97f12f342fab20f,0x3f9b54f212f4d997,0xfab88f9b99beb9ba,0x8fab5cabdcf42f42,0x22c4d931feb7b8cc,0x681df2101df90eb0,0x8b11ef3bf9d4feb9,0xc4cfa11ef6b11ef,0xc397f97fa03b3bdd,0xb3ab3ab3d6fd6f9,0x97f97fc2f097f97f,0x97f2c309f09fb4f3,0xaa0b02101df2397f,0x3aa009b9bab681df,0xc9cc2f0aa309c9c1,0x3d3d2c101dfaa209,0x2f00b0b13ababbd3,0xdf06f06f5c30b0bc,0x1df0b0b101df101,0xb4f311c2f0cccc21,0x101df23112c3b4f3,0x5cf37f3c2fc2f202,0xc0c23f23f4c4c5cf,0x2f12fa1e23f4c4c0,0xf0bc4f41d6b6b9c1,0x12f31f97f0112f12,0xf09f4d12f12f912f,0x231df212f12f2c09,0x7ba3fa3f42faa0b2,0x2f52f1aa09c9c0aa,0x2caa293f93f9aa05,0xb0b7c1d1dbd3d3d,0xb901f01f10b0beb,0x20b0b4c1fc1f5c0b,0x909101eb7bebcccc,0x24234f34f44d04d,0xd5d51f112ebeb911,0xb4c4cdcdc02f9925,0xbdddd4c4c0c0c3b3,0x6f2f6b6b9c66a1e3,0xf2f66f2fdbdb01f6,0x109f09f4d669dbdb,0x2662c12f12ff2f66,0x9b9bb0faa01f7d7d,0x9c9c9aa09b9b0aa0,0xd2caa252f52f1aa0,0xf06f5c01f01f93d3,0x2f01f01f12bf0006,0xd9092e2f201f01fe,0xa9fe2f1010e04d04,0xdc37f9922e2f2a9f,0xd4fda0df51f112dc,0x3b3b1e0c3b3b4c4c,0xce4fe4fa3b3bdddd,0xb6b0bc4f41d6b6b9,0x96b6b31fe4fe4f16,0x6b2ce4fe4f4d6b6b,0x42faa0b2541df26b,0x5fd5f0aa7bd5fd5f,0xf9aa052f52f1aa0d,0xf3d3d2caa293f93,0xb0beb0b0b7c1d1d7,0xf5c0b0b901f01f10,0xbcccc20b0b4c1fc1,0x4d04d97b9101eb0e,0xeb911024234f34f4,0xf9925d5d51f112eb,0xc3b3b4c4cdcdc02,0xdb1e3bdddd4c4c0c,0xdb97fdb4ddbc4f6b,0xf9c042f0b49f6b6b,0xb5c0b2c9c13234d,0xd927f42f42f0b2bf,0xdf22ab0dfe2f0104,0x11ef2c2d4f11343c,0xdd3b4cea11ef3bda,0xd6f9c97f97fa3b3b,0xf97f97f90ef2fd6f,0x97f97f2c09f09fb4,0x9b42faa0b2f90df2,0xa39b9ba81dfaa09b,0xf52f1aa39c9cb4fa,0xbb4f3d3d2caa252,0xb10e306f06f5c0b,0x90df20b0bf90df0b,0xe3b4f3b4f90927ff,0xdff5ff90df1bd10,0xb4fb4f22f90df213,0x12c59adf59adf37f,0xf23f4c4c2f90df21,0x4c4c23f23f1e0c23,0xb6b9cdbdba23f23f,0x31fdbdb1c4f4d1f6,0x4fe4f4ddbdb96b6b,0x49f3b0df2dbdb2ce,0xb4aa09b9b42faa0b,0xaa49c9c1aa60f9b9,0x3d3d2caa293f93f9,0xb9b0fb0f10b0beb,0x20b0b4c1fc1f5c0b,0xd909141eb0eb27f4,0x2460dfd2f44d70f4,0xd3f112ebeb911324,0x4cdcdc02f9925d5d,0x3b8d8d1e0c3b3b4c,0xf2f6b6b9cdbdba1e,0x2f31fdbdb1c4ff2f,0x9f09f4ddbdb912f1,0x49f0a0df2dbdb2c0,0xdfaa09b9b42faa0b,0x2f52f1aa39b9bb81,0x3d2caa29c9c9aa35,0x1f01f10b0b31f3d,0xdfc1fc1f5c0b0b9,0x327f0a0df20b0b0a,0xdf4d34d9091bd100,0xa0df2230dff5f0a0,0x1231f31f911f2f20,0x9259edf59edf51f1,0x3b3b4c4cdcdc02f9,0xbdba1e3bdddd1e0c,0xbdb1c4f436b6b9cd,0xddbdb912f12f31fd,0xdf2dbdb2c09f09f4,0xb9b42faa0b49fea0,0x52f1aa49b9b4aa09,0xaa29c9c9aa11f52f,0x1f10b0beb3d3d2c,0xf176df5c0b0b901f,0xeb27f420b0b4176d,0x44d44d9091bd1eb0,0x11f2f242750dff5f,0x25d5d51f112ebeb9,0xb3b4c4cdcdc75f99,0x69b1e3bdddd1e0c3,0xb42f66ab6b6bc0f6,0x6109f09f4d669dbd,0xf66312f12f781df6,0x7d7d2662cdbdbe2,0xa3fa3f99b9b054f0,0xb9b2a3fa3f19b9b0,0x98d01ef8d01ef2c9,0x1abab057f05cabab,0x2f2ababe2fb0fb0f,0x12dcdc37f992c8fe,0xfe2fd4fa01df51f1,0x4c2e2f2a01df901d,0x3f3b3b0c0c3b3b4c,0xbc0f066a03b3b1ef,0xdbdb0b366ab36b6,0x661009f09f4d0669,0xd23662c312f12f30,0x9b9bab0aa0b07d7,0xaa00a3fa3f90aa0,0x3d2c0aa20a3fa3f1,0x57f05c00b0b903d,0x1dfb0fb0f100b0b0,0xc2e2f0b0ba01df90,0xdcdc37f09920ccc,0xcd4fa01df51f0112,0xf3b3b0c0c3b3b4c4,0xc0f669b3b3bf3ff3,0x9dbdb42f66ab6b6b,0xe2f66309f09f4d66,0xc84f84f8c661dbdb,0x9b054f007d7d2662,0xf19b9b0a3fa3f99b,0x1ef2c9b9b2a3fa3,0x5cabab98d01ef8d,0xfb0fb0f1abab057f,0x992c8fe2f2ababe2,0xe2f1010e0dcdc37f,0x22e2f2601df601df,0x3b4c4cd4f8c51f11,0x3bdddd1e3b0c0c3b,0xb36b6bc0f066a03b,0xf06610dbdb0b466a,0x53f4d066906b6b31,0xb07d7d23662c353f,0x10aa009b9bab0aa0,0xf93f90aa00a3fa3f,0xeb03d3d2c0aa2093,0xb90b0fb0f100b0b,0x9f99fc1fc1f5c00b,0x1100cccc240b0b9,0xd5dd3f01120ebeb9,0xc4cdcdc02f099205,0xe3b8d8d0c0c3b3b4,0xb7b6b6bc0f066a01,0x6610dbdb0b7b66a,0xf0665c012f12f31f,0xd23662c353f53f8a,0xb9bab7baa0b7b7d7,0xa00a3fa3f10aa009,0xc0aa2093f93f5c0a,0x17b0b0beb7b3d3d2,0xf5c7b0b0b7b7b17b,0x27b0b0b7b7bc1fc1,0xebeb5c01100cccc,0xc5c205d5d51f0112,0xb4c4c89f89f02f05,0xe3bf3ff3f0c0c3b3,0xb7b6b6bc0f066a01,0x6610dbdb0b7b66a,0x4d0669012f12f31f,0xd7d23662c3e4fe4f,0x9b9bab7baa0b7b7,0xaa00a3fa3f10aa0,0x3d2c0aa20d5fd5f9,0xb0f17b0b0beb7b3d,0x2f5c7b0b0b97bb0f,0xc27b0b0b7b7b62f6,0x120ebeb901100ccc,0x2f099205d5d51f01,0xc0c3b3b4c4cdcdc0,0x20f9b1e3bf3ff3f0,0xf12f12f397f42fab,0x9b31f9b54f212fa0,0x4dfab88f9b99ba3f,0xfab57f42f42fab16,0xb3d4f31f9781dfc8,0xf222c902401df907,0xef6b11ef8b11ef3b,0x69b3b3b0ef3ffa11,0xb42f66ab6b6bc0f6,0x2f12f981df661dbd,0x4d669dbdbe2f6631,0x7d7d2662c66f66f,0xa3fa3f19b9b054f0,0xb9b2a3fa3f99b9b0,0x8d01ef8d01ef2c9,0xabab9b0fb0f1abab,0x2f2ababe2f57f05c,0x51f112909110c8fe,0x2f9090e0d4f801df,0x2e2f2801dfff0dfe,0x3b4c4cdcdc37f992,0xf1e3b1ef3f0c0c3b,0x7ff6f42ff6f20ff6,0xf2f1df12f12ff6f9,0xb31f9b54f202dff6,0xdfab88f9b99ba3f9,0xab57f42f42fab164,0x7b3d4f31f98cc8f,0x3bf222c9028c0df9,0x11ef6b11ef8b11ef,0x66a03b3b0ef3ffa,0xb0b366ab36b6bc0f,0x12f12f306610dbd,0x62c366f66f4d0669,0xbab0aa0b07d7d236,0xa3fa3f10aa009b9,0xaa20a3fa3f90aa0,0xf100b0b003d3d2c,0xf705c00b0b90b0fb,0xe2f0b0b801dfff0d,0x12090901100cccc2,0x920d4f801df51f01,0xb3b4c4cdcdc37f09,0x61e3bf3ff3f0c0c3,0x612f612f642f620f,0x54faf1df618f6f6f,0xf9b99b31f9ba3f9b,0xb164df42f42fab88,0x9031f7bc8fab57fa,0x29c0df98c31f322c,0x3bf9d4f31f9881df,0x11ef6b11efa911ef,0xdd5c11ef5c11effa,0x6b6bc0f66a3f3b3b,0x67c12f12f42f66ab,0x4f31f66112f12f06,0xc53f53f4d66984f8,0xab54f41d7d7d2662,0xa3f196f8c4a3fa3f,0xf2a3fa3f938c4a3f,0x1ef8d01ef2ca3fa3,0xbabab7b1d1dbd8d0,0xbab9b0fb0f1ababe,0xc2abab462f62f5ca,0x90041bd17b7b4ccc,0x8c24234f34f4970f,0xd5d51f112ebeb911,0xb4c4cdcdc02f9925,0xbdddd3b3b0c0c3b3,0x6636b6bc0f66a1e3,0xbdb366f2fdbdbb0f,0xc66166f66f4d669d,0x7d7d2662c84f84f8,0x9b0aa09b9bb0faa0,0x1aa0a3fa3f9aa09b,0x93d3d2caa2a3fa3f,0xcf0057f05cb0fb0f,0xfb0fe2fb0fb0f1d,0x10e09090e02e2f2b,0x2e2f2a9fa9fe2f10,0x51f112dcdc37f992,0xe0c3b3b4c4cd4f8c,0xd5f3b3bdddd3b3b1,0x42f66ab6b6bc0f66,0x6616b6b0667c6b6b,0x3f4d66984f84f31f,0x41d7d7d2662c53f5,0xfd5f4d5fd5fab54f,0xa6df34a3fa3f1d5,0x2cd5fd5f2d5fd5f9,0xd70f8d01ef8d01ef,0x1ababebabab7b1d1,0x62f5cabab9b0fb0f,0x4cccc2abab462f,0xf4970f97b7b41bd1,0xebeb911324234f34,0x2f9925d5d51f112,0xc0c3b3b4c4cdcdc,0xf9b1e3bdddd3b3b,0x97f97f12f342fab2,0xa3f9b54f212fa0f9,0xfab88f9b99b31f9b,0xb57fab164df42f42,0xdf9031f07b8cc8fa,0xdf22c9031f7b2401,0xef3bf9d4f31f9981,0xfa11ef6b11ef8b11,0xff6f9b3b3bdd4c0c,0xf6fabd6fd6fc0ff6,0xff2f97f97f42ff6f,0x97f97fa81dff6ff6,0x66f66fb4ff6ff6f9,0xdf20adf2f6ff6f2c,0xf9b9b8c54f8c020a,0x3f19b9b0a3fa3fb4,0xd01ef2c9b9b2a3fa,0x5cababb4f8d01ef8,0xf1abab581df57f8c,0xf2ababbc0df42f42,0xcb4f8c08cc8fbc0d,0x1bd138c881dfb4f8,0xdf2130dff5fbc0df,0xdf37fb4fb4f22bc0,0x28c2112c59adf59a,0x3f1e0c23f23f4c4c,0x9b23f23f4c4c23f2,0x42f66ab6b6bc0f66,0x61dbdb466d1fdbdb,0x53f4d6696b6b31f6,0x4f007d7d2662c53f,0x9b0a3fa3f19b9b05,0x2c9b9b2d5fd5f99b,0xabeb8d01ef8d01ef,0x5cabab9b0fb0f1ab,0xc8f42abab462f62f,0xd2f49090e01010e0,0xebeb9110242460df,0x2f9925d5dd3f112,0x1e0c3b3b4c4cdcdc,0xbc0f669b1e3b8d8d,0x2fdbdb42f66ab6b6,0xf661dbdbb81df66f,0x66f4d66984f84f31,0x4f007d7d2662c66f,0x9b0a3fa3f19b9b05,0x2c9b9b2a3fa3f99b,0xb31f8d01ef8d01ef,0xcabab9b0fb0f1aba,0xcc0df176df176df5,0xe0c8fcc0df2abab,0x5fcc0df9090e0101,0x1102cc0df2230dff,0xedf51f11231f31f9,0xcdc02f99259edf59,0xddd1e0c3b3b4c4cd,123837]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_8 : List EntM := [([w1,w2,w0,w10,w3,w64,w4],7,2),([w1,w2,w0,w110,w5,w4],7,2),([w1,w2,w0,0xfeeefeeefeeefeee,w3,w5,w4],7,2),([w1,w2,w0,0xfefeeeeefefeeeee,w3,w5,w4],7,2),([w1,w2,w0,w16,w9,w3,w5,w4],7,2),([w1,w2,w0,w16,w9,w3,w4],7,2),([w1,w2,w0,w16,w3,w32,w5,w4],7,2),([w1,w2,w0,w9,w51,w4],7,2),([w1,w2,w0,w9,w58,w4],7,2),([w18,w7,w2,w112,w0,w4],7,2),([w7,w8,w2,w22,w0,w4],7,2),([w7,w2,w112,w0,w5,w4],7,2),([w7,w2,w22,w0,w5,w4],7,2),([w7,w6,w0,w5,w26,w4],7,2),([w8,w2,w22,w6,w0,w3,w4],7,2),([w8,w2,w22,w0,w17,w3,w4],7,2),([w8,w2,w22,w0,w10,w3,w4],7,2),([w8,w2,w22,w0,w86,w3,w4],7,2),([w8,w22,w6,w0,w3,w4],7,2),([w8,w6,w0,w3,w26,w4],7,2),([w2,w13,w6,w0,w3,w5,w26,w4],7,2),([w2,w27,w22,w6,w0,w3,w4],7,2),([w2,w27,w6,w0,w3,w26,w4],7,2),([w2,w22,w6,w0,w3,w5,w4],7,2),([w2,w22,w0,w17,w3,w5,w4],7,2),([w2,w22,w0,w10,w3,w5,w4],7,2),([w2,w22,w0,w86,w3,w5,w4],7,2),([w2,w6,w102,w0,w3,w5,w4],7,2),([w2,w6,w0,w103,w3,w5,w4],7,2),([w2,w6,w0,w17,w3,w5,w26,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_8 (decHints cap_H 3241 [0xf66ab6b6bc0f669b,0x61dbdb4663dbdb42,0xf4d66984f84f31f6,0x7d7d2662c66f66,0xa3fa3f19b9b054f,0x9b9b2a3fa3f99b9b,0xeb8d01ef8d01ef2c,0xabab9b0fb0f1abab,0xf42abab462f62f5c,0xf49090e01010e0c8,0xeb9110242750dff5,0xf9925d5d51f112eb,0xc3b3b4c4cdcdc75,0xc066a01e3bdddd1e,0xb0b7b66ab7b6b6b9,0x2f12f31f06610dbd,0xc353f53f4d066901,0xbaa0b7b7d7d23662,0xc9c10aa009b9bab7,0xa2093f93f90aa009,0xb0beb7b3d3d2c0a,0xb0b97b01f01f17b,0xb7b7bc1fc1f5c7b,0xb901100cccc27b0b,0x5d5d51f01120ebe,0xb4c4cdcdc02f0992,0xf1e3bdddd0c0c3b3,0xab6b6b9c12f12fa3,0x97f0112f12f0bab4,0x12f12f912f12f31f,0x12f12f2c09f09f4d,0xfab9c9c0b2e70df2,0x9c9c196f00a3fa3,0x6f2c9c9c29c9c930,0xb0b7b1d1dbd16f1,0xb901f01f10b0beb,0x20b0b4c1fc1f5c0b,0x90e01017b7b0cccc,0x911024234f34f490,0x925d5d51f112ebeb,0x3b3b4c4cdcdc02f9,0x1e3bdddd4c4c0c0c,0xb6b6b9ce4fe4fd5f,0x4fe4f16b6b0bab4a,0xf4d6b6b96b6b31fe,0x80df26b6b2ce4fe4,0xd5fd5fab9c9c0b25,0xdf009c9c1d5fd5f0,0x5fd5f2d5fd5f90a6,0x1d1d70f16f16f2cd,0x1f10b0beb0b0b7b,0xc1fc1f5c0b0b901f,0x1010e0cccc20b0b4,0x234f34f49097b7b0,0x51f112ebeb911024,0x4cdcdc02f9925d5d,0xdd4c4c0c0c3b3b4c,0xb0bab20fdb1e3bdd,0xf96dfdb97fdb09fd,0xf9b9c9bab0b49fdb,0xb88f9b0a6df9b96,0xbfd5df0b2bf0b06f,0xa9f70f0107b027f0,0xf2d4f1035df37f22,0xef6b11efda11ef3b,0x9b3b3bdd3b4cea11,0xbe2fab6b6b9cdbdb,0x9f4ddbdb9dbdb0ba,0x2fa81dfdbdb109f0,0x170df2dbdb2c12f1,0xf9b9bab9c9c0b49f,0x1df9c9c99b9ba61d,0x9b9b29c9c19b9bf6,0xf5c0b0b916f16f2c,0x1f10b0be2f06f06,0x7fe2f20b0be2f01f,0xe2f9e2f900e2f2,0x2f2a9fa9fe2f1bd1,0xf112dcdc37f9922e,0x3b4c4cd4f170df51,0x3bdddd3b3b1e0c3b,0xf997f0bab20f9b3b,0xb31f9bab0b212fa0,0x2bf0b88f9b99b9c9,0xf027f0b57f0b0bab,0x1df2f20df907b031,0xc9b81dfd4f31f9a8,0x11ef8b11ef3bf222,0x3bdddd4cea11ef6b,0xd1f6b6b9c066a03b,0x6690dbdb0b366ab,0x6b30661066f66f4d,0x7d7d23662cd1f6b,0xaa009b9bab0aa0b,0x9c9c10aa009c9c9,0xb0b903d3d2c0aa2,0xb0b0006f06f5c0,0x11dfc11dfb0fb0f1,0xcccc2d11df0b0bd,0x1120dcdc37f0992,0xb4c4c96bdf26fd3f,0xb8d8d3b3b0c0c3b3,0x1f6b6b9c066a03b3,0x65c0dbdb0b366abd,0x661066f66f8af06,0x23662cd1f12f12f3,0x9b9bab0aa0b07d7d,0xaa009c9c5c0aa00,0x3d3d2c0aa209c9c1,0x6f06f5c00b0b00,0x1df06f06f100b0b0,0xc2e2f0b0be41dfa3,0x89f37f05c5c20ccc,0x4f26f51f0112089f,0xb3b0c0c3b3b4c4cd,0xf0b03b3bf3ff3f3,0xf2087f87f00a0fa,0x11609bf9bf00a0fa,0xf00b00b0d6f36b0,0x821dfd3f0112011b,0x6b36b0aa6096bdf,0xaa209b9bab0aa0b,0xdb0b366ab33d3d2c,0x1df7d7d23662c3db,0x821df0b0b821df72,0xe5a11ef3b3bcccc2,0xb3ba6fa6f76f76f1,0x160ebeba0f011003,0xebeb0b0ebeb6b01,0xd5dd3f0112011b0f,0x7f62f0a0fa0f0b05,0x75f0a0fa0f2087f8,0x6b36b0aa609bf9bf,0xaa209b9bab0aa0b0,0xb0b366ab33d3d2c0,0x9f7d7d23662c3dbd,0xcccc299f0b0b99f9,0x1e3b5a11ef5a11ef,0x3b3ba6fa6f76f76f,0x76df476df6b01160,0xf0476df476df0b04,0x76dfa0f0110011b0,0xdfd3f01120476df4,0x36b0aa6049edf49e,0x9b9bab0aa0b06b,0xaa2093f93fa0f0aa,0xb0b366ab33d3d2c0,0x3f53fa0f06600dbd,0xa0f07d7d23662c35,0xdfc1fc1f87f00b0b,0x21df0b0b821df721,0xf0a0fa0f20cccc28,0x1e5a11ef9bf9bf02,0x1e3ba6fa6f76f76f,0xeb0b0ebeb6b01160,0xa0f0110011b0f0eb,0x5d5dd3f01120ebeb,0xaa0b06b36b0aa60,0xf0a0f0aa009b9bab,0xab33d3d2c0aa2059,0xf06600dbdb0b366,0x7d23662c353f53fa,0x1f87f00b0ba0f07d,0x9f0b0b99f99fc1fc,0xf0a0fa0f20cccc29,0x1e5a11ef9bf9bf02,0x1e3ba6fa6f76f76f,0x11b0f3ccfccf0b0,0x100ccfccfa0f0113,0xf31120ccfccf6b31,0x81df41edf41edfd3,0x9b9b0bd81dfaa1dc,0x3353f53fa0f3aa30,0x530df53f53f6b3aa,0xd3d2530dfaa530df,0xc1f87f30b0ba0f03,0xb0b6b3abab33c1f,0xdf0b0b530df530df,0xa0fa0f20cccc2530,0xb6b2c39bf9bf02f3,0xf1e5a11ef232f236,0xb76f76f3b3ba6fa6,0x7f62fa0fa0f0b3b3,0x2a0fa0feb10187f8,0x9bf9bf75fa0fa0f,0x291dfab0b00b20f0,0xdf2c202101300ab,0x6b6b0bab3ab2cf93,0x26b6b2c6b6beb101,0xb1de81df1d2930df,0xdf1010e00bf81df0,0x2930df28bf8bf930,0xdf01f01f10b0beb,0x1f112cccc20b0b93,0x6f1e76f1e3b5d5d5,0xb3b3b98f98fa6fa,0x87f87f076df4d4d,0x4deb1314d4d3a0f3,0xf59cdf75f4d4d24d,0xb20f36baadb59cd,0x81dfaa09b9b42faa,0x252f52f1aa39b9bf,0xb0bc4f333d3d2caa,0xdbdb1dbdb3030dbd,0xf2dbdb2c12f12feb,0x1f10b0beb49ffa0d,0xdf20b0bfa0df01f0,0xf18c1eb0eb27ffa0,0xfa0df28bf8bffa0d,0xf1e3b5d5d51f1122,0x98f98f1ea6f76f76,0xf62fa0fa0fab3b3b,0xa0fa0feb10187f87,0x9bf9bf75fa0fa0f2,0x20f291df6b9b9b6,0xb296f019b9b054f0,0x6ab88fdf0df2c9b9,0xf81df663dbdb42f6,0xc84f84feb661dbdb,0xf1ababeb7d7d2662,0xf2ababdf0dfb0fb0,0xdf1010e0c8fdf0d,0x22df0df28bf8bfdf,0x76f1e3b5d5d51f11,0x3b98f98f1ea6f76f,0x87f62fa0fa0f0b3b,0xf2a0fa0feb13187f,0xdb9bf9bf75fa0fa0,0xb42faa0b20f36baa,0x39b9bf81dfaa09b9,0x3d2caa252f52f1aa,0x2febdbdb1c4f333d,0x531df2dbdb2c12f1,0x1f01f10b0beb49f,0xf531df20b0b531df,0xbf531df18c100327,0x1f1122531df28bf8,0xf76f76f1e3b5d5d5,0xb03b3b98f98f1ea6,0x81ddf62f35af5af0,0xf5afeb0131081ddf,0xdf75f35af5af205a,0x339f3ab341cdf41c,0x8c55f01020f20f0b,0xf20f2c320f20feb,0x1d091df2930df232,0xa309b9b0b391dfaa,0xf930df52f52f18ca,0x3d3d2930dfaa930d,0x1f01f18c0b0beb0,0xdf0b0b930df930df,0x1f8c1120cccc2930,0x1e76f82f82f5d5d5,0xf82f98f98fa6fa6f,0xf62f35af5af0b082,0xeb0131081ddf81dd,0xf35af5af205af5af,0x91df41cdf41cdf75,0xb491df18f18f1d1,0xf18c18f18f309b9b,0xfaa3fcf2f3df2f3d,0x630df18f18f20fd1,0x630df18f18f630df,0xbeb0a0adfa0adf2,0xb3fcf01f01f18c0b,0xdf0b0b20fd1faba,0x630df0b0b630df63,0xeb20f8c1100cccc2,0xf5d5d51f8c1120eb,0xcf2d1f20f20f2cfc,0x98fa6fa6f1e82f2f,0x1d6cfe3f82f82f1e,0xf191df1c81df6cf,0x1eb2cfe3f20f20fa,0xf2120df6b387fa0f,0xdf18f18f153f791d,0xf1da06df53f6b691,0xf1d6b1daa6df1de9,0xfd4f1d6f1a0f1a7,0x9b11ef82f26b3bfa,0xfa0f3003b76f3b1e,0xfe3f0b20f00e3fe3,0x3f13006cf6cfabe3,0x1ef2ce3fe3f2e3fe,0xfa0f0b4101ef410,0xfeb10187f87fc1fa,0xf02fa0fa0f2a0fa0,0x6b6b0bab3ab9bf9b,0x26b6b2c6b6beb101,0xb1d591df1d2a70df,0xdf1010e00b891df0,0xdf2a70dfa60dfa70,0x1f01f10b0beb2a70,0x2cccc20b0ba70df0,0x76f1e3b5d5d51f11,0x3b98f98fa6fa6f1e,0xe3fe3fa0ffcf003b,0x6cf6cfabe3fe3f0b,0xb20f00e3fe3f1300,0x2ce3fe3f2e3fe3f6,0xf0b4101ef4101ef,0x10187f87fc1fa0fa,0xfa0fa0f2a0fa0feb,0x18f18f1d9bf9bf02,0x18f0f96dff96df0b,0xe02f3df2f3df118f,0x8f830df18f18f6b0,0xba0adfa0adf218f1,0xbab301f01f10b0be,0xb0b830df0b0b6ba,0x12ebeb6b110cccc2,0xf26b6b2c5d5d51f1,0x98fa6fa6f3e3b2fc,0xe3f0b20f003b3b1e,0xf13006cf6cfabe3f,0x3fe3fa0f300e3fe3,0x4101ef2ce3fe3f2e,0xb6b0bab3ab4101ef,0xf6b6b06b6beb1016,0xdf26b6b2ca0f7ca0,0xf0b1d691df1d2930,0xf0e01010e00b991d,0xbf8bf930dfa0f0a0,0xf10b0beb2930df28,0xf87f0b0ba0f01f01,0xc20b0b930dfc1fc1,0x112ebeba0f110ccc,0x2fa0fa0f25d5d51f,0x1e76f3b3b9bf9bf0,0x1e3b98f98fa6fa6f,0x2faa0b9c9c6baadb,0xb9b991dfaa09b9b4,0x4daa352f52f1aa39,0xf333d3d2caa29c9c,0xdbdb3030dbdb0bc4,0xdb312f12febdbdb1,0xdbdb2ce4fe4f4ddb,0x10b0beb49ffa0df2,0xf87f0b0b4d01f01f,0xf20b0bfa0dfc1fc1,0x18c1eb0eb27ffa0d,0xdfa0fd1f4da0f03,0x32fa0df28bf8bffa,0x5d51f112ebeb4d11,0xf59cdf02f4d4d25d,0x6f76f76f3b3b59cd,0x9b61e3b98f98f1ea,0x54f006cf6cf6b9b,0x9b9b06cf6cf19b9b,0x2c9b9b26cf6cfa0f,0xbdb42f66ab6cf6cf,0x661dbdb991df663d,0x3fa0f66084f84feb,0xbeb7d7d2662c53f5,0xbaba0fb0fb0f1aba,0xbdf0df62f62f87fa,0x10e0c8fdf0df2aba,0xf0dfa0f0a0f0e010,0x102df0df28bf8bfd,0x5d51f112ebeba0f1,0xf9bf02fa0fa0f25d,0xea6f76f76f3b3b9b,0xbaadb1e3b98f98f1,0x9b42faa0be3fe3f6,0xa39b9b991dfaa09b,0x3fa0faa352f52f1a,0xf333d3d2caa2e3fe,0x312f12febdbdb1c4,0xb2ce4fe4fa0fdbdb,0xbeb49f531df2dbd,0xb0ba0f01f01f10b,0xb531dfc1fc1f87f,0xc100327f531df20b,0xdfa0fd1fa0f00318,0x2531df28bf8bf531,0x51f112ebeba0f113,0xbf02fa0fa0f25d5d,0x6f76f76f3b3b9bf9,0x3f01e3b98f98f1ea,0x3f1d6cf6cf6be3fe,0x10e36cf6cfabe3fe,0xfe3f93fcf3e3fe3f,0x101ef2ce3fe3f2e3,0xfe4f6b6634101ef4,0x63e4fe4fab661de4,0xf53f966384f84f16,0x17d7d266b30df53,0x87f6b6b96b6b45f1,0x30df26b6b2c87f7c,0x9d9fd9f1ababeb2b,0xfaa2dfd1f87fabab,0x113cccc2ababb30d,0x25d5d51f112ebeb9,0x1ef1e3bdcdc02f99,0x1e07f98f98f1e3d1,0x6cf6cfab9c9c0b,0xc9c13009c9c6b20f,0x2c9c9c29c9c93009,0xf0b1dd2f1d16f16f,0xe4fe4f6b0e0e4fe4,0x9f09f1e4fe4f0,0x80dfe4fe4f9f96df,0xcf2380df2e4fe4f3,0xb0beb0b0b6bababf,0x87f0b0b901f01f10,0x20b0b380dfc1fc1f,0xb96b6b31f101cccc,0x6b6b2ca0f7c4d6b6,0x2ebeb91102380df2,0xc02f9925d5d51f11,0x76fa6fa6f1e3bdcd,0xf0b1e3b98f98f76f,0x20f4d313e3fe3f54,0x4f00bd2f2cf9c20f,0x3f96dff96df1e4fe,0x5df0b2bf0b2e4f6b,0x1eb27f0bc4fc4ffd,0x12120df6b0a0fa0f,0xb3bf4dd4f1d6f14d,0x6fea11ef76f82f26,0x3b76f3b98f7]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_9 : List EntM := [([w2,w6,w0,w16,w3,w5,w26,w4],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM cap_T cap_d_9_9 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_9 (decHints cap_H 53 [0xf491df1d81dfab0b,0xdf2cfe3f20f20fa0,0x96dff96df1e4f791,0xbf0b2e4f6b991dff,0x7f0b0babfd5df0b2,0x2120df6b0a0f0102,0xfa0fd4f1d6f1a0f1,0xb11ef76f82f26b3b,0x3b76f3b98f76fa]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := (((cap_d_9_0 ++ cap_d_9_1) ++ (cap_d_9_2 ++ (cap_d_9_3 ++ cap_d_9_4))) ++ ((cap_d_9_5 ++ cap_d_9_6) ++ (cap_d_9_7 ++ (cap_d_9_8 ++ cap_d_9_9))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 cap_l_9_1) (LevelM_append cap_l_9_2 (LevelM_append cap_l_9_3 cap_l_9_4))) (LevelM_append (LevelM_append cap_l_9_5 cap_l_9_6) (LevelM_append cap_l_9_7 (LevelM_append cap_l_9_8 cap_l_9_9))))
set_option maxRecDepth 16384 in
def cap_d_10_0 : List EntM := [([w98,w1,w7,w2,w0,w5,w4],8,2),([w23,w1,w7,w2,w0,w5,w4],8,2),([w23,w1,w8,w2,w0,w3,w4],8,2),([w23,w1,w2,w0,w10,w3,w5,w4],8,2),([w23,w1,w2,w0,w9,w3,w4],8,2),([w23,w2,w6,w0,w3,w5,w4],8,2),([w14,w1,w15,w2,w0,w3,w5,w4],8,2),([w14,w1,w7,w2,w0,w5,w4],8,2),([w14,w1,w8,w2,w0,w3,w4],8,2),([w14,w1,w2,w0,w10,w3,w5,w4],8,2),([w14,w1,w2,w0,w9,w3,w4],8,2),([w14,w1,w2,w0,w3,w38,w5,w4],8,2),([w14,w1,w2,w0,w3,w12,w5,w4],8,2),([w14,w2,w6,w0,w3,w5,w4],8,2),([w14,w2,w0,w17,w3,w5,w4],8,2),([w99,w1,w2,w0,w10,w3,w5,w4],8,2),([w44,w1,w7,w2,w0,w5,w4],8,2),([w44,w1,w8,w2,w0,w3,w4],8,2),([w44,w1,w2,w0,w10,w3,w5,w4],8,2),([w44,w1,w2,w0,w9,w3,w4],8,2),([w44,w2,w6,w0,w3,w5,w4],8,2),([w62,w1,w7,w2,w0,w5,w4],8,2),([w62,w1,w2,w0,w10,w3,w5,w4],8,2),([w1,w63,w7,w2,w0,w5,w4],8,2),([w1,w63,w2,w0,w3,w5,w4],8,2),([w1,w15,w7,w2,w0,w5,w4],8,2),([w1,w15,w8,w2,w0,w3,w4],8,2),([w1,w15,w2,w56,w0,w3,w5,w4],8,2),([w1,w15,w2,w6,w0,w3,w5,w4],8,2),([w1,w15,w2,w0,w17,w3,w5,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_0 (decHints cap_H 4394 [0xf2a1dfa1f01b01b0,0x50fc0fc02b02b0a1,0xf0b5f021dfb5f050,0xf0774b09f5df060,0xf77cb60f361df06,0xffc0772b01c1c1b6,0x560f77fb60f80f80,0x8a1f0bbbb1b0adad,0x8850bbbb2b088008,0x4b4b1b06d6db5f0,0xf2b04b4b003c3ccb,0xcdfb04b4b50e0fe0,0xf30f2d01b1b2b0cd,0x1b1b021df150df30,0xf02b2b509d9d574f,0x1e41f1eb3f0d0df0,0x10f080801e5b6c6c,0xdf14f01b01b010f0,0xfc02b02b014f3a1,0xf4bf93cdf05050fc,0x10f010f0778093cd,0x7cb60f461df060f0,0x772b01c1c1b60f7,0xf77fb60f80f80ffc,0xf0bbbb1b0adad560,0xbbbb2b0880088a1,0x4b1b06d6db5f0885,0x4b4b003c3ccb04b,0xb04b4b50e0fe0f2b,0xf2d01b1b2b0cdcdf,0xf1b1b4bf34f30f30,0xf02b2b509d9d54b,0xc1e41f1eb3f0d0df,0xfc02b02b01e5b6c6,0x1df14f01b01b0fc0,0xf010f0808014f2d,0xdfabf93cdf050501,0xf0fc0fc0772b093c,0x11f77cb11fe5f011,0xf10f077801c1c1b,0xd511f77fb11f50f5,0x2d92f02b2b1b0ada,0xb502b2bbb080802d,0x4b1b00d0db9f02b2,0x4b4b003c3ccb04b,0xcdfb04b4b50eded8,0xffdfd801b1bbb0cd,0xd9d5abf1b1babf19,0xb3f6d6d00f088509,0x5becec6c6c1e5b1e,0x814f7b14fcb0cb5b,0xfc2b02b10f010f80,0x10df93cdf505fc0,0xcbe5f0110df93cdf,0xdf777c1c1c14f77,0xf50f10f7781c1c11,0xfb80f80ffc772b50,0xc0c89df00adad577,0xb3c3c003f03f83c3,0x3ffb3c3c563f63f2,0x1fa1f8cbcbbb23f2,0xf92f92f2dcbcb2ba,0xcf010df5cbcb010d,0xf2b02b0e08080e07,0x10df50af34f010d,0xf885bbbb2b8805,0xd0df0f2b2b56d6d,0xe5becec1e6c3eb3f,0x4fc2f14f01b01b01,0x80fc0fc02b02b01,0x93cdf05050bd0e08,0xf0f2f093cdf610df,0x1c1bf2f77cbf2fe5,0xa4fa4ffc0772b01c,0x2f50f50ff2f07780,0x1b0adad5f2f77fbf,0xb4b003c3ccb04b4b,0x4b4b0003f03f2b04,0xdfb04b4b50eded80,0x5f2d01b1b2b0cdc,0xffdfd801b1b0005f,0x610df1b1b610dfa9,0xdf9f02b2b509d9d5,0x1af8c00f088500d0,0xcec5b5b6c6c3eb3f,0xf7c1b7c1b7c5b5be,0xf7c87c87c8b8b14,0xc7c8b8b2b7c8b8b1,0xdf7c8b8b57c15f0f,0x7f1b09fbdf6af93c,0xe0e5fe5fcb0e7fe,0xf00e5fe5f80461df,0x50e7fe7f2b0e5fe5,0xfce01effb0e5fe5f,0x1c1b477a2f4ce01e,0x50f50f8077001c,0xaf6af80f80f2b077,0x1bbb0adad56af776,0x1b1b2b0fdfd801b,0x1b6af6af30f30f2d,0xb088009d9d56af1b,0xd6d00f08850bbbb2,0xf0d0df0f02b2b506,0xf1e5b7721ef7721e,0xa21ef6921ef6921e,0x60df4d2f7c07c3ec,0x8d71df4d2f4b04b5,0xf2b02b28f8c28f80,0x5fbd2ffbe6fd2fe6,0xdf4520df777c5d2f,0xdfe7f4ac774bd61,0xf10f778661df7b52,0xf80ffc772b50f50,0x8bb3bbadad577fb8,0x2dd1f2d2b32b874f,0x4ffbd2ffb5810df5,0x84b4b74fc89df7b7,0xe0f2b4b4b74feded,0xbbcdcdfb4b4b5e0f,0xf2bbbfbbf8a2fa2f,0x87df287df2da2fa2,0xf9d9d5a2fa2fd2f2,0xf885bbbb2b88f5,0xd0df0f2b2b56d6d,0xf1e5b5e22f1eb3f,0xf28f328f60f8086,0x91df60f60f4b04b6,0xf2b02b60f9b1dfb,0x60ffb60fe6f3e6f6,0x860f5b90df560ffb,0xfc47df310f60f77,0x761df60f60f774b6,0x861df60f60f961df,0xffc60f772b60fdaf,0x560f77fb60f80f80,0x38833bbbbcb3adad,0xf38853bbbb2b3883,0x4b4ba2f74f6d6db5,0x34b4b333c3ccb74f,0x4b5a10dfe0fe0f2b,0xcb2b3cdcdfb74f4b,0xa10df92f92f2d3cb,0xd9d574fcbcbb90df,0xf0d0df0f32b2b539,0xe5b6c6c1e41f1eb3,0x3e6f11f2b02b11f1,0x1f11f4b04b11fe6f,0xf80811f39fdc1df1,0xffb11f28f8c28f11,0x1f5c90df511ffb11,0x1f15f3fc11f772b1,0xa61df11f11f774b1,0xb61df11f11fc61df,0xf10f11f77811fdaf,0x511f77fb11f50f50,0xd92f32b2bcb3adad,0x532b2bbb383832d2,0xf74f0d0db9f32b2b,0x33c3ccb74f4b4ba2,0xb5d8feded834b4b3,0xbbb3cdcdfb74f4b4,0xdfd8fbbfbbf83cbc,0x39d9d574fcbcbc90,0x1eb3f6d6d00f3885,0x5b5becec6c6c1e5b,0xf808f1f4f1f3c03c,0xfe6f2b02b28f8c28,0xf5fb010dffbe6f46,0xf1f4f1f773c5a90d,0x80e7b777cdaf7b7b,0xc772b50f50f10f77,0xadad577fb80f80ff,0xc3c74fc89df7b74f,0xb3c3c74f03f03f83,0x3ffb3c3c563f63f2,0x4df7b8cbcbbb23f2,0x92f92f2dcbcb2b8f,0x337b7cf7b5cbcb7b,0x7b2b7b2b337b87b8,0xdf57b5810df810df,0xf885bbbb2b88561,0xd0df0f2b2b56d6d0,0x5becec1e6c3eb3f0,0xf1ff2f4b04bf2f1e,0x2b02bf2ff1f002df,0x808f2fe6f3e6ff2f,0xffbf2fbdbdf2ff2f,0x2f5d90df5f2ffbf2,0xf071dfacf2f774bf,0xdaf171dff2ff2fe7,0xfa4ffcf2f772bf2f,0xff2ff2f778f2fa4,0xd5f2f77fbf2f50f5,0x1df4b4ba2ff5fada,0xb34b4b333c3ccb56,0xded834b4b33acac2,0xd90df4b4b5e10dfe,0x2d3cbcb2b3cdcdfb,0xcbcb33a89dfa89df,0xdfe10dfbbfbbf83,0x539d9d5f5fcbcbd9,0x88530d0df9f32b2b,0xeb3f1afd90df00f3,0xb5becec5b5b6c6c3,0x808f1f4f1fed0ed5,0xbd37c07c28fbd28f,0xfbe6f3e6f2b02bbd,0xf4ac77ed5f5f5fb3,0x50f10f778daf43e7,0x2b50f50f3777c50f,0xd577fb80f80ffc77,0xf03fcbededa2fada,0x2beded3af2df3303,0xa1ddffbeded5acac,0xfbbf8cbcbbba1ddf,0xbcb7ba2fa2fd2fbb,0xf92f92f2dcbcb2bc,0x2b8839d9d5cbcb74,0xe36d6d00f885bbbb,0xb5810df52bd1f2b0,0xdf0f2b2bfbfb74ff,0x1eec6c6c3eb3f0d0,0xf1f4f1f4b04b1e5b,0x2b02b28fbd28f808,0xf5f5fb3fbe6f3e6f,0x80e7be7f4ac774b5,0xb777c50f50f28f77,0x80ffc772b50f50f7,0xbbbfadad577fb80f,0xd84b4b33c3c7b4b4,0x3c3c7b4b4b74fede,0x4b5e0fe0f2b4b4b3,0xa73df37bcdcdfb4b,0xfa89df2dbbfbbf2b,0xddf5bbfbbf7ba89d,0xf35f2b883a9ddfa9,0x7b35f35f00f88535,0xf810df7b2b7b2b33,0xf0f2b2b557b5810d,0xeec6c6c3eb3f0d0d,0xce5f7ce7f7c1e5b1,0x7c87c87c8b8bf1f7,0xc8b8b2b7c8b8b28f,0xfb7c07edffcfe6f7,0x2f45810df57c8b8b,0xf1ff1fcb4e7fe7fa,0x7f84961df3761df3,0xc61df3a61df3e7fe,0xf5810dfe7fe7f2b4,0xefce01effb4e7fe7,0xb7bcb477a2f4ce01,0xf50f8477e61df3c,0xf80f2b477f61df35,0x5477810df810df80,0xbbf84cbcbbb3adad,0x92f2d4cbcb2b3bbf,0xbcb810df810df92f,0xf88071df39d9d54c,0x885810dfbbbb2bd1,0x10df6d6d00f810df,0xd0df0fd1f2b2b58,0x1e5b8921ef8921ef,0x1e9921efecec6c6c,0xb8bf1f7c1c1c4b7c,0xb2f28f7c1c1c87c8,0xe6f7c1c1c2b7cb2f,0x7c1c1cfb7c64f64f,0x1df7b77bdf790df5,0xb3c3cdaf7b4b4b66,0xf33c3c7b7b4b4b77,0xf3eded844b4b861d,0xfe0f2b44b4bb61d,0xcdcdfb44b4b5d2fe,0xc7b87bdafdafbb7b,0xf2d7bdafdaf2b7b5,0xdaf7b7b847df847d,0xb7b83bdf7b57bdaf,0x2b7b50f50f87b77b,0x7b7b80f80ffc7b77,0x8171df3adad57b77,0x5f8853bbbb2bd1f8,0x1f2b2b536d6d00ff,0xef8921ef0d0df0fd,0xecec1e6c5b5b8921,0xf1f3c03c1e9921ef,0xf7b14fcb7bcbf1f4,0x2b10f8c10f80814,0x10dffbfc46ffc2b,0xf1f773c52f0df5fb,0x14f7b14f77cbf1f4,0x50f50f10f7780e7b,0x77fb80f80ffc772b,0x74fb7f7b74fadad5,0x3c74f03f03f83c3c,0xb3c3c563f63f2b3c,0x1f8cbcbbb23f23ff,0xf92f2dcbcb2ba1fa,0x7b7cf7b5cbcb7b92,0x2b7b2b337b87b833,0x57b52f0df2f0df7b,0x885bbbb2b88271df,0xdf0f2b2b56d6d00f,0xecec1e6c3eb3f0d0,0xb05bf0e080801e5b,0x1b0ab1df0e04b04,0x7b4df4a1dffd01b,0x5050fc0fc02b02b,0x77801af3c0df00f,0xf0774b09f5df060f,0xf77cb60f371df060,0xfc0772b01c1c1b60,0x60f77fb60f80f80f,0xa1f0bbbb1b0adad5,0x850bbbb2b0880088,0x4b4b1b06d6db5f08,0x2b04b4b003c3ccb0,0xdfb04b4b50e0fe0f,0x30f2d01b1b2b0cdc,0xb1b3c0dfc20df30f,0x2b2b509d9d574f1,0xe41f1eb3f0d0df0f,0x2b02b01e5b6c6c1,0x6f0e04b04b0fc0fc,0xd3d1dffd01b01b0f,0xf4c0df00f05050f,0x74b0fc0fc0772b00,0xcb11f471df011f07,0x11f01c1c1b11f77,0xad511f77fb11fa7f,0xd2d92f02b2b1b0ad,0x2b502b2bbb080802,0xb4b1b00d0db9f02b,0x804b4b003c3ccb04,0xdcdfb04b4b50eded,0xdffdfd801b1bbb0c,0x574f1b1b4c0dfe20,0x6d6d00f088509d9d,0xcec6c6c1e5b1eb3f,0x1f0f1f3c03c5b5be,0x7ca1f7ba1fcb0cbf,0xfc2b02b7b7b07c0,0xf2c0df00f505fc,0xf77cbf1f0f1f773c,0xc110df777c1c1c14,0x772ba7f0110df1c1,0xdad577fb80f80ffc,0xf03f83c3c0b7f00a,0x563f63f2b3c3c003,0xcbbb23f23ffb3c3c,0xdcbcb2ba1fa1f8cb,0xf5cbcb74f92f92f2,0x2b0e08080e07cf74,0xb20dfb20df74f2b0,0x85bbbb2b880574f5,0xf0f2b2b56d6d00f8,0xcec1e6c3eb3f0d0d,0xc0ac04b04b01e5be,0xda32dffd01b01b0a,0x50fc0fc02b02b0f,0x4b000f5c0df00f05,0xf77cbf2fac0ac077,0xfc0772b01c1c1bf2,0xfbf2fa7f0f2f0fc0,0xb4b1b0adad5f2f77,0xb04b4b003c3ccb04,0xded804b4b00acac2,0xb0cdcdfb04b4b50e,0x5f05f2d01b1b2,0xf5c0dffdfd801b1b,0x9d55c0df1b1b5c0d,0xd0df9f02b2b509d,0xb3f00fbd00f08850,0x5becec5b5b6c6c3e,0xb8bac7ce5f0e7c5b,0xb8bfd7c1b7c1b7c8,0x5f0fc7c8b8b2b7c8,0xdf00f7c8b8b57c1,0xfcb0acac1b000fb2,0xc80371df0e0f1ff1,0xac2b0471df0e0aca,0x5f85ffb0acac50ac,0x1c1b74f77a2f74f8,0x7700a7f08077001c,0xdfb20df80f80f2b0,0xadad5b20df77b20,0xb2b0fdfd801b1bbb,0x20df30f30f2d01b1,0x5b20df1b1bb20dfb,0xbbbb2b088009d9d,0xb2b506d6d00f0885,0xf7721ef0d0df0f02,0xf6921ef1e5b7721e,0xeda21efecec6921e,0x4b010f010f080801,0xb01b0cb1df0e04b0,0x5030f5a1df30f01,0x780f0fed0dff0f05,0xf0774b08b8b10f07,0x60f77cb60f8b8b60,0xfcbf060f01c1c1b,0x1b0adad560f77fb6,0xb0880088a1f0bbbb,0xd6db5f08850bbbb2,0x3c3ccb04b4b1b06,0x50e0fe0f2b04b4b0,0x1b2b0cdcdfb04b4b,0x9d0df30f30f2d01b,0xd9d574f1b1bed0df,0xb0d0df0f02b2b509,0x6c6c1e41fbcbc5b5,0xf1f0f1f3c03c1e5b,0x47df7b947dfcb0cb,0xf8087b7b07c07c9,0xdd0dff0f50510f01,0xcb8b8bf1f773cf0f,0xdf777c1c1c14f77,0xf50f10f7781c1c11,0x577fbcbf0110df50,0xf83c3c0b7f00adad,0xf63f2b3c3c003f03,0xb23f23ffb3c3c563,0xcb2ba1fa1f8cbcbb,0xbcb74f92f92f2dcb,0xe08080e07cf74f5c,0xdf9d0df74f2b02b0,0xbbb2b880574f5bd0,0x2b2b56d6d00f885b,0xbbcbc5b5b0d0df0f,0x1e5becec1e6c5b5,0xf077bb08b8b30770,0xb8b30774b08b8b10,0x2b01c1c1b377cb38,0x77fb380f80ffc077,0x2d02b02b0adad53,0xfce0dfb5f050502d,0xe08f4df671df00b5,0xb50bbbb2b0571df0,0x4b1b06d6db5f0bbb,0x4b4b003c3ccb04b,0xb04b4b50e0fe0f2b,0xf2d01b1b2b0cdcdf,0xbce0dfce0df30f30,0xb509d9d5ce0df1b1,0xfbcbc0d0df0f02b2,0xb30777c01e5b5e22,0x38b8bac0774b08b8,0x77bb01c1c1b377cb,0x772b050f50f10f0,0xd5377fb380f80ffc,0x2d02d02b02b0ada,0xb5fce0dfb5f0505,0xb003c3ccb04b4b1b,0x4b4b00ededbb04b4,0x4b4b50e0fe0f2b0,0x8c01b1bbb0cdcdfb,0xf2d01b1b2b0fdfd,0x1b1bce0dfd2f30f3,0x771df0e09d9d5d2f,0xf0bbbb50bbbb2b0,0xdf0f02b2b506d6d0,0x1e5b5e22fbcbc0d0,0x808b8ba91df07700,0x774b08b8b10f077,0x7a2f74f8b8b871df,0xfc0772b01c1c1b47,0xdf77fb74f80f80f,0x80bb0bb0adad5fe,0x502d02d02b02b08,0xbb1b0fbfe0dffb05,0xbbb2b088008800bb,0xf006d6db5f08850b,0x2b04b4b00b7f971d,0xdfb04b4b50e0fe0f,0x30f2d01b1b2b0cdc,0xb1bfe0dfe30df30f,0xf02b2b509d9d541,0x5b5e22fbcbc0d0df,0x8b8bcc1df077001e,0x74b015f0fc0772b0,0x2f74f8b8ba71df07,0xf077801c1c1b477a,0xf77fb74f50f50f10,0x2b02b0adad50f0d,0x8080bb0bb02d02d,0x1b0fb0f0dffb0505,0xb080802d2d002b2b,0xdb9f02b2b502b2bb,0xb00b7fb71df000d0,0x4b4b50eded804b4,0xd801b1bbb0cdcdfb,0xb1b0f0dff30dffdf,0xd00f088509d9d541,0xe5b22f22fbcbc6d6,0xe05b5becec6c6c1,0xf4a2f8b8bac4b04b,0x8b10f8088b8b1ba2,0xbfbfc0fc8b8b2b8b,0x8bb0bb5720df58b8,0xb5052d02d2b02b80,0x40acac04b4b0fb4f,0x4b0eded84b4b0b7f,0xb4b4b5e0fe0f2b4b,0x7b1ba2f4a2fcdcdf,0xc2b02b808bb0bb1b,0x545720dfd2f4fc0f,0xb1b2bfdfd81b1bbb,0xd51b1b430f30f2d1,0xf885bbbb2b8809d9,0xdf0f2b2b56d6d00,0xc1e5b7e22fbcbc0d,0x2fe7f008b8b47c07,0xf8088b8b1ba2f4a,0x5f0fc8b8b2b8b8b1,0xbb5d30df58b8bfb1,0x2d02d2b02b808bb0,0xf00b7f40fb4fb505,0xa71df00acac8871d,0x85ffbacac5acac2b,0x1b7b1ba2f4a2f85f,0xf42b02b0e08080e0,0x1b1bbb545720dfd2,0x30f2d1b1b2bfdfd8,0x8809d9d51b1b430f,0x6d6d00f885bbbb2b,0xbcbc0d0df0f2b2b5,0x41c1c7c1e5b7e22f,0x8b8bac1c1c4b8b8b,0xc1c8661df7b520df,0x1c1c2bb2fb2f10f1,0xf51c1cfb64f64ffc,0x48bb3bb77bdf3a0d,0x20df52d42d2b32b8,0xb0b7f7b7bfb4fb52,0xd84b4b4acac7b4b4,0xe0fe0f2b4b4b4ede,0xb1bbbcdcdfb4b4b5,0xf2d1b1b2bfdfd81,0xadf7b51b1b7b30f3,0x2b02b87b8bb0bb7b,0x720dfd2f7bfc7bfc,0xbbb2b88c71df57b5,0x2b2b56d6d00f885b,0x7e22fbcbc0d0df0f,7771]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_1 : List EntM := [([w1,w15,w2,w0,w10,w3,w5,w4],8,2),([w1,w15,w2,w0,w9,w3,w4],8,2),([w1,w15,w2,w10,w3,w5,w4],8,2),([w1,w15,w0,w10,w3,w5,w4],8,2),([w1,w68,w2,w0,w17,w3,w5,w4],8,2),([w1,w68,w2,w0,w3,w5,w4],8,2),([w1,w18,w7,w2,w0,w3,w4],8,2),([w1,w18,w7,w2,w0,w5,w4],8,2),([w1,w18,w7,w2,w0,w4],8,2),([w1,w18,w2,w0,w3,w4],8,2),([w1,w7,w8,w2,w0,w3,w4],8,2),([w1,w7,w8,w2,w0,w5,w4],8,2),([w1,w7,w8,w2,w0,w4],8,2),([w1,w7,w2,w46,w0,w5,w4],8,2),([w1,w7,w2,w6,w0,w3,w5,w4],8,2),([w1,w7,w2,w6,w0,w5,w4],8,2),([w1,w7,w2,w29,w0,w5,w4],8,2),([w1,w7,w2,w37,w0,w5,w4],8,2),([w1,w7,w2,w0,w17,w3,w5,w4],8,2),([w1,w7,w2,w0,w17,w5,w4],8,2),([w1,w7,w2,w0,w36,w3,w5,w4],8,2),([w1,w7,w2,w0,w36,w5,w4],8,2),([w1,w7,w2,w0,w10,w3,w5,w4],8,2),([w1,w7,w2,w0,w10,w5,w4],8,2),([w1,w7,w2,w0,w9,w3,w4],8,2),([w1,w7,w2,w0,w9,w5,w4],8,2),([w1,w7,w2,w0,w9,w4],8,2),([w1,w7,w2,w0,w32,w5,w4],8,2),([w1,w7,w2,w0,w38,w5,w4],8,2),([w1,w7,w2,w0,w12,w5,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_1 (decHints cap_H 4296 [0x8b8b47708b8b4770,0x520df1c1c7b7774f,0xf10f7781c1c7b77,0x80f80ffc772b50f5,0x8bb0bbadad577fb,0xfb5052d02d2b02b8,0xf00808971df00fb4,0xb4fb5052b02bb71d,0xd2b02b87b8bb0bbf,0xe0dfee0df7b2d7b2,0x7b87b8007b57b5e,0x20dfd2f7b2b7b2b0,0x85bbbb2b88057b57,0xf0f2b2b56d6d00f8,0xe5b7e22fbcbc0d0d,0x8b8bcf1df077001,0x2ff5f8b8bac0774b,0xb01c1c1bc71df77a,0x7780a4fa4ffc0772,0x77fbf5f50f50f8c0,0x2b02b0adad51f0df,0x80771df0e02d02d0,0xfb1f0dffb0505080,0x4b4b00b7fe71df00,0xd804b4b00acac2b0,0xcdcdfb04b4b50ede,0x5f05f2d01b1b2b0,0xff5ffdfd801b1b00,0x9d9d5f5f1b1b1f0d,0x500d0df9f02b2b50,0xfbcbc1af8c00f088,0x5b5becec5b5b3e22,0xdf08b8b14f077cb0,0x74f8b8bb7f077c89,0x7801c1c1b7b77a2f,0x772b050f50f10f07,0x77fb74f80f80ffc0,0xbcbbb0adad5ee0df,0xcbcb2b0a1fa1f80c,0xcbcb5092f92f2d0,0xfb7f007cfee0dffb,0xf35dff35df80b7,0xdf747df2b0b7fb7f,0x1ffb0b7fb7f50747,0xdfd87b1b1b0061f6,0xf30f2b7b1b1b00f,0xb1b1bee0dfee0df3,0xbbb2b088009d9d57,0xb506d6d00f08850b,0xa21ef0d0df0f02b2,0x1effa21efea21efe,0x3eea21ef1e5bfa2,0xdf7b8b8bf1f4773c,0x7b1c1cb7f7b77c89,0x77801c1cac7b774b,0x772b050f50f10f8c,0xfbd2f80f80ffcd2f,0xcbb0adad5ee0df77,0x3c2b003f03f803c3,0xc3c5063f63f2d03c,0x7fbb7b23f23ffb43,0x35dff35df87bb7fb,0xf2d7bb7fb7f2b7bf,0xb7f7b7b747df747d,0x7b7b61f61f57bb7f,0xb7b7beded87b4b4b,0xb7be0fe0f2b7b4b4,0x1df0cdcd57b4b4b7,0xc8850bbbb2b088e7,0x2f2b2b506d6d00f8,0xe22fbcbc0d0df0fd,0x8b8b41c1c7c1e5b5,0x520df8b8b41c1c4b,0xb2f10f1c1c8daf7b,0x4f64ffc1c1c2bb2f,0xbdf4a0df51c1cfb6,0x14f7c14f1b7b1b77,0x4fc2b32b848bb3bb,0x1bfb4fb5220df5fc,0xe7b14f7b14f4b4b,0xb4b4b4eded84b4b4,0xcdfb4b4b5e0fe0f2,0xb2bfdfd81b1bbbcd,0xb1b7b30f30f2d1b1,0xb8bb0bb7badf7b51,0xf7bfc7bfc2b02b87,0x1df57b54a0df4a0d,0xf885bbbb2b88f7,0xd0df0f2b2b56d6d,0x1e6c1ed921efbcbc,0xdf0777c01e5becec,0x1df0774b08b8b720,0x77a2f520df8b8b08,0x10f077801c1c1b7b,0xffc0772b050f50f,0xdf77fb520df80f8,0xf7b1b01b0adad54a,0x80bb0bb014f7c14,0x50fc0fc02b02b08,0x4b1b0fb4a0dffb05,0x4b0014f7b14f7b4b,0xb04b4b00eded804b,0xfb04b4b50e0fe0f2,0xfd87b1b1bbb0cdcd,0x30f2d7b1b1b2b0fd,0xb1b4a0df4a0df30f,0xb2b088009d9d57b1,0x6d6d00f08850bbb,0xcbc0d0df0f02b2b5,0xcec6c6c1ed921efb,0x5f0fc0772b01e5be,0x774b08b8b3077001,0x1c1b377cb38b8b30,0x350f50f8c077001c,0xb2b1b0adad5377fb,0xd002b2b502d2d002,0x1dfa1f01b01b00d0,0xebfb5f05050a1fd8,0xc3ccb04b4b1b0b5f,0x4b4b50af2df0e03,0xd8c01b1b00cdcdfb,0xebf1b1bebf79ffdf,0xf8c00f050509d9d5,0xc1e41f5b5bbcbc1a,0x77005b5becec6c6,0xb8b307780e52df03,0x7cb38b8b30774b08,0xf3077001c1c1b37,0xadad5377fb380f8,0xb1df9a1df001b01b,0x5b1dfebf0050506,0xdf0e088a1f01b01b,0xdfebfb5f08850806,0xc3ccb04b4b1b014c,0xe0fe0f004b4b003,0x1b00cdcdfb04b4b5,0xf79f30f30f32f01b,0x509d9d5ebf1b1beb,0xbc7cbdf32ff0f050,0xb6c6c1e41f5b5bbc,0xc52dffc3772b01e5,0xb8b981df3778015f,0x881df181df774b08,0x1b281df77cb38b8b,0xdad5ebf77fb31c1c,0x1df381df2b2b1b0a,0xfebf2b2b502d2d78,0x571df1b00d0d681d,0x885088a1f481df1b,0xb014cdfebfb5febf,0x3c3ccb581df4b4b1,0xfcdcdfbebf4b4b50,0xd9d5ebf1b1bebf79,0x6c1e41f5b5bbcbc9,0x3ffc3772b05b5b6c,0xdfa81df774b015fc,0x81df77cb38b8b091,0x1df8c77801c1c1bc,0xebf77fb350f50ff8,0xfc3f2b2b1b0adad5,0xfc3f2b2b502d2dc3,0x1df4b4b1b00d0dc3,0x4b4bebf03c3ccbe8,0xbebf4b4b50eded80,0xc1b1bb81df0cdcdf,0x1b1bebf1bffdfd88,0xf8c88509d9d5ebf,0xc1e5bbcbc1afebf0,0x77005b5becec6c6,0x5f0fc0772b08b8b3,0x7cb38b8b30774b01,0xf8c077001c1c1b37,0xadad5377fb350f50,0x1b02b02b0c3f0e0,0x50a1f8d1dfa1f01b,0xb0b5f611dfb5f050,0xe02d2d92f02b2b1,0x2b2b502b2b00ebf,0xb04b4b1b00d0db9f,0xb50af2df0e03c3cc,0x1b1b00cdcdfb04b4,0x11dfb40dffdfd8c0,0x9d9d5611df1b1b6,0xbcbc1af8c00f0505,0xec6c6c1e5b41f41f,0x8b10f077805b5bec,0x74b054f03077008b,0xc1b377cb38b8b307,0x380f80f3077001c1,0x8800adad5377fb,0x8a1f0bbbb1b0bbbb,0x8850bbbb0088008,0x2f01b01b06d6db5f,0xfb9f0505092f13f9,0xb04b4b1b0b9f611d,0xb4b50fbf0e03c3cc,0xf01b1b00cdcdfb04,0x1dfb40df30f30f32,0x9d9d5611df1b1b61,0x7cbdf32ff0f05050,0x6c1e5b41f41fbcbc,0x8b10f377801e5b6c,0xfd52dffc3772b08b,0x91df291df774b015,0xb391df77cb38b8b7,0x5611df77fb31c1c1,0xbbb2b088ebf0adad,0xa1f491dfbbbb1b0b,0x6db5f611df885088,0x2f591df2b2b1b06d,0x611df2b2b502d2d9,0xdf4b4b1b00d0db9f,0xf4b4b503c3ccb691,0xfb40dfcdcdfb611d,0x9d5611df1b1b611d,0x1e5b41f41fbcbc9d,0x5df060f05b5b6c6c,0xf8b8b334b04b09f,0x2b08b8b1b3cb3cb6,0xfb60f15f3fc38b8b,0xf1b05c01df538b8b,0x28f28fa1f310f10,0x10f10f2b0981df33,0x6fdfb5f310f10f50,0x2af34b4b00d6fdfd,0xd91df4b4b1b02af3,0xf2b04b4b303c3ccb,0xc01df4b4b50e0fe0,0xf1b3cb3cb3cdcdfb,0xb3c91df0301bfa1d,0xdf53fb34ffb32b32,0xf2d31b1b2b05c01,0x1bc01df5f0df30f3,0x2b509d9d5c01df1b,0x1fbcbc0d0df0f32b,0x7c07c1e5b6c6c3e4,0xb1bcb3cb0e08b8b3,0x8b2b8b8b8c0e08b8,0xf58b8bfb15f0fc8b,0xa1f4a1f1b01b52a,0x5f5052b02ba81df0,0xdfcb1b01bb5f2afb,0xb3004c1df00cbfb1,0xbbdf2affb5052b02,0xdf1ba2f891dfa2f9,0xb0e0bd040e01b0b1,0xaf54bf34f2af2b02,0x1b2bfdfd41b1b052,0xb1b2af30f30f2d1b,0x2b0a1df009d9d51,0x2b51af8c00f5052b,0x41fbcbc0d0df0f2b,0x801e5becec6c6c3e,0xf060f08b8b10f380,0xcb761dfcb60f461d,0xc38b8b2b08b8b1b4,0x8b8bfb60f15f32ff,0x4bbbb1b052af52af,0x2b088181df088a1f,0x6db5f2af8850bbbb,0xfcb41b871df1b06d,0x1df3291df0cb0c1d,0x9f502bc40df2b079,0x2f49bbdf2affb452,0xb1df1b4a2f991dfa,0x4f91df0e91df01b1,0x34f2af29f2b32f2b,0x1b1b2b052af544bf,0xb2af29f30f30f2d4,0xf2b2b509d9d541b1,0x41fbcbc0d0df0f32,0x77bb01e5b6c6c3e,0x8b30774b08b8b10f,0xb3b2fb2f3077008b,0x772b01c1c1b377c,0xd5377fb380f80ffc,0x1df0e0bbbb00ada,0xf4df7b00bbbb1b07,0xbbbb2b0b81df0e08,0x6d6db5f0bbbb50,0xb1b0875df0e04b4b,0x4b4b003c3ccb04b4,0x4b4b50e0fe0f2b0,0x2d02b02b0cdcdfb,0xf711df00f050502d,0xf30f2d01b1b2b01a,0x1b1b711df711df30,0x2b2b509d9d5711df,0xe41fbcbc0d0df0f0,0xf077801e5b1e73f1,0xb8b30774b08b8b10,0xcb364f64f3077008,0xc0772b01c1c1b377,0xad5377fb380f80ff,0xb035f35f008800ad,0x880088a1f0bbbb1,0x6db5f08850bbbb2b,0x63f63f004b4b006d,0x3c3ccb04b4b1b0,0xb50e0fe0f2b04b4b,0xf05050cdcdfb04b4,0xf01a1df0f0f99ff0,0x599f1b1b99f99f9a,0xdf0f02b2b509d9d,0xc5b5b1e41fbcbc0d,0x8b31c1c7c1e5b6c6,0x60f8b8b31c1c4b8b,0xfb2f31c1c60fdaf3,0x64f64ffc1c1c2bb2,0x7bdf6a0df51c1cfb,0x30a1f7ba1f1b31b7,0xf2bc81df337b7b30,0xf6a0dfb5f5352bd1,0x3c3c14f4b4b1bb5,0xf343c3c0b1df4b4b,0xfe0f2b4b4b3af2d,0xb1b3cdcdfb4b4b5e,0xf2d1b1b2bfdfd41,0xdf51b1b6a0df30f3,0xbdbd40037badf6a0,0xf6a0dffc3fc2b02b,0xdf3356a0df54bf34,0xdf00f5352b32b6a1,0xdf0f2b2b51af6a0,0xc1e6c1e41fbcbc0d,0x31c1c860f1e5bece,0x1c1c4b60f8b8b10f,0x60f60f8b8bdb1df4,0xc1c2b60fdaf861df,0xcfb60f64f64ffc31,0xdf6a0df56a0df1c1,0x88a1f4bbbb1b377b,0xf388fa1df4bbbb03,0x853bbbb2b388281d,0x1b46d6db5f6a0df8,0x4b043c3c14f44b4b,0x1df33c3c1b1df44b,0xfe0fe0f2b44b4b39,0xcdcdfb44b4b5320d,0x30f30f2d41b1b2b3,0x541b1b6a0df320df,0x2b02b37badf6a0df,0xdf320dffc32ffc4,0x56a0df544bf34f6a,0xdf0fc40df2b2b53,0xb1e6c1e41fbcbc0d,0x3774b8b8b37701e5,0xf1c1ca1f7738b8b,0x50f8c7701c1c3776,0xb80f80ffc772b50f,0xd81df2e0adad577f,0xf01dfb5f5052b02b,0x3c3ca1f4b4b0b5f,0xaf2df003c3c04b4b,0x4b5e0fe0f2b4b4b0,0xfa1f40e0cdcdfb4b,0x6df02da1fa1f2ba1,0xdf5a1fa1ff01dfc0,0x2b0e0bd040e05f01,0xf54bf34ff01df2b0,0xb02baa1df005f01d,0xb2b51af8c00f5052,0xe41fbcbc0d0df0f2,0x7801e5becec1e6c1,0xf4774b08b8b28f37,0xa1f477338b8beb1d,0xfa1df47760f31c1c,0xf80ffc3772b01c1c,0xdad5f01df77fb380,0xdf08f4df671df00a,0x5035f35f2b088481,0x35f35fb5ff01df88,0x3c3ca1f44b4b00,0xf03c3c7f0df44b4b,0xfe0f2b04b4b491d,0xb0cdcdfb44b4b50e,0x6df32f2d4a1fa1f2,0xfa1ff01df250dfc0,0x7a1df05f01df54a1,0xdf2b32f2b48a1df0,0x544bf34ff01df250,0xf32f2b2b505f01df,0xc1e41fbcbc0d0df0,0xb012df7701e5b1e6,0x8b8bfb1df773c8b8,0x7760f1c1c14f77cb,0xf8c7701c1c0b1df,0x80f80ffc772b50f5,0x1fcb0cbadad577fb,0x2be81df00a1f7ba,0xb5f7f0dfb5f5052b,0xc3c0875df00b7f00,0xfb3c3c563f63f2b3,0x4cbcb087bdf7f0df,0x2f2dcbcb2ba1fa1f,0xdf5cbcb7f0df92f9,0xe0bd040e07cf7f0,0x4bf34f7f0df2b02b,0x2bea1df0057f0df5,0xb51af8c00f5052b0,0x1fbcbc0d0df0f2b2,0x1e5becec1e6c1e4,0x8b8b10fd91df778,0x4f8b8b0c1df4773c,0x74f1c1c14f477cb7,0x1c1c1b1df47760f,0xf80f80ffc32f772b,0xadad57f0df77fb74,0xdf088a1f4bbbbcb0,0x8850bbbb2b088581,0xdf006d6db5f7f0df,0x3c3c691df0b7f971,0x43c3c5063f63f2b0,0xb2b087bdf7f0dffb,0x40df92f92f2d4cbc,0xf0df54cbcb7f0df3,0xca1df0ba1df07cf7,0xdf340df2b32f2b4,0x57f0df544bf34f7f,0xd0df0f32f2b2b50,0xe5b1e6c1e41fbcbc,0x774b08b8b3077001,0x1c1b377cb38b8b30,0xa4fa4ffc0772b01c,0xfb350f50fbd07700,0xf01b01b0adad5377,0xc3f0e0a1fd42dfa1,0xdfb5f050502b02b0,0xcb04b4b1b0b5fb11,0x2b02b04b4b003c3c,0xb04b4b50af2df0e0,0xf2d01b1b2b0cdcdf,0xfdbd01b1b0005f05,0xdf1b1bb11df7affd,0xf02b2b509d9d5b11,0xbd00f050500d0df9,0x6c6c1e41fbcbc1af,0x77805b5becec5b5b,0xb8b30774b08b8b30,0x7001c1c1b377cb38,0xf307700a4fa4f307,0xadad5377fb380f80,0x880088a1f01b01b0,0x6df0e0880070f0e0,0xfb11dfb5f0885080,0x3ccb04b4b1b014cd,0xa07df0e04b4b003c,0x50e0fe0f004b4b00,0xb1b00cdcdfb04b4b,0xb1b0005f05f8cf01,0xdf7af30f30f32f01,0xd9d5b11df1b1bb11,0xcfdf8cff9f050509,0xcbdf32ff0f05050f,0x5b6c6c1e41fbcbc7,0x8b8b112df377803e,0xb3c1df0a1df774b0,0xc1b6a1df77cb38b8,0x4fa4ffc3772b01c1,0xadad5b11df77fb3a,0xfaa1df1b771df1b0,0x2df2b088ebf088a1,0xb5fb11df88502ba5,0xb4b1b014cdfb11df,0xebf03c3ccbea1df4,0x3df7c1df2b04b4b,0xcdfbb11df4b4b50a,0x5f2d8cf1b1b2b0cd,0x1b1bb11df7af05f0,0x2b2b509d9d5b11df,0x1fbcbc0d0df9f8cf,0x7f7c01e5b6c6c1e4,0x4b08b8b10f8ca7fa,0x60f8b8b38ca7fa7f,0x775df1b3a7fa7fcb,0x8ca7fa7f2b0775df,0xb60fac6dfac6dffc,0xdfadadf53a7fa7ff,0x1f8c10f10f1b0ada,0x81df8c8c028f28fa,0xf10f5010f10f2b0f,0x6fdfd6fdfb5f8c10,0x3c3ccb8c4b4b1b0d,0xaf2df0ebd4b4b00,0xe0fe0f2b04b4b8c,0x3bdcdcdfb8c4b4b5,0xb2b01b1bbdbdcbcb,0xdf30f30f2d8c1b1,0xec0df1b1bec0dfec,0x2bbd72f0bd09d9d5,0x5bdfb34ffbbd2bbd,0xdf0f8c2b2b505bd,0xc6c6c1e41fbcbc0d,0xb10f077801e5bbcb,0xc1df077af2df08b8,0xc1c1b477cb38b8b4,0xb050f50fbd077001,0x7fb380f80ffc0772,0xbb1b0adad5311df7,0xb2b0880088a1f0bb,0x6d6db5f08850bbb,0xfcb0af2dfaf2df1b,0xaf2df00875df875d,0x7dfa07df2b0af2df,0xb0af2dfaf2df50a0,0xb1b00a1bdfa1bdff,0x1b1b2b0cbcbbd01,0x1dfa40df30f30f2d,0xf0e09d9d541b1b31,0xdfb050502b02b00b,0xdf0f02b2b501afb,0xb6c6c1e41fbcbc0d,0x8b8b28f8c77803e5,0x38b8b6c1df4774b0,0xc1c7b4df477a73df,0x1c1cbdbd7760fbd1,0x380f80ffc8c772b0,0xf0adad5811df77fb,0x8a1f4a73df8ca73d,0x35f35f2b0888c08,0xf035f35fb5f8c885,0x3c3ca1f44b4ba73d,0xc03c3cbdbd4b4b00,0x50e0fe0f2b04b4b8,0xdf2b0cdcdfb44b4b,0xa87df2d4a73dfa73,0xf811df050dfa87df,0xa9bdf54a73dfa73d,0xbd4b1df0bd0a9bdf,0x4bf34fbdbd2bbd2b,0xf8c2b2b505bd5bd,0x6c1e41fbcbc0d0df,0x1e5b1e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_2 : List EntM := [([w1,w7,w2,w0,w5,w26,w4],8,2),([w1,w7,w2,w0,w5,0xffffcc00ffffcc00,w4],8,2),([w1,w7,w2,w0,w5,w45,w4],8,2),([w1,w7,w2,w0,w5,w20,w4],8,2),([w1,w7,w2,w0,w5,w21,w4],8,2),([w1,w7,w6,w0,w3,w5,w4],8,2),([w1,w7,w6,w0,w5,w4],8,2),([w1,w100,w2,w0,w3,w5,w4],8,2),([w1,w48,w2,w0,w3,w5,w4],8,2),([w1,w8,w2,w22,w0,w3,w4],8,2),([w1,w8,w2,w6,w0,w3,w5,w4],8,2),([w1,w8,w2,w6,w0,w3,w4],8,2),([w1,w8,w2,w29,w0,w3,w4],8,2),([w1,w8,w2,w0,w17,w3,w5,w4],8,2),([w1,w8,w2,w0,w17,w3,w4],8,2),([w1,w8,w2,w0,w57,w3,w4],8,2),([w1,w8,w2,w0,w10,w3,w5,w4],8,2),([w1,w8,w2,w0,w10,w3,w4],8,2),([w1,w8,w2,w0,w3,w32,w4],8,2),([w1,w8,w2,w0,w3,0xffccff00ffccff00,w4],8,2),([w1,w8,w2,w0,w3,w38,w4],8,2),([w1,w8,w2,w0,w3,w12,w4],8,2),([w1,w8,w2,w0,w3,w26,w4],8,2),([w1,w8,w2,w0,w3,w45,w4],8,2),([w1,w8,w2,w0,w3,w20,w4],8,2),([w1,w8,w2,w0,w3,w21,w4],8,2),([w1,w8,w6,w0,w3,w5,w4],8,2),([w1,w8,w6,w0,w3,w4],8,2),([w1,0xcccc8888cccc8888,w2,w0,w3,w5,w4],8,2),([w1,w82,w2,w0,w3,w5,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_2 (decHints cap_H 4466 [0x7df310f380f80f80,0x32f3380f80f4b0c4,0xb380f80fcb60fc4f,0xfcbf060f064f64f1,0xeedf5380f80ffb60,0x1f3bbbb1b02eedf2,0xbbbbfc0883088a,0xb5f38850bbbb3388,0xcb32f4b4b1b06d6d,0xe0ffc04b4b303c3c,0xe0f32f34b4b00e0f,0xcdfb32f4b4b50e0f,0x30fe6f31b1bfc0cd,0xb1b32f3cbcb3330f,0xf1b1b0e0df530df1,0x3fcfc509d9d50e0d,0xb34ffb39cf9cff0f,0x1e41fbcbc532f53f,0x5b5bbcbc5b5b6c6c,0x4b08b8b10f077bb0,0x1b377cb38b8b3077,0xf80ffc0772b01c1c,0x7fb38b8b30770080,0xf0bbbb1b0adad537,0x806df0e035f35fa1,0xb06d6db5f0bbbb50,0x4b003c3ccb04b4b1,0xb4b00e0fe0f2b04b,0x4b4b50e0fe0f004,0x2d01b1b2b0cdcdfb,0x32f01b1b0030f30f,0x1bc21df99fa1fa1f,0x2b509d9d5c21df1b,0xf050500d0df0f02b,0xe41fbcbcb5f32fb5,0xb41f41f5b5b6c6c1,0x8b8b10f077805b5,0x38b8bc40df077e0f,0x772b01c1c1b477cb,0x2f0770080f80ffc0,0x5c40df77fb38b8b3,0x8a1f0bbbb1b0adad,0x8850bbbb2b088008,0xfe0f1b06d6db5f0,0xfbf0e063f63fcb0e,0x22fdffb0e0fe0f50,0xf2d01b1b2b022fdf,0xb32f01b1b0030f30,0x41b1bd21df99fcbc,0xdf0f02b2b509d9d5,0xcfb32ffb050500d0,0x3e5b6c6c1e41fbcb,0x74b08b8b10f37780,0x792f38b8bc40df47,0xf3772d01c1c30f47,0xf47760f380f80fe6,0xc40df77fb31c1c32,0x2f4bbbb30f0adad5,0xbbbb2d08832f0883,0x8832f4191df32f00,0xf06d6db5f32f8850,0xf03c3c92f44b4b30,0xe0fe0f2d04b4b32,0xb503c3c32f44b4b0,0x1a1df0cdcdfb44b4,0xf30ff21df99f9af0,0x502afdf2afdf5430,0xacfacff0f32f2d2d,0x2f544bf34f32f32f,0xb6c6c1e41fbcbc53,0x77bb05b5b6c6c5b5,0xb30774b08b8b10f0,0x1c1c1b377cb38b8,0x70080f80ffc0772b,0x377fb350f50fbd07,0xa1f0bbbb1b0adad5,0xb0806df0e035f35f,0xdb5f0bbbb50bbbb2,0xc3ccb04b4b1b06d6,0xe0fe0f2b04b4b003,0x50e0fe0f004b4b00,0x1b2b0cdcdfb04b4b,0xb1b0030f30f2d01b,0x1dff11dffdfdbd01,0x9d9d5f11df1b1bf1,0x500d0df0f02b2b50,0xfbcbc1afbd00f050,0xecec5b5b6c6c1e41,0x8bac3e5f07c05b5b,0x1b38b2df3cb60f8b,0x8c371df060f08b8b,0x3fc38b8b2b08b8b3,0xaf538b8bfb60f15f,0xf1fa1f3acac1b052,0xac2b0091df330f1f,0xf85fb5f3acac50ac,0xdf4b4ba2f7b1df85,0xc4b4b303c3c1b1c1,0xb30af2dfbd5c1df8,0xf29fe0fe0f2b34b4,0x30cdcd52af4b4b2a,0xfdfd6c1df8c1b1b,0xf30f30f2d31b1b2b,0xd9d52af1b1b2af29,0x2b32b03c1df3309,0x1af2af00f8c529f5,0xbc0d0df0f32b2b50,0xbecec6c6c1e41fbc,0xf5df361df860f1e5,0xcb60f8b8bdc6df37,0xbdb1df8b2df961df,0xc38b8b2b60f8b8b1,0x8b8bfb60f15fc4ff,0xdc6df1b352af52af,0x388a1feb1dfdc6df,0xfdc6df2b388881df,0xb5f2af88529fdc6d,0xf8b1dfdeedfdeedf,0xc3c1b2c1df4b4ba2,0xc40df4b4bbb1df33,0x4b2af29fe0fe0f2b,0xb1b2b3cdcd52af4b,0x9f30f30f2dc40df1,0x9d9d52af1b1b2af2,0xdf0f2af2b2b529f,0xb6c6c1e41fbcbc0d,0xb08b8b30777c01e5,0x77cb60f8b8b30774,0xf10f077001c1c1b3,0x80ffc0772b050f50,0xadad5377fb60f80f,0x14f7b14f01b01b0,0xe010f7c10f04bf0e,0xf050502b02b0c3f0,0xb093cdf1d0df93cd,0x4b003c3ccb04b4b1,0x4b00af2df010f04b,0xb4b50e0fe0f2b04b,0x1b1b10f0cdcdfb04,0x1b1b2b0fdfd28f0,0xdf1d0df30f30f2d,0x9d9d51d0df1b1b1d,0xf10f2b08c1df0e0,0xfdf00f010f10f501,0xf02b2b50d6fdfd6,0xed921efbcbc0d0df,0x7c01e5becec6c6c1,0x74b08b8b312df077,0x2f74f8b8b9c1df07,0x77801c1c1b7b77a,0xc0772b050f50f28f,0xdf77fb74f80f80ff,0x7b1b01b0adad5251,0x804bf0e0a1f7ba1f,0x502b02b0c3f0e080,0xb1b0fb251dffb050,0xb00b7f7ba1f7b4b4,0xb4b00af2df0804b4,0x4b4b50e0fe0f2b04,0x87b1b1b00cdcdfb0,0xf2d7b1b1b2b0fdfd,0xb251df180df30f30,0xb088009d9d57b1b1,0xf00f0885035f35f2,0xdf0f02b2b5035f35,0x6c6c1e41fbcbc0d0,0x15f011f01e5becec,0x562df42f334b04b0,0x262df1b3cb3cb11f,0x7df8c10f8c80801b,0x30df53fb3fb11fc4,0xe6f92f3fcfc1b05a,0x50fcfcbb08380e6f,0x9cf9cfb9f3fcfc,0xb1b03af33af34b4b,0x303c3ccb0d1df4b4,0x4b4b50eded804b4b,0xb3cb3cdcdfba30df,0xc80801b9d1df1b3c,0x3fb19ffb3bb8cbb8,0x8c1b1bbb05a30df5,0xb1ba30df8bffdfd8,0xc88509d9d5a30df1,0x1e5bbcbc6d6d00f8,0x5b5becec6c6cbcbc,0xf00a62df038b8b7c,0x8088b8b1bcb3cbe5,0x2f038b8b08b8b10f,0xb01b53af58b8bfb3,0xbb0bb80892f492f1,0xb01bb9f3afb9f505,0x808300cb5e1dfcb1,0xf3affb505ce1df00,0xba2fac1dfa2f9bbd,0xf040e08080e01b61,0x53af5abf19f3af70,0x1b1b0fdfd81b1bbb,0xd51b1b3af30f30f4,0xf885bbbb08809d9,0xdf32ff0f5056d6d0,0xc6c6c3e5bbcbc7cb,0xc38b8b2b01e5bece,0xfe5f011f015f42ff,0x8b1b4cba61dfcb11,0xf8b8b10f8c80808b,0x53af53af8b8bfb11,0x2d2d92f42b2b1b0,0x502b2bbb08a81df8,0xb00d0db9f3af2b2b,0x6e1dfcb41ba71df1,0x80791df3291df0cb,0xffb45d8f5089e1df,0xbc1dfa2f49bbdf3a,0xdf01bbd1df1b4a2f,0x8f88c84fc1df0ec1,0x53af54abf19f3afd,0xd8ffdfd841b1bbb0,0x8509d9d541b1b3af,0x5bbcbc6d6d00f8c8,0xb05b5becec6c6c3e,0x774b015f0fc0772,0x2fb2f3077008b8b3,0xbb01c1c1b377cb3b,0x7fb350f50f10f077,0xd002b2b00adad537,0x2d92f02b2b1b02d2,0xb2bbb0b81df0e02d,0xd0db9f02b2b502,0x1b0fe1df0e04b4b0,0xb4b003c3ccb04b4b,0xb04b4b50ededbb04,0x1df00f05050cdcdf,0x73df01d1df000f24,0xf1b1b241df141dfa,0xbbbb509d9d5241d,0xf1e5bbcbc6d6d00f,0x331c1c7c5b5b3e73,0x8b8b31c1c4bb62df,0xf10f1c1c8daf311f,0x64f31c1c11fb2fb2,0xf0b0df51c1cfb64f,0x7b947df1b31b77bd,0x8387b7b3030947df,0xb0dfb9f535bb3bb,0x3c3c14f4b4b1bb9f,0x84b4b33c3c64b4b0,0x4b4b5fbfd1f4eded,0xdfd81b1bbbcdcdfb,0xdf30f30f41b1b3f,0xbadf0b0df51b1b0b,0xf400388c8bb0bb7,0x5abf19f0b0df70f7,0x85bbbb388350b0df,0xdff0f5356d6d00f8,0x1e5bbcbc7cbdf0b0,0xb11f1e5becec1e6c,0xffc262dffc31c1c2,0x8b3e1df41c1c4b11,0xdafb61df11f11f8b,0xfb2f10f31c1c811f,0xb0df1c1cfb11fb2,0x2b1b377bdf0b0df5,0x2b032d2d947df42b,0xdf83fcfc9d1df42b,0xb2b532b2bbb38c81,0x1b40d0db9f0b0df2,0x4b043c3c14f44b4b,0x1df33c3cbd1df44b,0x20dfeded844b4b39,0xbb3cdcdfb44b4b54,0xf420dffdfd841b1b,0xf0b0df541b1b0b0d,0xf88c84bb0bb37bad,0x4abf19f0b0df420d,0xb0df885350b0df5,0xc1e5bbcbc6d6d00f,0x772d05b5becec1e6,0x74b007edfc3fe6f3,0x792f38b8b4e1df47,0x711f31c1c947df47,0xc77801c1c9d1df47,0xf77fb350f50f10f8,0xdfc3f00adad5731d,0x2d2dbb08c3f80c06,0xfacfb9fc3f2d2d50,0x3c3c92f44b4b00ac,0x3c3cef0df44b4b00,0xeded804b4b591df0,0xbb0cdcdfb44b4b50,0xe50df88c8492f92f,0x1df5492f92f731df,0x45d1df04d1df0573,0x9f731dfe50df88c8,0x88505731df54abf1,0xe5bbcbc6d6d00f8c,0x7705b5becec1e6c1,0xf773cc62df0912df,0xc14f77cb8b8b5e1d,0x7781c1c67711f1c1,0xf32f77050f50f10f,0xcbadad577fb80f80,0xbb80892f7b92fcb0,0x9fef0dfb9f505bb0,0x5df083c3c0b7f00b,0xfb3c3c5877df0087,0xcbcbbb87bdfef0df,0x92f4cbcb0a1fa1f8,0xdf5cbcbef0df92f,0x40e08080e07cfef,0xf5abf19fef0df70f,0x885bbbb08805ef0d,0x32ff0f5056d6d00f,0xe6c1e5bbcbc7cbdf,0xdf772b01e5becec1,0x773c015f40ffc0d1,0x7cb74f8b8b6e1df4,0x711f74f1c1c14f47,0xc77801c1cbd1df47,0x7fb74f50f50f10f8,0x2bcb0adad5ef0df7,0x81df802d2d92f42b,0xf2b2b502b2bbb08e,0x1df000d0db9fef0d,0x3c3c691df0b7fb7,0xc3c50875df0f1df8,0xb087bdfef0dffb43,0xdfa1fa1f84cbcbb,0xdf54cbcbef0df54,0xd1df06d1df07cfef,0xef0df540df88c847,0x505ef0df54abf19f,0xbbcbc6d6d00f8c88,0x5b5becec1e6c1e5,0x5f8cfc8c50f50f2b,0xb8b38c50f50f4b01,0xf1b350f50fcb11f8,0x11fa7f011f0b2fb2,0xfadcdf5350f50ffb,0x92f8c2b2b1b0adcd,0xf0f81df8c8c02d2d,0xc8cc3f8c002b2b10,0xb9f8c2b2b502b2b8,0xccb8c4b4b1b00d0d,0xed10f04b4b8c03c3,0xeded8c8c4b4b00ed,0xf0cdcdfb8c4b4b50,0xcfdfd28f8c1b1b10,0xdf1b1b8c8ccbcb38,0xd0df1b1b3d0df3d0,0x8c10f10f509d9d53,0xb8cd6fdfd6fdf00f,0xbcbc58c58cfb19ff,0x5b5b1eec6c6c1e5b,0x74b015f0fc0772b0,0xc1b377cb38b8b307,0xf50f10f077bb01c1,0x350f50f8c0770050,0xb2b1b0adad5377fb,0x6df0e02d2d92f02,0xd0db9f02b2b508,0xb003c3ccb04b4b1b,0x4b4b00ededbb04b4,0xdfb04b4b50eded00,0xfd35f01b1bbb0cdc,0xffdfd8c01b1b00fd,0xf31df1b1bf31df99,0xd00f0bbbb509d9d5,0xf8c00f050506d6,0x1eec6c6c1e5bbcbc,0x15f0fc0772b05b5b,0x38b8b9e1df077ed0,0x77801c1c1b477cb,0x8c0770050f50f10f,0x131df77fb350f50f,0x92f02b2b1b0adad5,0x2b2bbb080802d2d,0x1b00d0db9f02b2b5,0xe0cb0f1dfcb0eded,0xffb0eded50af2df0,0x1b1bbb0a1ddfa1dd,0xb8c01b1b00fdfd80,0xb1b131df650dfcbc,0xd00f088509d9d541,0xbcfb8cfb050506d6,0x5b1eec6c6c1e5bbc,0x15f8cfc8c772b05b,0x38b8bbe1df4774b0,0x77801c1cfd477bbf,0x11f8c50f50f28f8c,0xdf77fb31c1c8c477,0x42b2bfd0adad5341,0xb35f088c802d2d8c,0xb2b8c4c3f8c002b2,0xd0db9f8c2b2b502,0x3c3ca1f44b4bfd0,0x4b00eded804b4b8c,0x44b4b503c3c8c44b,0x3df01d1df0cdcdfb,0xfdfd341df260dfa7,0x8850a9ddfa9ddf54,0xf8c8c35f35f00f8c,0x5bbcbc58c54abf19,0xc05b5b1eec6c6c1e,0xb015f3fc3cbfcbf7,0x62df32f33cbfcbf4,0xf1b3cbfcbfcb11f6,0xbfcbf80777df777d,0xac4dfac4df10f8cc,0xadf53cbfcbffb11f,0xf3fcfc1b02eadf2e,0xcbb08380e6fe6f92,0x9cfb9f3fcfc50fcf,0xccb32f4b4b1b09cf,0xeded804b4b303c3,0xb50fbf0e70f4b4b0,0xbbb0cdcdfb32f4b4,0xcb370ffdfd88c1b1,0x30df1b1b70f70fcb,0x51e0df1b1b1e0df6,0xbb70f70f88009d9d,0xf6d6d00f8c8850bb,0x70f570ffb19ffb70,0xeec6c6c1e5bbcbc5,0x5f0fc0772b05b5b1,0xb8bce1df077fbf01,0x1c1c1b477cbd1f8,0x70050f50f10f0778,0x77fbd1f8b8b70f07,0xb2b1b0adad5831df,0xbb080802d2d92f02,0xdb9f02b2b502b2b,0xdfcb0fbffbf1b00d,0xfbffbf00877df877,0xbf50a05dfa05df80,0x2bdf22bdffb0fbff,0xfdfd801b1bbb02,0x50dfcbcb70f01b1b,0x9d9d541b1b831df9,0x88508800cd1df0e0,0xffb050506d6d00f0,0xc1e5bbcbc7cbdf70,0x772d01e5becec6c6,0x74b007edf32fe6f3,0xafd1f8b8bee1df47,0x7801c1c7b6df4779,0xf70f50f50f10f8c7,0x1f1c1c70f70f7711,0xadad5931df77fbd,0xd2d92f49af32f9af,0x502d2dbb0832f802,0xacfacfb9f32f2d2d,0x3c3c92f44b4b9af0,0xeded804b4b32f0,0x503c3c70f70f4b4b,0xafbb0cdcdfb44b4b,0xa85dfa85df849af9,0x9af9af931dfd50df,0xf002abdf2abdf54,0x508870f70fdd1df7,0xf70f6d6d00f8c88,0xc570f570fabf19f7,0xcecec6c6c1e5bbcb,0xfc0772b05b5b6c6,0x1f8b8b30774b015f,0x7bb01c1c1b377cbd,0x770050f50f10f07,0x77fbd1f50f50f70f,0x2f02b2b1b0adad53,0xbb0806df0e02d2d9,0xdb9f02b2b502b2b,0x3c3ccb04b4b1b00d,0xb00ededbb04b4b00,0x4b4b50eded004b4,0x5f01b1bbb0cdcdfb,0xd70f01b1b00fdfd3,0xf1b1bc31df99ffdf,0xbbbb509d9d5c31d,0xf00f050506d6d00f,0xc1e5bbcbc7cbdf70,0x5f7c05b5b1eec6c6,0xcb11fe7f3ac3e5fe,0xe5fe5f1b38b2df3,0xfe5f10f8c7f5df08,0x3d1fe5fe5f11f0e5,0xe5ffb11f662dffcf,0xacac1b053af53e5f,0xb08380f1ff1f92f3,0xfb9f3acac50acacb,0xb4ba2fed1df85f85,0x4b303c3c1b7e1df4,0xf4b4b30eded88c4b,0xafd8ffbf70f83fd1,0xbb0cdcd53af4b4b3,0xb1b30fdfd88c1b1b,0xf30f30fee1dfd1f1,0xd9d53af1b1b3afd8,0xc8850bbbb3088309,0xfd1f53506d6d00f8,0xefbcbc7cbdf3aff0,0xefecec6c6c1e9721,0x5fe5f2b11f1e9721,0xc4df562dfdc4df3e,0x8b2dfc61dfcb11fc,0x11fe5fe5f1b3e1df,0xf10f37f5df471df8,0xe5fe5ffb11fe5fe5,0xdc4df1b353af53af,0xd2d92f4e1dfdc4df,0xc4dfbb38091df832,0x4dfdc4df53dc4dfd,0xcdfdecdfb9f3afdc,0x8e1df4b4ba2f0bde,0x4b4b1e1df33c3c1b,0x4b3afd8feded818f,0xb1bbb3cdcd53af4b,0xafd8ffdfd8be1df1,0x8539d9d53af1b1b3,0xfbcbc6d6d00f3af8,0xfecec6c6c1e9721e,0x777c09721ef9721e,0x30774b0a30df030,0xc1c1b377cb11fe5f,0x50f50f10f077801,0xb11f80f80ffc0770,0x1b01b0adad5377f,0xbb0808014f7b14f,0xfc7cfc0abf0e0bb,0xdf2e0df93cdf0505,0xc3ccb04b4b1b093c,0xb00eded804b4b003,0x4b4b50fbf0fc04b4,0x801b1bbb0cdcdfb0,0xfe6f01b1bfc0fdfd,0xb2e0df2e0df30f30,0x8009d9d52e0df1b1,0xf08850bbbbfc08,0xcff0f0fcfc506d6d,0x1ed921efbcbc9cf9,0x77c01e5becec6c6c,0x774b08b8bb12df07,0xa2fd1f8b8b1f1df0,0xf077801c1c1b7b77,0x6f0772d050f50f10,0xdf77fbd1f80f80fe,0x7b1b01b0adad5a51,0x191df0e092f7b92f,0x2d02d0abf0e08080,0xb0fba51dffb05050,0xb7f7b92f7b4b4b1,0xb4b00eded804b4b0,0xb04b4b50fbf02d04,0xd87b1b1bbb0cdcdf,0x30f2d7b1b1b00fdf,0xb1ba51df780df30f,0xb2d088009d9d57b1,0x6d6d00f08850bbb,0xcacfacff0f02d2d5,0x1e5b5e22fbcb]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_3 : List EntM := [([w1,0xcccccc00cccccc00,w2,w0,w3,w5,w4],8,2),([w1,w2,w13,w6,w0,w3,w5,w4],8,2),([w1,w2,w13,w0,w3,w5,w4],8,2),([w1,w2,w56,w0,w3,w5,w4],8,2),([w1,w2,w40,w0,w3,w5,w4],8,2),([w1,w2,w24,w6,w0,w3,w5,w4],8,2),([w1,w2,w24,w6,w0,w5,w4],8,2),([w1,w2,w24,w0,w3,w5,w4],8,2),([w1,w2,w24,w0,w5,w4],8,2),([w1,w2,w46,w0,w3,w5,w4],8,2),([w1,w2,w83,w0,w3,w5,w4],8,2),([w1,w2,w27,w6,w0,w3,w5,w4],8,2),([w1,w2,w27,w6,w0,w3,w4],8,2),([w1,w2,w27,w0,w3,w4],8,2),([w1,w2,w22,w0,w3,w5,w4],8,2),([w1,w2,w101,w0,w3,w5,w4],8,2),([w1,w2,w6,w29,w0,w3,w5,w4],8,2),([w1,w2,w6,w37,w0,w3,w5,w4],8,2),([w1,w2,w6,w0,w17,w3,w5,w4],8,2),([w1,w2,w6,w0,w10,w3,w5,w4],8,2),([w1,w2,w6,w0,w16,w3,w5,w4],8,2),([w1,w2,w6,w0,w9,w3,w5,w4],8,2),([w1,w2,w6,w0,w9,w3,w4],8,2),([w1,w2,w6,w0,w3,w32,w5,w4],8,2),([w1,w2,w6,w0,w3,w38,w5,w4],8,2),([w1,w2,w6,w0,w3,w69,w5,w4],8,2),([w1,w2,w6,w0,w3,w12,w5,w4],8,2),([w1,w2,w6,w0,w3,w5,w26,w4],8,2),([w1,w2,w6,w0,w3,w5,w45,w4],8,2),([w1,w2,w6,w0,w3,w5,w84,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_3 (decHints cap_H 4553 [0x774b08b8b30777c0,0x1b377cbd1f8b8b30,0x50f10f077bb01c1c,0xf80ffc0772b050f,0xb0adad5377fbd1f8,0xe0a1f7ba1f01b01,0xabf0e0bb0bb04bf,0x1dfb5f050502b02b,0xccb04b4b1b0b5f16,0x2df0bb04b4b003c3,0xfbf02b04b4b00af,0xbbb0cdcdfb04b4b5,0x1b2b0fdfd35f01b1,0xdf99f30f30f2d01b,0xd9d5161df1b1b161,0xbbbb2b0806df0e09,0x506d6d00f0bbbb50,0xbcbc0d0df0f02b2b,0xe5becec6c6c1e41f,0x47c47ce5f4520df1,0x8b8b4a2f4a2f8b8b,0x8b2b8b8b10f874f8,0x8bfb15f762dffc8b,0x7cacac05560df58b,0x1f4acaca2ff1ff1f,0x88b1df7b1df4f1ff,0xac2b0bed1df4acac,0xb85f85ffbacac5ac,0xd42d2b02b848bb0b,0x1df445456af6af42,0xf484833f2f1df4bf,0xf42b42b5f1df4f1d,0xfa2fbb545560dfd2,0x2fa2f2bbbfbbf8a2,0x2f4287df287df2da,0x886f1df9d9d5a2fa,0x6d6d00f885bbbb2b,0xbcbc0d0df0f2b2b5,0xdf1e5b5e22f5b5b,0xd2f8b8bac4774b52,0x2f8b8b720df4777c,0x8b8b9f1df477a2fd,0xf10ff5f778520df,0xd2f772b520df50f5,0xf77fbd2f80f80ffc,0x44b4b04adad5560d,0x4b4ba2f4f1ff1f7c,0x91dff1ff1faf1df4,0xeded844b4b991df8,0xb44b4bbc1dfac1df,0x44b4b5d2fe0fe0f2,0x84bb0bbd2fcdcdfb,0xf2d42b02bd2f8bd,0xaf34f560dfd2f2d7,0x2fbbd2f5560df540,0xbd2fbbfbbf84a2fa,0xf287df2d4a2fa2f2,0xfa2f560dfd2f287d,0x1df7f1df9d9d54a2,0xd2fbbbb2bd2f888f,0xd2f6d6d00ff5f885,0xc0d0df0fd2f2b2b5,0x1e5b3e22f5b5bbcb,0xdf8b8bac44b04b0,0x1b4dafd61dfa2f52,0xb8b10f8c80808b8b,0x32ffc32f8b8b2b08,0xdf8b8bfb520dffc,0x44b4b005720df572,0x4f44b4b1b0acac7c,0xb4ba91df0f1ff1f1,0xb4bcc1df0eded804,0x4b4b50e0fe0f2b04,0x560dfa2f4cdcdfb4,0xbb0bb01b7c1b4a2f,0xffc42b02b08bd84,0x34f720df720dffc7,0x1bbb05720df540af,0x41b1b2b0fdfd841b,0xdf720df30f30f2d,0x1df09d9d541b1b72,0xc8850bbbb2b088cf,0xdf2b2b506d6d00f8,0x5bbcbc0d0df0f720,0x5becec6c6cbcbc5b,0xb8bf1f7c777c7c1e,0xc8b8b7c7c777c7c8,0x7c8b8b14f7c77cb7,0x7c50f50f10f7c778,0x7c80f80ffc7c772b,0xfa2f4adad57c77fb,0xf1ff1fcb4b7fd71d,0x1f849b1df3b91df3,0xb439f3dc1df3f1ff,0xdf5d80dff1ff1f2,0xa2f4f1ff1ffb45d8,0x3cb7bcb4a2f560df,0x8bd84ef1df0df1df,0x70f2b4c3f0ff1df3,0xf34f490dfd80df2b,0xbcbbb35490df540a,0xcbcb2b3a1fa1f84c,0xdfd80df92f92f2d4,0xdf39d9d54cbcb490,0x53bbbb2bd1f88002,0x536d6d00f490df88,0xbc0d0df0fd1f2b2b,0x5becec6c6c1e5bbc,0xb8b37c07ce5f001e,0x30e08b8b1bcb3cb8,0x15f0fc8b8b2b8b8b,0x7c30055bf58b8bfb,0xff1fcbacac1bacac,0xc2b300acac0300f1,0x85f85ffbacac5aca,0x2df00fd4fd1b01b,0xf5bf00f5052b02b3,0xf1ba2f2f1dfa2f00,0xe0e02df041bb02d,0xf55bfecf5bf2b02b,0xb2bfdfd41b1b055b,0x1b5bf30f30f2d1b1,0x2b702df009d9d51b,0xf00f5bf00f5052b0,0xcbc0d0df0f2b2b00,0xcec6c6c1eec5b5bb,0x80e5f060f01e5be,0xdfcb60f8b8b10f38,0xb2b08b8b1b4cbe61,0xb60f15f32ffc38b8,0xaf055bf55bf8b8bf,0xac1b0acac802af32,0xc1df0f1ff1fcb4ac,0x50acac2b01e1df3e,0x1b085f85ffb4acac,0x8102df088fd4bbbb,0xf5bf8850bbbb2b08,0xa2f33fa2f46d6d00,0x502df01bc02df1b4,0xcf2b32f2b4602df0,0x55bf545bfecf5bfe,0x30f30f2d41b1b2b0,0x9d9d541b1b5bfecf,0xd0df0f32f2b2b50,0x6c6c1eec5b5bbcbc,0x8b8bac0774b01e5b,0xcb60f8b8b30777c0,0xb3077001c1c1b377,0xf80ffc0772b08b8,0xadad5377fb60f8,0x4b1b0acac7c04b4b,0x4b4b003c3ccb04b,0xf2b04b4b00acac0,0xdcdfb04b4b50e0fe,0xe0fd7bfd01b01b0c,0xf050502b02b0c3f0,0xf01b1b0000f5bf00,0x1b1b2b0fdfdf02d,0x1b5bfecf30f30f2d,0x2df0e09d9d55bf1b,0xf050502b02b0d0,0xf0f02b2b5000f5bf,0xecec5b5bbcbc0d0d,0x74b01e5becec6c6c,0xf377808b8bac5bf7,0x2df77cb60f8b8b10,0xfc3772b01c1c1b80,0x5bf77fb60f80f80f,0xc804b4b4bf0adad5,0xb902df4b4b1b0aca,0x4b4bfc1df03c3cc,0xbf4b4b50e0fe0f2b,0xdfbbbb1b0cdcdfb5,0x88202df088fda02,0xf5bf8850bbbb2b,0x2d32f1b1b2b06d6d,0x1b1b5bfecf30f30f,0x2f2b2b509d9d55bf,0x5b5bbcbc0d0df0f3,0x4b01e5b6c6cecec,0xb3cb60f8b8bac34b,0x5df060f08b8b1b3c,0x8b2b08b8b10f8c9f,0x8bfb60f15f3fc38b,0x4b4b005c01df538b,0xdf4b4b1b0acac7c3,0x4b4b303c3ccb012,0x2b04b4b30acac10f,0x1df4b4b50e0fe0f,0x1b3cb3cb3cdcdfbc,0xc10f8c5bf0301b7b,0x70f2b3c3f03010f7,0x1df53fb34ffb32b,0xd28f8c1b1b10f05c,0x30f2d31b1b2b0fdf,0xb1bc01df5f0df30f,0xdf3309d9d5c01df1,0xf5010f10f2b0112,0xdfd6fdf00f8c10f1,0xd0df0f32b2b50d6f,0xc6cbcbc5b5bbcbc0,0xc777c7c1e5becec6,0xc7c777c7c8b8bac7,0xc1b7c77cb7c8b8b7,0xb8b10f7c7787c1c1,0xf80ffc7c772b7c8,0xb0adad57c77fb7c8,0xe0f1ff1fcb0acac1,0xf0e0acac80ab1df0,0xacac50acac2b0f6,0xb01b01b085f85ffb,0x80805bf0e0cb7bc,0x50502b02b0c3f0e,0x1b1bbb0fb0c0dffb,0x2d01b1b2b0fdfd80,0xc0dfdb0df30f30f,0xb088009d9d541b1b,0xd6d00f08850bbbb2,0xc0d0df0f02b2b506,0xbecec6c6c1e5bbcb,0x38b8b7ce5f001e5,0x8b8b1bcb3cba62df,0x38b8b08b8b10f808,0xdf58b8bfb962df0,0xac1bacac7c300597,0xac8300f1ff1fcbac,0xbacac5acac0300ac,0x430f1b01b85f85ff,0xf505bb0bb80830f,0xf1dfa2ff0f970dff,0xe01b612df1ba2f4,0xf970df812df04808,0x5970df5970dfd10d,0x1b1b0fdfd81b1bbb,0x1b1b970df30f30f4,0x885bbbb08809d9d5,0xdff0f5056d6d00f,0xc6c3e5bbcbcf0f97,0x5f011f01e5becec6,0x5fd0ffc38b8b2b0e,0x1b4cbf61dfcb11f1,0xb8b10f8c80808b8b,0x5970df8b8bfb11f8,0xb03af33af05970df,0xfcb4acac1b0acac2,0xb1df3e91df0f1ff1,0xfb4acac50acac80b,0xf42b2b1b085f85f,0xbb08302df802d2d3,0xf970df2b2b502b2b,0xf5f1dfa2f40d0df0,0x2df01b712df1b4a2,0xdf88c84602df050,0x70dfd10df970dfd1,0x1b1bbb05970df549,0x970dfd10dffdfd84,0x8c88509d9d541b1b,0xc3e5bbcbc6d6d00f,0x774b05b5becec6c6,0x772b08b8bac970df,0x77cb11f15fc3ffc3,0xc77801c1c1b412df,0x7fb11f50f50f10f8,0xbabf0adad5970df7,0xb4b1b0acac2b04b4,0x1df03c3ccb512df4,0x4b50eded804b4bf9,0x1b0cdcdfb970df4b,0x802d2d30fc3f2b2b,0xb2b502b2bbb08c3f,0x1bbb00d0df0fc3f2,0xdfd10dffdfd88c1b,0xd9d5970df1b1b970,0xbc6d6d00f8c88509,0x5becec6c6c1e5bbc,0xa62dfac34b04b05b,0xdf1b3cb3cb11fe7f,0x8c10f8c80801bb62,0xd1f15f011f0c47df,0xfb3fb11f15ffcffc,0xc34b4b005a30df53,0x12df4b4b1b0acac7,0xd804b4b303c3ccb9,0xacacfc04b4b30ede,0xdcdfba30df4b4b50,0x801b7b1b3cb3cb3c,0xc3f030bbbdbb8c80,0xb34ffb3fc7cfcd1f,0x1b1bbb05a30df53f,0x1f1b1bfc0fdfd88c,0xdf8bf30f30fe6fd,0x9d9d5a30df1b1ba3,0xc8850bbbbfc08830,0x1ffcfc506d6d00f8,0x5bbcbc9cf9cff0fd,0x5becec6c6cbcbc5b,0x8b8bac7c777c7c1e,0x7c8b8b7c7c777c7c,0x787c1c1c1b7c77cb,0x2b7c50f50f10f7c7,0x77fb7ccbf0fc7c77,0xb0acac1b0adad57c,0xcb1df0e0f1ff1fc,0xac2b0c3f0e0acac8,0x5f85ffb0acac50ac,0xe0cb7bcb01b01b08,0xc3f0e08080402df0,0xdffb050502b02b0,0xdfd801b1bbb0fbbd,0xf30f2d01b1b2b0f,0x41b1bbd0df9d0df3,0xbbbb2b088009d9d5,0x2b506d6d00f08850,0x5bbcbc0d0df0f02b,0x1e5becec6c6c1e,0x3cb8b8b37c07ce5f,0x10fbb0bb8b8b1bcb,0x15f0fc8b8b2b8b8b,0xac05d70df58b8bfb,0xbacac1bf1ff1f0ac,0xacacbb300f1ff1fc,0xfbacac5acac2b300,0x552df040e085f85f,0x1b7b1ba2fd2fa2f,0xf2b02b0e0bb0bb0e,0xdf5d70dfd2fd70d,0x5052d02d2b02b5d7,0x3df0400fd70df00f,0x30f30f2d1b1b2ba7,0x9d9d51b1bd70df,0xbbbb5bbbb2bc12df,0xdf0f2b2b56d6d00f,0x3e73f1e5bbcbc0d0,0x38b8b7ce5f001e5b,0xb8b1bcb3cbf62df0,0xb8b2b8b8b10f8088,0xdf58b8bfb15f0fc8,0xf1ff1f0acac05480,0xf1ff1fcbacac1b,0x5acac2b300acac83,0x40e085f85ffbacac,0xba2fd2fa2f652df0,0x2b0e08080e01b7b1,0x480dfd2f480df2b0,0x5f035f8085480df5,0xbf0f480dff0f5053,0xf9af04fdfd81b1bb,0x8809d9d51b1b480d,0x6d6d00f885bbbb2b,0xbcbc0d0df0f2b2b5,0x1e5becec6c6c3e5b,0xc8daf7c7ce5f7c7c,0xc8b8b2b8b8b10f87,0xf58b8bfbfc072dff,0x1f14facac1b5220d,0xacac4081df40f1ff,0xdf34acac8db1df34,0xfbacac5acac2b3e1,0xb1b9f1df4485f85f,0x47b7b4720df441b7,0x412df34848802df3,0x220df220df42b42b,0x2bfdfd81b1bbb545,0xb1b430f30f2d1b1b,0x848bb0bb7badf451,0xaf6af4fc4fc2b02b,0xbbb2b88d12df5456,0x2b2b56d6d00f885b,0xc1e5bbcbc0d0df0f,0x110df1e5becec1e6,0x8b8b14fcb4cbe5f0,0x10f8088b8b47c47c,0xf32ffc8b8b2b8b8b,0x5040df58b8bfb15,0x80c1dffb1df4b7f4,0xe1df5e1df4f1ff1f,0x5040df5f1ff1f2b6,0xbaf1df44f1ff1ffb,0x47b7b47c47ccb7bc,0x512df04848902df0,0x10df010df42b42b,0xa1fa1f8cbcbbb545,0xb492f92f2dcbcb2b,0x8e12df047cf45cbc,0xf42b42bf12df0484,0xbb2b88ab5456af6a,0xb2b56d6d00f885bb,0x1e5bbcbc0d0df0f2,0x10df1e5becec1e6c,0x8b8b1bcb4cbe5f41,0x8b2b8b8b10f874f8,0x8bfb15f172dffc8b,0xbacac1b5c60df58b,0x1df1c1df4f1ff1fc,0x1df7e1df4acac82c,0xffbacac5acac2b8e,0x2df4bf1df4485f85,0x612df4848c02dfb0,0xd40df42b42b712df,0xd81b1bbb545c60df,0xf30f2d1b1b2bfdf,0xf047badf451b1b43,0xb42bd7f04848122d,0x322df5456af6af42,0x6d00f885bbbb2b88,0xbc0d0df0f2b2b56d,0x5becec1e6c1e5bbc,0x8b1bcb3cbe5f001e,0x8088cf038b8b7c8b,0x32f038b8b08b8b8c,0xc1b5a80df58b8bfb,0xc0300f1ff1fcbaca,0xc0300acac8300aca,0x85f85ffbacac5aca,0x2df1ba2f7f1dfa2f,0x80e026f040e01b75,0x80df70f032f0e080,0x5a80df5610dfa9fa,0xb1b005f05f41b1b0,0xf32f1b1b0fdfd81,0x9d51b1ba80df30f3,0xf9f8cff9f5059d,0x1af8c00f885806df,0xbc7cbdf32ff0f505,0xec5b5b6c6c1e5bbc,0x2fe5f0f2f01e5bec,0xbd12dfcb071dfcbf,0xffc38b8b2b08b8b1,0x422df8c808015f8c,0xdf8b8bfbf2f8b8b,0xacac1b05a80df5a8,0xa81df0f1ff1fcbab,0xdf0acac2b0091df3,0xacac803c1df30a1,0xf85ffba80dfacac5,0xf8f1dfa2f6f1df85,0x1b852df1b322dfa2,0xf2b8cfc3f0302df0,0xd02df0702df02b26,0xa80dfe10df8bd88c,0xdf5a80df610dfa9f,0x2d8cf1b1b2b05a80,0x1b1bc12df005f05f,0x80dfe10dffdfd88c,0x9d9d5a80df1b1ba,0xd0df9f8cf2b2b5,0x1afa80df00f8c885,0x5b5b6c6c1e5bbcbc,0xbe5f7c7c5b5becec,0xf7c7c8b8b1bcb7cc,0x5f8cfc8b8b2b9f5d,0x1b5f20df58b8bfb1,0x8c8cf1ff1fcbacac,0xcac438c0acac10f3,0xcac5acac2b38c8ca,0xff5fa2f85f85ffba,0xf3031b952df1ba2,0xcbdbd438c310fbd1,0xef20df2b8c2b8c08,0xf1b1b10f5f20df50,0x1b1b4cbcb3fdfd28,0xdf30f30f2d1b1b2b,0x8c8c9d9d51b1bf20,0xf510f10f2b422df,0x6fdfd6fdf00f10f1,0xb2b8c2b822df08cd,0xf2b2b558c5fb6aff,0x6c1e5bbcbc0d0df0,0xbe5f001e5b1eec6c,0x10f8088b8b1bcb4c,0x2b8b8b47c07c8b8b,0x8b8bfb15f0fc8b8b,0xfcbacac1b5550df5,0xdf004c1df00f1ff1,0xfbacac5acac2b9e1,0x41ba2f4a2f85f85f,0xd047c07c8080e01b,0xdff5f42b02b0e0b,0xfdfd81b1bbb54555,0x1b1b2bcbcb41b1b0,0x9d51b1b430f30f2d,0xf885bbbb2b8809d,0xb02b922df006d6d0,0xf2b2bfbfb4fb5052,0x6c1e5bbcbc0d0df0,0xe5f08c1e5b1eec6c,0xf8088b8b1bcb4cb,0xf8cfc8b8b2b8b8b1,0xb5770df58b8bfb15,0x8c4f1ff1fcbacac1,0x18f8c4acac85c1df,0x85ffbacac5acac2b,0x41b41ba2f4a2f85f,0x42b42b8c04e02df0,0xb1bbb545770dff5f,0x1b4a2fa2f4fdfd81,0x30f30f2d1b1b2b1b,0x2b888c9d9d51b1b4,0x46d6d00f885bbbb,0x56af6af42b42b59f,0xbc0d0df0f2b2b554,0x5b1eec6c6c1e5bbc,0xdbbf4bbfe5f08c1e,0xc8b8b28f8088b8bf,0xc8b8b2b8b8b47c47,0xdf58b8bfb15f8cf,0xff1fa1facacfd508,0xacac86c1df8c4f1,0xdf8c4acac49c1df4,0xfbacac5acac2bbe1,0xbfdbbf4bbf85f85f,0x448bd8f02df04fd7,0x2b8c047b7b4212df,0x4545080dff5f42b4,0x5f2dfdfd2ba73df0,0xfa9ddf5fdfd405f0,0x35f35f2b888ca9dd,0xdf0435f35f00f885,0x56af6af42b42bb22,0xbc0d0df0f2b2b554,0x5b1eec6c6c1e5bbc,0xbcb7ccbe7f7c7c1e,0xc10f87c81b072df1,0xcfb15f7c7cc47df8,0xacac1b5120df5fb7,0xacac80e3f1ff1fcb,0x3d1f0acacfc3d1f3,0xf85ffbacac5acac4,0x46f1ba2fd2fa2f85,0xffc30388c83031b,0xf70f70f43d1f3fc7,0xdf5120dfd2f120d,0xfcfdfd81b1bbb512,0xcb330f30fe6f1b1b,0x1b1b120df1b1b4cb,0x80bbbbfc8839d9d5,0xd6d00f885bbbb8c8,0xb9cf9cff0ffcfc56,0xbbcbc5d1f5fb6aff,0xc5b5becec6c6c1e5,0xb4cbe7f005b5bbcb,0xb8b10f8088b8b1bc,0x7c15f0fc8b8b2b8,0xdf58b8bfb8b8b47c,0xff1fcbacac1b5360,0xacac8c40df00f1,0xf85ffbacac5ce1df,0xe01b41ba2f4a2f85,0xc07c2b02b0e08080,0x5360dfd2f470f047,0xb2bfdfd81b1bbb54,0x1b1b030f30f2d1b1,0x9d9d51b1b4cbcb4,0x522df00bbbb2b88,0xb2b56d6d00f88588,0xfb4fb5050d0df0f2,0xecec6c6c1e5bbcbc,0xcb4cbe5f0d1f3e5b,0x8b8b10f8088b8b1b,0xfb15fd1ffc8b8b2b,0xcac1b5b70df58b8b,0xc40df34f1ff1fcba,0xac2b83fd1f4acac8,0xf85f85ffbacac5ac,0x32f041b41ba2f4a2,0xdfd2f4812df04848,0xdfd81b1bbb545b70,0x430f30f2d1b1b2bf,0x1b1b41b1b4a2fa2f,0xbbbb2b8832f9d9d5,0xf885884622df40,0xd0df0f2b2b56d6d,0x5bbcbc5456af6af4,0x3e5becec6c6c1e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_4 : List EntM := [([w1,w2,w6,w0,w3,w5,w20,w4],8,2),([w1,w2,w6,w0,w3,w5,w21,w4],8,2),([w1,w2,w29,w0,w17,w3,w5,w4],8,2),([w1,w2,w29,w0,w10,w3,w5,w4],8,2),([w1,w2,w29,w0,w9,w3,w4],8,2),([w1,w2,w29,w0,w9,w5,w4],8,2),([w1,w2,w29,w0,w9,w4],8,2),([w1,w2,w29,w0,w12,w5,w4],8,2),([w1,w2,w70,w0,w3,w5,w4],8,2),([w1,w2,0xf0c0f0c0f0c0f0c0,w0,w3,w5,w4],8,2),([w1,w2,w37,w0,w17,w3,w5,w4],8,2),([w1,w2,w37,w0,w10,w3,w5,w4],8,2),([w1,w2,w37,w0,w3,w20,w4],8,2),([w1,w2,w102,w0,w3,w5,w4],8,2),([w1,w2,0xf0f0c0c0f0f0c0c0,w0,w3,w5,w4],8,2),([w1,w2,w81,w0,w3,w5,w4],8,2),([w1,w2,w0,w71,w3,w5,w4],8,2),([w1,w2,w0,w72,w17,w3,w5,w4],8,2),([w1,w2,w0,w72,w3,w5,w4],8,2),([w1,w2,w0,w73,w3,w5,w4],8,2),([w1,w2,w0,w74,w3,w5,w4],8,2),([w1,w2,w0,0xfafa0000fafa0000,w17,w3,w5,w4],8,2),([w1,w2,w0,w103,w3,w5,w4],8,2),([w1,w2,w0,w104,w3,w5,w4],8,2),([w1,w2,w0,w17,w9,w3,w5,w4],8,2),([w1,w2,w0,w17,w9,w3,w4],8,2),([w1,w2,w0,w17,w3,w32,w5,w4],8,2),([w1,w2,w0,w17,w3,w38,w5,w4],8,2),([w1,w2,w0,w17,w3,w5,w26,w4],8,2),([w1,w2,w0,w17,w3,w5,w45,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_4 (decHints cap_H 4657 [0xf92f492fe5f0d1f,0xd8b8b10f8088b8b3,0x7edfd1fe6f8b8b2,0x8b8bfb8b8b47c47c,0x2facac30f5680df5,0xc8c40df34f1ff1f9,0xac2dee1dfd1f4aca,0xc5acac41f1df40ac,0x287df85f85ffbaca,0x430f7b30f287df4,0x70f2dc3f0484832f,0xdfd2f47b7b4a442d,0xf830f30fbb545680,0xf30f49af0405f05,0x832f2afdf2afdf53,0x84722df40bbbb2d8,0x2d2d56d6d00f8858,0x6af6af4acfacff0f,0xc6c6c1e5bbcbc545,0x5b5b6c6c5b5bece,0xb8b1bcbd1fcbe5f0,0xb2b8b8b10fbb0bb8,0x8c7c07c15f0fc8b8,0xb80df58b8bfb8b8b,0xf1ff1fcbacac1b5,0xcac2b300acacbb30,0xfbacac5acac0300a,0xba2fd2fa2f85f85f,0xe0bb0bb0e01b46f1,0xdfbd040e02b02b0,0xb80df5b80dfd2fb8,0x2bfdfd35f1b1bbb5,0xb1b030f30f2d1b1b,0x51b1bb80dffdfd41,0xbbbb5806df009d9d,0xdf0f2b2b56d6d00f,0xbc00f8c00f5050d0,0x5becec6c6c1e5bbc,0x1c1c4b5b5becec5b,0xb2f31c1c7c8b8bac,0xf1c1cbbdaf7b3b2f,0xfc1c1c2bb2fb2f10,0xdf51c1cfb64f64f,0x3f44b4b377bdf4b,0x3c3c14f4b4b1b03f,0x4b4b33c3c7b4b4b0,0xe0f2b4b4b3ededbb,0x2bcdcdfb4b4b5e0f,0xf5352dd1f2d2b3,0xb4df7b7b00f4b0df,0xb30f30f2d1b1b2b7,0xbb7badf7b51b1b7,0xc2b02b10f7b10fbb,0x5d70dfd2f7bfc7bf,0xbbbb2bc22df3357b,0xb2b56d6d00fbbbb5,0x5b5bbcbc0d0df0f2,0xf1f773c1e5b5e73f,0xfb2f732df7708b8b,0x7731c1c14f77cbb2,0x50f10f77bb1c1c7b,0xb80f80ffc772b50f,0x3f03c3c0adad577f,0xb3c3c0b7f7b003f0,0x3f2b3c3c003f03fb,0x3f23ffb3c3c563f6,0xf5052d02d2b02b2,0x4df7b7b00f201df0,0x92f92f2dcbcb2b8f,0x7b7cf7b5cbcb7b,0x2b7b2b007bbb7bbb,0x57b5d70dfd2f7b,0xbbbb5bbbb2bd22df,0xdf0f2b2b56d6d00f,0x5e73f5b5bbcbc0d0,0x8b8bac0774b01e5b,0x7cb3b2fb2f307700,0xfc0772b01c1c1b37,0x50fbd07700a4fa4f,0xadad5377fb350f,0xb1b003f03f004b4b,0x4b4b003c3ccb04b4,0xd004b4b00acac2b0,0xcdcdfb04b4b50ede,0x50502d02d02b02b0,0xb2b000fd41df00f0,0x3df0bd02d02d01b1,0x5f1b1bd41dff5fa7,0xf9f02b2b509d9d5f,0xfbd00f050500d0d,0x5b1e73f5b5bbcbc0,0x774b05b5becec5b,0xfb2f3077808b8bac,0xb01c1c1b377cb3b2,0x700a4fa4f10f077b,0x5377fb380f80f307,0xf03f804b4b00adad,0x3c3ccb04b4b1b003,0xb00acacbb04b4b00,0xb4b50e0fe0f004b4,0xe088bb0cdcdfb04,0x806df0e0880070f,0x1afd41df00f0885,0xa87df07b01b1bbb,0xf30f30f32f01b1b0,0xd5d2f1b1bd41dfd2,0xd6df9f0bbbb509d9,0xcbdf32ff0f050506,0x5b1e73f5b5bbcbc7,0x8bacc12df774b03e,0xfb2f832df377808b,0x1c1bc22df77cb3b2,0xd43df377c03df01c,0xd41df77fb3a4fa4f,0x4b4b771df0adad5,0xdf4b4b1b003f03f8,0xbb81df03c3ccbd22,0xb50acacc03df04b4,0xf0cdcdfbd41df4b4,0x2db52df2d088c03d,0x41df00fd41df8850,0xdf1b1bc03df01afd,0xfa83df032df2de22,0x1df1b1bd41dff70d,0xdfc03df509d9d5d4,0xc2bdff9fd41dfc03,0x73f5b5bbcbcc2bdf,0x8bac4774b01e5b1e,0xb2fb2f28f377808b,0x7b4df7b77a73df7b,0xc10f7b77bb7b1c1c,0xf80ffc3772b01c1,0xadad5c41df77fb38,0xb03f03f804b4b8c0,0xf4df7b4b4ba73df7,0xbb7b4b4b07b3c3c8,0xb04b4b1d1df03c3c,0xfb44b4b50e0fe0f2,0xf35f2d0882b0cdcd,0xf35f00fd2f885035,0xa73dfa73df2b7b35,0x7ba87dfa87df2d7b,0xf57ba73dfa73df7b,0xdf07b7ba9bdfa9bd,0xb7b7bbbbb2b7bf22,0x2b2b506d6d57bbbb,0x5bbcbc0d0df0fd2f,0x74b8c1e5b3e73f5b,0xf33777c38b8bac37,0xfb2f3377cb3b2fb2,0x50f10fbd77bbbdb2,0xf80ffc3772b8c50f,0x8cadad5377fb380,0x3f03fc42df34b4b,0xcb132df4b4ba2f8c,0xdbbbd4b4b3bd3c3c,0xf2b8c4b4b38cede,0x4d0df4b4b58ce0fe,0xfbdbb0bbbdcdcdfb,0xd32b02b8c28f7c28,0x53fb34ffb32d70f2,0xbdcbcbbbbd54d0df,0xcb2b8ca73dfbd28f,0xdfd2f92f92f2d3cb,0xd9d9d5d2fcbcb4d0,0xdbbbb2bbd4af3bdb,0xc6d6d00fbdbbbb5b,0xbc0d0df0f32b2b58,0x1e5b3e73f5b5bbc,0x777c08b8bac0774b,0xfd2fb2fb2f932df0,0x77801c1c1b477a2,0xc0772b050f50f10f,0xdf77fbd2f80f80ff,0x4b4b00adad5331,0xf004b4b1b003f03f,0xded804b4b0003f03,0xe0fe0f2b04b4b00e,0xbb0cdcdfb04b4b50,0x2d02b02b08080bb0,0xb331dffb050502d0,0xa73df0801b1bbb0f,0x30f30f2d01b1b2b0,0x9d541b1b331dfd2f,0x850bbbb2b088009d,0x2b2b506d6d00f08,0xf5b5bbcbc0d0df0f,0xac1c1c4b1e5b3e73,0x4f64f31c1c7c8b8b,0xf1c1c8daf7bd1f6,0xffc1c1c2bb2fb2f1,0xb0df51c1cfb64f64,0xf63f44b4b377bdf6,0x3c3c14f4b4b1b63,0x84b4b33c3c7b4b4b,0xfe0f2b4b4b3eded,0xf838cdcdfb4b4b5e,0xf46ff0f53535f335,0xb7bfdfd81b1bbbf0,0xf7b51b1b7b7b6df7,0x2b87b8bb0bb7bad,0xdfd2f7bfc7bfc2b,0x5bbbb2b88357b548,0xf2b2b56d6d00f88,0xe6c1e5bbcbc0d0df,0xf1f773c1e5becec1,0x64f64f46f7708b8b,0x77d1f1c1c14f77cb,0xf50f10f7781c1c7b,0xfb80f80ffc772b50,0x63f03c3c0adad577,0xf83c3c0b7f7b063f,0xf63f2b3c3c003f03,0x823f23ffb3c3c563,0xff0f50535f035f80,0xfa1f8cbcbbbf0f46,0xbcb7bc06df7b7ba1,0xb87b8007b7cf7b5c,0xdfd2f7b2b7b2b007,0xbbbb2b88057b5480,0xf2b2b56d6d00f885,0x6c1e5bbcbc0d0df0,0x4774b01e5becec1e,0xfe6f3772d08b8bac,0xdf7b779af7b64f64,0x10f8c77801c1c7b6,0xfc7b772b7b50f50f,0x751df77fbd1f1c1c,0x2d04b4b32f0adad5,0xb4b4b9af7b63f63f,0x1a1df03c3cc06df7,0xb4b07beded804b4b,0x44b4b503c3c2b7b4,0x35f0832f80cdcdfb,0xf0fd2f2d2d502d2d,0x9af9afbb7bacfacf,0xb7ba85dfa85df87b,0xf2abdf57b9af9af7,0x7b332df7b07b2abd,0xd6d00f8c8850882b,0xd0d57b2b2b7b7b6,0xecec6c6c1e5bbcbc,0x3774bd1f5b5b6c6c,0x77cd1fe7fe62dfac,0x77cbd1f64f64f337,0xf3778d1f64f64f33,0xf772b70f50f50f10,0x7fbd1f80f80ffc70,0xdf34b4b03adad537,0xba2fd2f63f63fe42,0x4b333c3ccb46f4b4,0x4b4b370feded834b,0xb5d2fe0fe0f2b70f,0x83cdcdfb3e0df4b4,0x2b70f35fbd35f380,0xb3e6f7ce6f70f2b0,0xb353e0df53fb34ff,0x70fbbfbbf83cbcbb,0xf70fe6f70fcbcb2b,0x2fcbcb3e0dfd2f9a,0xb70f88370f9d9d5d,0xd6d00f38853bbbb2,0xdf0f70f2b2b570f6,0xb21ef5b5bbcbc0d0,0x774b01e5becec1e0,0x2df0777c08b8bac0,0xb477a2fd1f8b8bb3,0x50f10f077801c1c1,0xf80ffc0772b050f,0xad5641df77fbd1f8,0x63f63f004b4b00ad,0x63f63f004b4b1b0,0xb4b00eded804b4b0,0x4b4b50e0fe0f2b04,0x80bb0bb0cdcdfb0,0x502d02d02b02b08,0x1bbb0fb641dffb05,0x1b1b2b0fdfd801b,0x1b641dfd2f9af02d,0xb2b088009d9d541b,0x6d6d00f08850bbb,0xcbc0d0df0f02b2b5,0xb01e5b3e22f5b5bb,0x777c08b8bac0774,0xb377cbd1fb2fb2f3,0xf10f077bb01c1c1,0xf80ffc0772b050f5,0xadad5377fbd1f80,0x1b063f63f004b4b0,0xb4b003c3ccb04b4b,0xb04b4b00ededbb04,0xfb04b4b50e0fe0f2,0xf035f0bb0bb0cdcd,0x502d02d02b02b035,0xb000f261df00f050,0xa73df035f01b1bb,0xd2f9af02d01b1b2b,0xd9d5d2f1b1b261df,0xbbbb2b0806df0e09,0x506d6d00f0bbbb50,0xbcbc0d0df0f02b2b,0xb7c1e5b3e73f5b5b,0x7c7c8b8bf1f7c774,0x77c7c1c1c14f7c77,0x7c7787c1c1c7c7c7,0xc772b7c50f50f10f,0xc77fb7c80f80ffc7,0xf7b4b4b07badad57,0xb7b4b4b07b3c3c14,0x4b4b3a1df03c3c7,0x4b4b2d1df0eded8,0xaf4b4b50e0fe0f2b,0x4f14fbb7bcdcdfb0,0x4f2b7ba1fa1f87b1,0x7df947df2d7b14f1,0xb57b14f14f7b7b94,0x87bbb0bb7b93bdf7,0x7bfc7b2b02b7b87b,0xb57b0af34f7b7bfc,0xbbbb2b088c2f057,0xb506d6d00f0af885,0xcbc0d0df0f0af2b2,0xe5becec1e6c5b5bb,0x7b38b8bac1c1c4b1,0xb2fb2f31c1c7cdaf,0xc2bb2fb2f31c1cbb,0xc1cfb64f64ffc1c1,0x4b1b77bdf7b0df51,0xc44b4b33c3c14f4b,0xb33c3c7b4b4b0aca,0x2b4b4b3ededbb4b4,0xdcdfb4b4b5e0fe0f,0xbbbfdfd7c1b1b7bc,0xd1b1b2bfdfd7b1b1,0x7b51b1b7b30f30f2,0xcd1ffc2b32b7badf,0xb00f7b0df00f535f,0x7bfc7bfc2b02b0e7,0x3357b57b0df7b0df,0xbbbb5bbbb2b532df,0xdf0f2b2b56d6d00f,0xc6c6c5b5bbcbc0d0,0xbac0774b01e5b3ee,0x1c1c1b7b77cb38b8,0xbb0b2fb2f30777c0,0x772b0b2fb2f3077,0xd5377fb380f80ffc,0x3ccb7b4b4b1b0ada,0xacac004b4b003c,0xb4b00ededbb04b4b,0x4b4b50e0fe0f2b04,0xc7b1b1b00cdcdfb0,0x7b7b1b1bbb0fdfd7,0xf2d7b1b1b2b0fdfd,0xb7b0df7b0df30f30,0x2b02b09d9d57b1b1,0xdf00f05050fc0fc0,0xb0632df0e000f7b0,0xd00f0bbbb50bbbb2,0xd0df0f02b2b506d6,0xeec6c6c5b5bbcbc0,0xc3b2fb2f4b01e5b1,0x2f1b3cb3cb38b8ba,0xf3775df0bb0b2fb,0xb2fb2f2b0b2fb2f1,0xfb3f89dff89dffc3,0xb05941df53b2fb2f,0x3c3ccb732df4b4b1,0xacac552df34b4b00,0xb30ededbb04b4b30,0x4b50e0fe0f2b04b4,0xbd3cdcdfb941df4b,0x1bbb01b1b7c3cbcb,0xb1b2b0fdfd28f31b,0xf101df30f30f2d31,0x9d5941df1b1b941d,0xf7c10f3bb0bb09d,0x3fc70ffc32b02b01,0x5941df53fb34ffb,0x50bbbb2b0832df33,0x2b506d6d00f3bbbb,0x5bbcbc0d0df0f32b,0x5bececbcbc6c6c5b,0x8b8bac7c774b7c1e,0x7c1c1cfd7c777c7c,0x787c1c1c7c7c777c,0x2b7cb2fb2f28f7c7,0xfb7c80f80ffc7c77,0xb4bfd7badad57c77,0xb4b07b3c3ca1f7b4,0xb4a1df03c3c7b7b4,0xb3d1df0eded804b4,0x4b50e0fe0f2b04b4,0xdf0bb7bcdcdfb44b,0xfd2b7bfdfd87b7b4,0x7b7b05f05f2d7bfd,0xb0bb7b57b57bfdfd,0x7b2b02b7b87b87bb,0xaf34f7b7bfc7bfc,0xb088a32df057b57b,0xfda0df8850bbbb2,0xfd1f2b2b506d6d0,0xe6c5b5bbcbc0d0df,0xc1c1c4b1e5becec1,0xc7cdaf7bd1f8b8ba,0xf1c1c864f64f31c1,0xf31c1c2bb2fb2f10,0xb0df51c1cfb64f64,0xc14f4b4b1b77bdf9,0x63f63f44b4b33c3,0x84b4b33c3c7b4b4b,0xfe0f2b4b4b3eded,0x1b7bcdcdfb4b4b5e,0x1b1bbb30f30f7c1b,0x30f7b1b1b2bfdfd8,0xbadf7b51b1b7b30f,0xf53510f310f8387,0x87b8bb0bbf0f46ff,0xb59b0df9b0df1e7b,0xf885bbbb2b88357,0xd0df0f2b2b56d6d0,0xb5b6c6c5b5bbcbc0,0x4b01e5bececbcbc5,0xacf62dfac364f64f,0x4f64f1b3cb3cbd1f,0xdf10f8c64f64f806,0x1f2b02b0f89dff89,0x4ffbd1f64f64ffcd,0xb1b05451df5364f6,0x4b003c3ccb46f4b4,0x3063f63f652df34b,0x4b4b30eded804b4b,0xf4b4b50e0fe0f2b0,0xcb70f3cdcdfb451d,0x1b1bbb01b1b7c3cb,0x1f1b1b2b0fdfd88c,0xf380df30f30fe6fd,0x9d9d546f1b1b451d,0xb010fbd10f8c8080,0xfb3fc7cfcd1f2b02,0x8305451df53fb34f,0xf8c8850bbbb2b08,0xfd1f2b2b506d6d0,0xc6c5b5bbcbc0d0df,0xb7c1e5bececbcbc6,0x77c7c8b8bac7c774,0x777c7c1c1c30f7c7,0xf7c7787c1c1c7c7c,0x7c772b7c50f50f10,0xc77fb7c64f64fe6f,0xb4b4b30f7badad57,0xb4b07b3c3c947df7,0xb5a1df03c3c7b7b4,0xb4bc3f0eded804b4,0x4b4b50e0fe0f2b04,0xf30fbb7bcdcdfb4,0xb02b7b05f05f87b3,0xf7b7b30f30f2d7b2,0xbb7b57b57b30f30,0xb2b02b7b87b87bbb,0xaf34f7b7b2d7b2d7,0x2b088c3f057b57b0,0xd6d00f8c8850bbbb,0xd0df0fd1f2b2b506,0xcec1e6c5b5bbcbc0,0xb8bac1c1c4b1e5be,0xf31c1c7cdaf3f2f8,0xf31c1c8f89dff89d,0x64f31c1cf2fb2fb2,0xfa20df51c1cfb64f,0xc3c14f4b4b1b77bd,0x33c3c752df4b4b03,0xd84b4b3acac44b4b,0xe0fc40df4b4b3ede,0xb3cdcdfb4b4b5e0f,0x1b1b305f05f7b1b1,0x30fe2f1b1b3fdfd8,0xdf51b1ba20df30f,0x37b37b0037badfa2,0xf70fe2f0038bd800,0x5610dfa9fa20df70,0x20dff9f5355a20df,0x885806dfd1f3f9fa,0xf5351afa20df00f,0xbbcbc7cbdfa20dff,0xbecec5b5b1e6c5b5,0x12df1c1c4bf2f1e5,0x1dff2ff2f8b8bacd,0xc31c1c2bf2fdaf17,0xc8f2ff89dff89dff,0xfb2fb2fd32df31c1,0xdf5a20df1c1cfbf2,0xb1bc71df77bdfa20,0x1df3c3c14fe2f4b4,0xc852dfe2f4b4b0f7,0x2df4b4bc81df33c3,0x4b6a1df3acac2bc3,0x20dfeded8da0df4b,0xdcdfba20df4b4b5a,0x5f2de2f1b1b2b3c,0xe2f1b1bc22df305f,0xba20dfa20dffdfd8,0xbadfa20df5e2f1b1,0xc26ffce2f2b02b37,0xe2f632df0532df3f,0x9fa20dfa20df8bd8,0x5a20df5e2f610dfa,0xdf9fa20df2b2b53,0xdf00fa20df88530d,0x6c5b5bbcbc1afa20,0x4b5b5becec5b5b1e,0x2e7c8b8bacb2fb2f,0xffcb2fb2f2b775df,0x2fb2ffbf89dff89d,0x4f4b4b1b5e90df5b,0xc952df4b4b03c3c1,0x3eded10f4b4b33c3,0x2b4b4b3eded44b4b,0xdcdfb4b4b5e0fe0f,0x3fdfd28f1b1b10fc,0x2d1b1b2b1b1b7b0e,0x51b1be90df30f30f,0x10f3037badfe90df,0x2b7bbd7b0e310fbd,0xfe90dffcd1ffc2b0,0x5e90df5f20dff20d,0x510f10f2bd32df33,0xdfd6fdf00f10f10f,0xbd1f2bf32df33d6f,0x2b55e90df5fb3fb2,0xb5bbcbc0d0df0f2b,0xced1e5b1eec1e6c5,0xc8daf438b8bac1c1,0x1c7cb2fb2f10f1c1,0xc1c1c2bb2fb2f41c,0xdf51c1cfb64f64ff,0x4feded1b77bdfca0,0xcac4eded003f03f1,0xc2beded4af2df34a,0xfa1ddffbeded5aca,0x4fdfd81b1bbba1dd,0x1b2b14f14f7b1b1b,0x51b1b430f30f2d1b,0x48bd8bb0bb7badf4,0x4fc2b02b7bbd7b00,0xdf545550dff5f4fc,0xf885bbbb2b88da0,0xb42b042df346d6d0,0xbfbfb4fb5220df52,0x5bbcbc0d0df0f2b2,0x4b1e5b1eec1e6c5b,0xcac072dfac64f64f,0xf64f64f8847df7c7,0x7c7cf89dff89df10,0xdf564f64ffb777df,0xc3c14f4b4b1b51a0,0x4b33c3c46f4b4b03,0xffc4b4b3eded84b,0xe0fe0f44b4b3e0fe,0xb1bbbcdcdfb4b4b5,0xfe6f1b1bfcfdfd81,0x1b1b7b3d1f330f30,0x7badf46f51b1b46f,0xffc30388c8bb0bb,0xf7b70f7b3d1f3fc7,0x3546f5120dfd2f46,0xbbd1f883bbbbfc88,0xcfc56d6d00f885bb,0x5fb3fb9cf9cff0ff,0x1e6c5b5bbcbc5d1f,0x5b5bbcbc5b5becec,0xd1f8b8bac1c1ce0f,0xfb2f10f1c1c8daf4,0x64f64ffc1c1c2bb2,0xc1cfb8b8b41c1c7c,0xf1b77bdf2b0df51,0xf063f63f14fe0fe,0xfe0f463f63f4e0fe,0xf5fbfd1f4acac8e0,0x2fdf22fdffbe0fe0,0x1b2bfdfd81b1bbb2,0xb1b1b430f30f2d1b,0xdf451b1b414f14f7,0x2b02b848bb0bb7ba,0xb70f7b004fc70ffc,0xdf545360dfd2f47,0x32df43bbbb2b88c4,0xb56d6d00f885884e,0x220df50d0df0f2b2,0x6c5b5bbcbcfb4fb5,0x3e5becec1e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_5 : List EntM := [([w1,w2,w0,w17,w3,w5,w21,w4],8,2),([w1,w2,w0,w34,w10,w3,w5,w4],8,2),([w1,w2,w0,w34,w10,w5,w4],8,2),([w1,w2,w0,w34,w3,w5,w4],8,2),([w1,w2,w0,w34,w5,w4],8,2),([w1,w2,w0,w105,w3,w5,w4],8,2),([w1,w2,w0,w36,w3,w5,w4],8,2),([w1,w2,w0,w50,w10,w3,w5,w4],8,2),([w1,w2,w0,w50,w10,w3,w4],8,2),([w1,w2,w0,w50,w3,w4],8,2),([w1,w2,w0,0xfcfcccccfcfccccc,w3,w5,w4],8,2),([w1,w2,w0,w57,w3,w5,w4],8,2),([w1,w2,w0,w10,w9,w3,w5,w4],8,2),([w1,w2,w0,w10,w9,w3,w4],8,2),([w1,w2,w0,w10,w3,w32,w5,w4],8,2),([w1,w2,w0,w10,w3,w38,w5,w4],8,2),([w1,w2,w0,w10,w3,w5,w26,w4],8,2),([w1,w2,w0,w10,w3,w5,w45,w4],8,2),([w1,w2,w0,w10,w3,w5,w21,w4],8,2),([w1,w2,w0,w16,w3,w5,w4],8,2),([w1,w2,w0,w9,w3,w106,w4],8,2),([w1,w2,w0,w9,w3,w75,w4],8,2),([w1,w2,w0,w9,w3,w76,w4],8,2),([w1,w2,w0,w9,w3,w26,w4],8,2),([w1,w2,w0,w9,w3,w45,w4],8,2),([w1,w2,w0,w9,w3,w20,w4],8,2),([w1,w2,w0,w9,w32,w5,w4],8,2),([w1,w2,w0,w9,w32,w4],8,2),([w1,w2,w0,0xff00aa00ff00aa00,w3,w5,w4],8,2),([w1,w2,w0,w51,w3,w5,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_5 : LevelM cap_T cap_d_10_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_5 (decHints cap_H 4577 [0xfd1f8b8bac1c1c4b,0x2f10f1c1cbbdafd1,0xf64ffc1c1c2bb2fb,0x2fb2fd1f1c1c7c64,0xbdfbb0df51c1cfbb,0x3c3c14f4b4b1b77,0x4b4b33c3c46f4b4b,0xe0f2b4b4b3ededbb,0x4b5eded44b4b3e0f,0x5f1b1bbbcdcdfb4b,0x30f2d1b1b2bfdfd3,0x6ffdfd7b1b1b330f,0xbb7badf46f51b1b4,0x2b02b10fbd10fbb0,0x7bbd7b003fc70ffc,0x546f5b80dfd2f46f,0xfbbbb5806dfd1f3,0xd0df0f2b2b56d6d0,0xcbc00fd1f00f5350,0xb5becec1e6c5b5bb,0xf1f773c5b5becec5,0x1c1c14f77cb8b8b,0x773b2fb2ff42df77,0xf942df7701c1c7b,0x80f80ffc772b50f5,0xb7f7b0adad577fb,0x3c3c003f03f03c3c,0x3f2b3c3c003f03f0,0x3f23ffb3c3c563f6,0xba1fa1f7bcbcb7b2,0xb2ba1fa1f7bcbcb7,0xbcb7b92f92f2dcbc,0x2b342df007cf7b5c,0xf701df00f5052b0,0xf7b2b7b2b001e7b0,0xf0057b5701df640d,0xf00f5052b02b842d,0xf2b2b00f00f701d,0xc6c5b5bbcbc0d0df,0x4773c01e5b3e73f6,0xf7b77cb7b8b8bf1f,0xf742df77801c1c14,0xb7b7737bb2fb2f10,0xffc46f772b01c1c7,0x1df77fb74f80f80,0xf0b7f7b07badad57,0x3f03f803c3c7f0d,0x63f2b03c3c6d1df0,0xf23ffb43c3c5063f,0xa1f87bcbcbbb7b23,0xf2d7bcbcb2b7ba1f,0x57bcbcb7b7b92f92,0x2b088142df07cf7b,0xf701df8850bbbb,0x7b642df07b7b6d6d,0xf640df7b7b2b7b2b,0x2b2b5057b57b701d,0x5bbcbc0d0df0f46f,0x1e5b1e73f6c6c5b,0x7cb38b8bf1f0774b,0x30777c01c1c1b7b7,0xf50f307700b2fb2f,0x80f80ffc0772b050,0x4b1b0adad5377fb3,0x4b4b003c3ccb7b4b,0x4b4b0003f03f00,0xf2b04b4b0003f03f,0xcdfb04b4b50e0fe0,0xfa1f7b7b1b1b00cd,0xfa1f7b7b1b1b00a1,0x30f2d7b1b1b2b0a1,0xb1b701df640df30f,0xb0c3f0e09d9d57b1,0x1df00f050502b02,0x2b0a42df0e000f7,0xf701df00f050502b,0xd0df0f02b2b5000,0xe73f6c6c5b5bbcbc,0xfe12df774b01e5b1,0xc1b7b77cb38b8bf1,0x2fb2f10f377801c1,0x380f80ffc3772b0b,0xb0adad5701df77fb,0xbf03c3ccb7b4b4b1,0xdf003f03f804b4b4,0xe0fe0f2b04b4b7d1,0xdcdfb701df4b4b50,0x1fa1f87b1b1bbb0c,0xf30f2d7b1b1b2b0a,0x1b1b701df640df30,0x88242df09d9d57b,0xf701df8850bbbb2b,0xf32f2b2b506d6d00,0x6c5b5bbcbc0d0df0,0x3f01e5b73f73f6c,0x477cb38b8bf1f077,0x52df0777c01c1c1b,0xf10f07780b2fb2f5,0x80ffc0772b050f50,0xad5b41df77fb380f,0x3f03fcb01b01b0ad,0x3f03f80875df0e00,0xf03f2b0fe1df0e00,0x23ffb003f03f5003,0xcbcb7b01b1b0023f,0xa1fa1f801b1bbb0,0xf30f30f2d01b1b2b,0xd541b1bb41df141d,0x8080701df0e09d9,0x50502b02b0c3f0e,0x2b08800fbb41dffb,0x6d6d00f08850bbbb,0xbc0d0df0f02b2b50,0xec5b5b6c6c5b5bbc,0xbf1f4774b01e5bec,0xc1ca1f7b7737b8b8,0x1c1c7b7b777c7b1,0xb050f50f28f8c778,0x7fb380f80ffc3772,0x4b07badad5f01df7,0x4b07b3c3ca1f7b4b,0xf01df03c3c7b7b4b,0x1df003f03f804b4b,0xe0fe0f2b04b4b8d,0x7b7bcdcdfb44b4b5,0xba1fa1f87b8f4df0,0xf7b2d7ba1fa1f2b7,0x7ba1fa1f7b7bc06d,0x7b701df07b7b57b5,0x2b7bc3f07b7b87b8,0x7b0af34f7b7b2b7b,0xf2b088d42df057b5,0x5f00f8c885035f35,0xf0f46f2b2b5035f3,0x1e6c5b5bbcbc0d0d,0xbf1f773c1e5becec,0x701c1c14f77cb8b8,0xc7b77364f64f46f7,0x50f50f10f7781c1,0x577fb80f80f46f77,0x3c3c0b7f7b0adad,0xf03f83c3c063f63f,0xc563f63f03c3c003,0xbcb7b23f23ffb3c3,0x8cbcbbb92f92f7bc,0x2f7bcbcb7ba1fa1f,0x7cf7b5cbcb7b92f9,0x6ff0f505bb0bb808,0x1e7b87b8007bf0f4,0x8057b5b01df740df,0x6d6d00f885bbbb08,0xbcbcf0f46ff0f505,0xecec1e5b6c6c5b5b,0xb8bf1f4773c01e5b,0x1c1c14f7b77cb7b8,0x64f64ffc46f772b0,0x7801c1c7b7b7737b,0xb74f50f50f10f8c7,0x7badad5b01df77f,0x3c3cef0df0b7f7b,0x3cba1df063f63f2b,0x3c3c5003f03f803c,0xbcb2b7b23f23ffb4,0xbbb7b92f92f2d7bc,0x7b7ba1fa1f87bcbc,0xdf807cf7b57bcbcb,0xb2b502b2bbb08342,0x7b7b0d0df0f46f2,0xf7b7b87b87b642df,0x57b57bb01df740d,0xbcbc6d6d00f8c885,0xecec1e5b6c6c5b5b,0x1ff12df774b05b5b,0x1c1b7b77cb38b8bf,0x64f64ffc3772b01c,0x350f50f10f8c7780,0xb0adad5b01df77fb,0xbf03c3ccb7b4b4b1,0xf063f63f2b04b4ba,0x50eded804b4bca1d,0xcdcdfbb01df4b4b,0x92f92f2d7b1b1b2b,0xdffdfd87b1b1bbb0,0xd57b1b1bb01df740,0x2b2bbb08c3f809d9,0xd0df0fc3f2b2b50,0xcbc6d6d00f8c8850,0xcec5b5b6c6c5b5bb,0xbf1f07763f05b5be,0x1c1c1b477cb38b8,0x808b8b652df0777c,0x72b050f50f10f077,0xf77fb380f80ffc07,0x1b01b0adad5651d,0x63f63f0063f63fcb,0x877df0e003f03f80,0x3f63f5063f63f2b0,0x1b1b0023f23ffb06,0x801b1bbb0cbcb7b0,0x2f2d01b1b2b0fdfd,0x1b1b651df99f92f9,0x80442df0e09d9d54,0x502b02b0c3f0e080,0x8800fb651dffb050,0xd00f08850bbbb2b0,0xd0df0f02b2b506d6,0xb5b6c6c5b5bbcbc0,0xf4774b01e5becec5,0xf7b7792f7b8b8bf1,0x7b777c7b1c1c947d,0xf10f8c77801c1c7b,0xfe6f3772d050f50,0xd5731df77fb380f8,0xc92f7b4b4b07bada,0x3c7b7b4b4b07b3c3,0xeded804b4b13f03c,0x3f63f2d04b4bc3f0,0x7bcdcdfb44b4b506,0x7b87b87b92f92fbb,0xf92f2d7bc06df07b,0xb57b92f92f7b7b92,0xb87b542df07b7b57,0x7b2d7bc3f07b7b87,0xb57b0af34f7b7b2d,0xbbbb2d088c3f057,0x2d506d6d00f8c885,0xbcacfacff0f46f2d,0x5becec1e6c5b5bbc,0x7cb8b8bf1f773c1e,0x2df77f2f1c1c14f7,0xfa4f8cf7701c1c75,0x77050f50f8c778a4,0xad577fb80f80f32f,0x3f03c3c0b7f00ad,0x3f03f83c3c003f,0x3c3c563f63f03c3c,0x7bcbcb023f23ffb,0xb0a1fa1f8cbcb07b,0x40df92f92fe2fcbc,0xe07cf840df5cbcb8,0xf0e08080e07b07b0,0xdfa9f840df70f0e2,0xf9f5055840df5610,0x5806df00f9f840df,0xf0f5051af8c00f88,0x5b5bbcbc7cbdf32f,0x1e5becec5b5b1e6c,0xdf8b8bf1fab773c0,0xc1c14fe2f77cb561,0xdfe2f77f2f271df1,0xc8cf772b01c1c852,0x2df8c7780a4fa4ff,0x7fb840df50f50f05,0x1df00adad5840df7,0x3c3ce81df0b7fe7,0x3cea1df003f03f2b,0x3c3c5003f03f803c,0x2b023f23ffb840df,0x6df8cf2de2fcbcb,0x1f88ccbcbd22df0c,0xcb840df840dfa1fa,0xf07cf840df5e2fcb,0x26f2be2fc3f0342d,0x8ca42df0842df02b,0x9f840df840df8bd8,0x5840df5e2f610dfa,0xdf9f840df2b2b50,0x840df00f8c88500d,0xb1e6c5b5bbcbc1af,0x50f3c5b5becec5b5,0xf50fcb8b8bf1f50f,0x50f7cb2fb2f14f50,0xdfb2fb2f952df50f,0xc50f50f2ba7f0110,0x550f50ffba4fa4ff,0xb7f8c0adcdfadcdf,0x3f03f10f3c3c8c,0xc3c8c03f03f43c3c,0xfb3c3c563f63f2b3,0x28fcbcb10f23f23f,0xbcbcb132dfa1fa1f,0xf2dcbcb2b14f14f7,0xf5cbcb7c0df92f92,0xf30942df7cf7c0d,0x7b38cb42df10fbd1,0xf2b8c2b8c08c7bbd,0xf5f20dff20df7c0d,0x2b052df8c8c57c0d,0xf10f10f510f10f,0x2df08cd6fdfd6fdf,0xb010dffb2b8c2b25,0xd0df0f2b2b558c5f,0xeec1e6c5b5bbcbc0,0xb8bf1f7703f1e5b1,0x47731c1c14f77cb8,0x50f50f10f7781c1c,0xfc772b50f50f4770,0xadad577fb80f80f,0xf00875df00f35df0,0x3f503f03f2b0f1d,0xbcbbb23f23ffb03f,0xbcb7b0e0a1fa1f8c,0x492f92f2dcbcb2bc,0x8080e07cf45cbcb,0x42b02b0e07b07b0e,0x2b880545550dff5f,0x6d6d00f885bbbb,0x4fb5052b02b352df,0xc0d0df0f2b2bfbfb,0xb1eec1e6c5b5bbcb,0x2ff1f80f80f3c1e5,0xf80f80fcb0f11ef3,0x80f80f7c64f64f14,0x80f80f864f64f46f,0xf0110dfa4fa4f10f,0x2eedf580f80ffbcb,0xc32fb7fd2f02eedf,0xc3c32f03f03f83c3,0xf43c3c063f63ffc3,0xf23ffb3c3c563f63,0xca1fa1f8cbcbbb23,0x6f92f92fe6fcbcbf,0x46f14f14f7bcbcb4,0x3046f7cf46f5cbcb,0xfc70ffc3046f88c8,0xf46f7b70f7b3346f,0x832f546f5120dfd2,0xbbbb8c880bbbbfc8,0xffcfc56d6d00f885,0xb010dffb9cf9cff0,0x6c5b5bbcbc546f5f,0x5bbcbc5b5becec1e,0xcb8b8bf1f7763f5b,0xc477d1f1c1c14f77,0xb50f50f10f7781c1,0xb477080f80ffc772,0xdf00adad577fb8b8,0x3f03f863f63f0747,0xb63f63f5877df000,0x1f8cbcbbb23f23ff,0xf92f2dcbcb2ba1fa,0xcbcb4cbcb7b0e092,0x2b0e08080e07cf45,0xfd2f47b07b0e02b0,0xbbbb2b880545360d,0xf885880152df00,0xd0df0f2b2b56d6d,0x5b5bbcbcfb4fb505,0x773c3e5becec1e6c,0x1c14f77cb8b8bf1f,0xbb1c1c46f77d1f1c,0xc772b50f50f10f77,0xf50f8c77080f80ff,0xb7f00adad577fb50,0x3c003f03fbb3c3c0,0x3c3c063f63f2b3c,0x23ffb3c3c563f63f,0xfa1f35fcbcbbb23f,0x92f92f2dcbcb2ba1,0x46fa1fa1f7bcbcb0,0xbb0e07cf46f5cbcb,0x7b0e02b02b0e0bb0,0xf5b80dfd2f46f7b0,0xfbbbb5806df00546,0xdf0f2b2b56d6d00,0xcbc00f8c00f5050d,0xb5becec1e6c5b5bb,0x3c110df5b5becec5,0xbcb7b8b8bac41c1c,0x110df1c1c1b7bcb7,0xb2f10f952df1c1c8,0x6f1c1c2b110dfb2f,0xfb110df64f64ffc4,0xfc60df5c60df1c1c,0xcb7bacac1b7b77bd,0x3c1b1df0b1df3c3c,0x3cbd1df6acac843c,0xd40df63f63f2b43c,0x7b85f85ffb43c3c5,0xb7bfdfd87b1b1bbb,0xb30f30f2d7b1b1b2,0xbadf7b57b1b1b7b7,0x7b87b452df07b7b7,0xb7b2b7bc3f07b7b8,0x7b57b0af34f7b7b2,0x46f88852df752df5,0xdf885d40dfbbbb2b,0x5d40df6d6d00fc60,0xbc0d0df0f46f2b2b,0x5becec1e6c5b5bbc,0xcfac3a4fa4f4b01e,0x3a4fa4fcbf2fe7f8,0xf2f0f89dff89df1b,0xa4f38c8080ac4df0,0x53a4fa4ffbf2fa4f,0xb1b0ae01efae01ef,0x4b303c3ccb8cf4b4,0x4b4b30acacfc04b,0xc26f34b4b00eded8,0xcdfb8cf4b4b50aca,0x5fe6f31b1bfc0cd,0xfdfd88c1b1b3005f,0x9f1b1b26f3cbcb33,0x5d51df1b1bd51df9,0xcff9f3fcfc509d9d,0xbd3bd8c88009cf9,0xb31af26f00f8c885,0xbcbc526f53fba9ff,0x1eec5b5b6c6c5b5b,0xb8bac07703f05b5b,0xc1c1bc32df77cb38,0xa4fa4ffc0772b01,0x770050f50f8c0778,0xdf77fb38b8b26f0,0xb0acac1b0adad5ab,0xa05df0e003f03fc,0xc50acac807c1df0e,0xb2b085f85ffb0aca,0x1b0005f05f2d01b1,0xf01b1b00fdfd801b,0xab0dfab0dfcbcb26,0x509d9d5ab0df1b1b,0xf0e00d0df9f02b2b,0xf088508800a52d,0xb26ffb050501af8c,0xb5b6c6c5b5bbcbcf,0xcf774b01e5becec5,0xf77a89df38b8bac8,0xf3772d01c1c05fe2,0x6f8c7780a4fa4fe6,0xe2f77f2f350f50f2,0x51df77fb31c1c26f,0x2f4b4b05f0adad5f,0x4b4bc3f03c3c8cfe,0x4b4b8cf0acac2d0,0x6fe2f4b4b00eded8,0xfb8cf4b4b503c3c2,0xf0a85df0c3f0cdcd,0x5f88c032df0e22d,0x5f05ff51df99f05f,0xd2d5098f98f5e2f0,0xf00acfacff9f26f2,0x85088bd8cb52df26,0xf26f1af26f00f8c8,0x6f5e2f610dfa9f26,0x5b6c6c5b5bbcbc52,0xb05b5b6c6cecec5b,0xe7f32fac3cbfcbf4,0xdf1b3cbfcbfcbf2f,0xbfcbf7c0777df777,0xfcbf80a4fa4ffc3c,0xfbf2fa4fa4f38ccb,0xadf2eadf53cbfcbf,0x3ccb32f4b4b1b02e,0xacacfc04b4b303c,0xb4b00eded804b4b3,0xb50e0fe0f70f70f4,0xbfc0cdcdfb32f4b4,0xb3005f05fe6f31b1,0xcb370ffdfd88c1b1,0xe0df1b1b70f70fcb,0x54e0df1b1b4e0df4,0xcff9f3fcfc509d9d,0x70fbd70f88009cf9,0x6f00f8c8850806df,0xffba9ffb70f1af2,0x6c5b5bbcbc570f57,0xf05b5b1eec5b5b6c,0xcbd1f8b8bac077fb,0x2b01c1c1bc40df77,0x7780a4fa4ffc077,0x70f0770050f50f8c,0xc40df77fbd1f8b8b,0xb0fbffbf1b0adad5,0xfbf00877df877dfc,0xffbf00acac2b0fbf,0xfbffbf50acac80fb,0x2b022bdf22bdffb0,0xb0005f05f2d01b1b,0x1b1b00fdfd801b1,0xb741df99fcbcb70f,0xb509d9d5741df1b1,0xdf0e00d0df9f02b2,0xc00f088508800a52,0xdf70ffb050501af8,0xb6c6c5b5bbcbc7cb,0x774b01e5becec5b5,0x79afd1f8b8bac32f,0x2d01c1c7b6dfe2f7,0x7780a4fa4fe6f377,0x70f50f50fc40df8c,0xf1c1c70f70f77f2f,0xadad5c40df77fbd1,0x8f6dfe2f4b4b9af0,0xc2d04b4b32f03c3c,0xded804b4b32f0aca,0xc3c70f70f4b4b00e,0xcdcdfb32f4b4b503,0xf2de2f9af9af32f0,0xc9af9af32f005f05,0xb51df99f05f05f88,0xf2abdf5e2f9af9af,0xf9f32f2d2d502abd,0xb52df70f00acfacf,0xf8c885088bd70f,0xfa9f70f70f1af26f,0xbcbc570f570f610d,0xecec5b5b6c6c5b5b,0x7fa7f4b05b5b6c6c,0xf9f5df9f5dfac8ca,0x5df1b3a7fa7fcbf2,0xa7fa7f7c0775df77,0xff2f0a4fa4f10f8c,0x2fa4fa4f38ca7fa7,0xadadf53a7fa7ffbf,0xcb8c4b4b1b0adadf,0xc10f04b4b8c03c3c,0xeded8bd4b4b00aca,0xe0fe0f8c04b4b8c0,0xf0cdcdfb8c4b4b50,0x5f05f28f8c1b1b10,0x1b1b8bdcbcb3bd0,0x30fc40df8c1b1b8c,0xb1b6d0df130df30f,0x10f509d9d56d0df1,0xfdfd6fdff9f8c10f,0x806df0ebd88bd0d6,0x8c505bd5bd88fbbd,0x7cbdfc40dff0f8c5,0x8821ef8821efbcbc,0x8821ef8821ef6c6c,0xbf2f1e8821efbcbc,0xdfac422dfa7fa7f4,0xa7fcbf2f9f5df9f5,0xf775df1bd32dfa7f,0x3a7fa7f2bf2f775d,0xfbf2fa4fa4fd43df,0xdadf56d0dfa7fa7f,0xdf4b4b1b8cadadfa,0xf81df8c3c3ccb052,0xdacacd43df8c4b4b,0xded8bd4b4b8c1dfb,0xdfb6d0df4b4b58ce,0x6f1b1bd43df8ccdc,0xcb4afbd05f05f2d2,0xdf130df1b1b8bdcb,0xd9d56d0df1b1b6d0,0x6fd43dfd43df58c9,0xbdd6bdfd6bdff9f2,0xefbcbc5bd5bd88fb,0xef6c6c8821ef8821,0xefbcbc8821ef8821,0x774b08821ef8821,0x1b377cbf2fe7f0ac,0x4fa4f30777c01c1c,0x700a4fa4f307780a,0x7fbf2f80f80ffc07,0xb04b4b1b0adad537,0xcac004b4b003c3cc,0xb00eded804b4b00a,0x4b50e0fe0ffc04b4,0x1b1b00cdcdfb04b,0xfd801b1b00fdfd7b,0x30fe6f01b1bfc0fd,0xb1b6e0df5e0df30f,0xbd0e09d9d56e0df1,0xf00f05050fc7cfc0,0xfc0fc0880000f26,0xc5000f26f00f0885,0xcbc9cf9cff0f0fcf,0xe5b1eec6c6c5b5bb,0xd1f8b8bac0774b01,0x777c01c1c1b377cb,0x50f8c077008b8b30,0xf80ffc0772b050f,0xb0adad5377fbd1f8,0x4b003c3ccb04b4b1,0x4b4b00acac004b,0xe0f2b04b4b00acac,0xcdcdfb04b4b50e0f,0xa1fa1f7b01b1b00,0xb2b0fdfd8c01b1b0,0x60df30f30f2d01b1,0x5841df1b1b841df4,0x2b02b0bd0e09d9d,0xe0b5f26fb5f0505,0x50502b02b0a52df,0xf02b2b501af8c00f,0x6c5b5bbcbc0d0df0,0x1e5b1e41f6c]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_6 : List EntM := [([w1,w2,w0,w51,w5,w4],8,2),([w1,w2,w0,w58,w3,w5,w4],8,2),([w1,w2,w0,w58,w5,w4],8,2),([w1,w2,w0,w3,w59,w4],8,2),([w1,w2,w0,w3,w106,w5,w4],8,2),([w1,w2,w0,w3,w64,w4],8,2),([w1,w2,w0,w3,w75,w5,w4],8,2),([w1,w2,w0,w3,w30,w4],8,2),([w1,w2,w0,w3,w76,w5,w4],8,2),([w8,w2,w22,w0,w3,w4],8,2),([w2,w22,w0,w3,w5,w4],8,2),([w2,w6,w0,w3,w5,w26,w4],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_6 : LevelM cap_T cap_d_10_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_6 (decHints cap_H 1734 [0x8b8bac522df774b0,0x1c1be32df77cbd1f,0xb08b8b10f377801c,0x1f80f80ffc70f772,0xadad5841df77fbd,0xc3ccb152df4b4b1b,0xacac804b4b4bf03,0xfe0f2b04b4bcd1df,0xdfb841df4b4b50e0,0x1f826f1b1bbb0cdc,0x2d70f1b1b2b0a1fa,0x841df460df30f30f,0xf09d9d5841df1b1b,0x850bbbb2b088a52d,0xb2b506d6db5f26f8,0xbbcbc0d0df0f70f2,0xe5b41f41f6c6c5b5,0xd1f8b8bac0774b01,0x77c01c1c1b7b77cb,0xf307700b2fb2f307,0xfe6f0772d050f50,0xdad5377fbd1f80f8,0x3c3ccb7b4b4b1b0a,0x4b00acac004b4b00,0xd04b4b00eded004b,0xfb04b4b50e0fe0f2,0x5f7b7b1b1b00cdcd,0x5f7b7b1b1b0005f0,0xf2d7b1b1b0005f0,0x1bc51df880df30f3,0xd0bd0e09d9d57b1b,0xf26f00f050502d02,0x2d02d0b52df0e000,0x5000f26f00f05050,0xbcacfacff0f02d2d,0xb1e73f6c6c5b5bbc,0xbac722df774b01e5,0x1c1b7b77cbd1f8b8,0xb2fb2f10f377801c,0xf80fe6f70f772d0,0xad5c51df77fbd1f8,0xc3ccb7b4b4b1b0ad,0xcac804b4b191df03,0xf2d04b4bdd1df0a,0xbc51df4b4b50e0fe,0xf87b1b1bbb0cdcdf,0xb1b1b332df005f05,0xdf880df30f30f2d7,0xf09d9d57b1b1bc51,0x850bbbb2d088b52d,0xd2d506d6d00f26f8,0xcbcacfacff0f70f2,0xb73f73f6c6c5b5bb,0xbac822df774b01e5,0xbf32df77cbf2f8b8,0xf10fbd77801c1c1,0xfa4ffc3772b050f5,0xd57d0df77fbf2fa4,0xb252df4b4b1b0ada,0xd804b4b72f03c3cc,0xac2b04b4bc3f0ede,0xdfb7d0df4b4b50ac,0xfd8bd1b1b10f0cdc,0xf2d26f1b1b2b0fd,0x1b7d0df230df30f3,0x8bd09d9d57d0df1b,0xbd885010f10f2b08,0xb50d6fdfd6fdf00f,0xcbc0d0df0f26f2b2,0xe5becec6c6c5b5bb,0x8cfac3a4fa4f4b01,0xb3a4fa4fcbf2fe7f,0xc8080f89dff89df1,0xf0f2f0a4fa4f10f8,0xfa4fa4ffcd1fac4d,0x1ef53a4fa4ffbf2,0xf4b4b1b0ae01efae,0x804b4b303c3ccb8c,0xac26f34b4b00eded,0xfe0ffc04b4b30ac,0xcdcdfb8cf4b4b50e,0x3fdfd88c1b1b10f0,0xbfc01b1b7b3cbcb3,0xf30f30fe6fd1f1b1,0xd51df1b1bd51df99,0x10f7c8c88009d9d5,0x10f10ffc0883010f,0xdfd6fdf00f8c8850,0xc7cfcd1fbd030d6f,0x526f53fb34ffb3f,0xcf9cff0fd1ffcfc5,0xeec6c6c5b5bbcbc9,0xc922df774b01e5b1,0xb042df77cb38b8ba,0xf10fbd77801c1c1,0xfa4ffc3772b050f5,0xdad5431df77fb3a4,0xccb352df4b4b1b0a,0xded804b4b0bf03c3,0xacac2b04b4babf0e,0xdcdfb431df4b4b50,0xfdfd8bd1b1bbb0c,0x2f92f2d26f1b1b2b,0xf1b1b431df750df9,0xb088bd09d9d5431d,0x6d00fbd8850bbbb2,0xdb9f26f2b2b506d,0xec6c6c5b5bbcbc0d,0xbac07703f01e5bec,0x1c1c1b477cb38b8,0x7c050f50f10f0778,0x772b08b8b26f077,0xdf77fb380f80ffc,0xb0acac1b0adad5ab,0xa07df0e003f03fc,0x2b0a05df0e0acac8,0x85ffb0acac50acac,0xfdfd801b1bbb085f,0x2b0cbcb7b01b1b00,0xdf30f30f2d01b1b,0xd9d541b1bab0dfab,0x8800880070f0e09,0x6d00f08850bbbb2b,0x502b02b0bd0e06d,0x2b2b50fb26ffb05,0xc5b5bbcbc0d0df0f,0x774b03e5becec6c6,0x77cb38b8bacb22df,0x8fbd77801c1c1b7b,0xffc3772b050f50f2,0x5351df77fb364f64,0xccb7b4b4b1b0adad,0xd804b4b4b1df03c3,0x3f2b04b4bc3f0ede,0xb351df4b4b5063f6,0xb1b1bf22df0cdcdf,0xd7b1b1b2b0fdfd87,0x51df280df05f05f2,0x8bd09d9d57b1b1b3,0xbd885035f35f2b08,0xf2b2b5035f35f00f,0xb5bbcbc0d0df0f26,0x4b01e5becec6c6c5,0xa89df7b8b8bac477,0xc77801c1c05f7b77,0x777c7b50f50f28f8,0x6f3772d01c1c7b7b,0x51df77fb380f80fe,0xb4b4b05f7badad5f,0x4b4b8cf03c3c7b7,0x7b7b4b4b07beded8,0xf2d04b4bc3f03c3c,0xcdfb44b4b50e0fe0,0xf87ba87df07b7bcd,0xba85df07b7b05f05,0x5f7b7b05f05f2d7,0xb07b98f98f57b05f,0x8826f0887b7b70f7,0xf8c885035f35f2d0,0xbbd07b7b35f35f00,0xaf34f7b7b2d7b2d7,0x46f2d2d5057b57b0,0xb5bbcbcacfacff0f,0xe5b6c6cecec6c6c5,0x92fc3f15f15f1b01,0x8c3f8007edf07edf,0x5f15f5015f15fbb0,0xdfc6ddfb9fa30df1,0xdf8b42f4b4b70c6d,0x40f4b4b1b0e5f562,0x4b4bd52df03c3ccb,0x30df4b4b50eded80,0x62df77cb3cdcdfba,0xfbb8c77801c1c1b4,0x5a30df77fb350f50,0xfd88c1b1bbb0adad,0xdf1b1ba30df8bffd,0xf8c88509d9d5a30,0xff721ef1e5b6d6d0,0xa21efaa21eff721e,0xb5b2821ef2821efa,0x7f8ba62df4b4b705,0xc62df4b4b1b0e7fe,0x804b4b54f03c3ccb,0xf04b4ba30df0eded,0xdf4b4b50e7fe7f15,0x5f77cb3cdcdfba30,0xfbb8c77801c1c1b2,0x5ffcf77c3f050f50,0x30df77fb380f80f1,0x88c1b1bbb0adad5a,0xffcf1b1b15f0fdfd,0xdf8bf30f30f07ed,0x9d9d5a30df1b1ba3,0x50bbbb15f088c3f0,0x15f506d6d00f8c88,0xdfc6ddff0ffcf15f,0x1eff721ef5b5bc6d,0xfaa21efaa21eff72,0x1e5b2821ef2821e,0x1efcb32fe7fe7f1b,0x4f332f00f11ef0f1,0xfcf32f0e7fe7f80c,0xe7fe7f15f0662df,0xfe7f8bd1fe5ffcf0,0xb120dfe7fe7f50e7,0x2dfce01efce01eff,0x172df80f80fa2f76,0xf80f32f064f64f1b,0x62df0a4fa4f88c80,0xf80f15fd1fcbf09,0x30dffcfa62dffcf8,0x20df80f80f8bd1fa,0x20df80f80f120df1,0xbbb02eedf2eedf51,0x1b15f0fdfd88c1b1,0x30f30f07edfd1f1b,0xbd1fcbcbe62dffcf,0xb120df120df1b1b8,0x2f09d9d5120df1b1,0xc8800bbbb15f0883,0xf8c8850bbbb8b8,0xfd1f15f15f506d6d,0xbfcfc6ddfc6ddff0,0xe5b5fcf5d1f8b8bf,0x1efaa21efaa21ef1,0x1ef5b5b2821ef282,0x5b5bf721eff72]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := ((cap_d_10_0 ++ (cap_d_10_1 ++ cap_d_10_2)) ++ ((cap_d_10_3 ++ cap_d_10_4) ++ (cap_d_10_5 ++ cap_d_10_6)))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append cap_l_10_0 (LevelM_append cap_l_10_1 cap_l_10_2)) (LevelM_append (LevelM_append cap_l_10_3 cap_l_10_4) (LevelM_append cap_l_10_5 cap_l_10_6)))
set_option maxRecDepth 16384 in
def cap_d_11 : List EntM := [([w23,w1,w2,w0,w3,w5,w4],9,2),([w14,w1,w2,w0,w3,w5,w4],9,2),([w44,w1,w2,w0,w3,w5,w4],9,2),([w62,w1,w2,w0,w3,w5,w4],9,2),([w1,w15,w2,w0,w3,w5,w4],9,2),([w1,w7,w2,w0,w3,w5,w4],9,2),([w1,w7,w2,w0,w5,w4],9,2),([w1,w8,w2,w0,w3,w5,w4],9,2),([w1,w8,w2,w0,w3,w4],9,2),([w1,w2,w6,w0,w3,w5,w4],9,2),([w1,w2,w29,w0,w3,w5,w4],9,2),([w1,w2,w37,w0,w3,w5,w4],9,2),([w1,w2,w0,w17,w3,w5,w4],9,2),([w1,w2,w0,w10,w3,w5,w4],9,2),([w1,w2,w0,w9,w3,w5,w4],9,2),([w1,w2,w0,w9,w3,w4],9,2),([w1,w2,w0,w3,w32,w5,w4],9,2),([w1,w2,w0,w3,w38,w5,w4],9,2),([w1,w2,w0,w3,w12,w5,w4],9,2),([w1,w2,w0,w3,w5,w26,w4],9,2),([w1,w2,w0,w3,w5,w45,w4],9,2),([w1,w2,w0,w3,w5,w20,w4],9,2),([w1,w2,w0,w3,w5,w21,w4],9,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := loopM_ok (cuts := cap_cuts) (D := cap_d_10) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_10 cap_d_11 (decHints cap_H 3530 [0xe2df7cd0f7cd0f7c,0x71f7cae2dfbe1dfa,0xc6bfbd6bf7c71f7c,0xfaaf7cb1f7cb1f7,0x7c21f7c21f7caaf7,0xcaebdfc00dfaebdf,0xf7c0b5df861df7c7,0x56fd0f7c40f40fc5,0x7c40f40f71f7c56f,0xfb1f7c17f17f6bf,0xc38f38faaf7c40f4,0xf21f7c40f40f95f7,0xf90f90fd0f0a8fa8,0xdf086f86fc5f661d,0x47f71f090f90f461,0x90f90f561df047f,0x90f21f0f7ff7fb1f,0x7f77f95fc00df90f,0x71f8cd0fd0ff4f07,0xd0fd0fb1f067f67f,0xf0af48f48feafd1f,0xfc00dfd0fd0fc00d,0x1f761df008f08f21,0xf0f4ff4fb1f071f7,0xfafc00df71f71f21,0xb1fb1f21f0f8ff8f,0xefb8fb8f0cfc00df,0xfc6fb6fb6f3e8421,0xf7c90f7c1e91fc6,0xef1c1df2a11ef7c9,0x7c71f7c71f7c2a11,0x7c2201efbd2201ef,0xf22edf7cb1f7cb1f,0x5f7c95f7c22edf70,0x7c21f690df21f7c9,0xdfe8f7c40f40f90f,0x71df7c7cd78df071,0xf40f71f7c9e2df1,0x1f7c17f17f6bf7c4,0xf38faaf7c40f40fb,0xf7c40f40f95f7c38,0x3df961dfa8fa8f21,0xc5fc61df90f90f32,0xf90fa61df386f86f,0x47f47f71fe61df90,0xfd1f90f90fb61df3,0x21f810dff7ff7fb1,0x7f95f690df90f90f,0xdfc5fc5ff4f377f7,0xb25dfb25df71ff61,0xeafd1fc5fc5fb1f3,0xf810df9b6df9b6df,0xf690dfc5fc5f690d,0x1fd61df308f08f21,0xf4ff4fb1fd1f71f7,0xdf71f71f21f810df,0x10dff8ff8ffaf690,0xcfd1fb1fb1f21f8,0x6f3e8421efb8fb8f,0xc1e91fc6fc6fb6fb,0xdfe8f7c90f7c90f7,0xd0f7cd0f7ce8f7c1,0xf7c67ffe1df67f7c,0xf70faaf7cb1f7cb1,0xaf7c21f7c21f7caa,0xf90f7cfaf1c0dff,0x8f771dfe8f7c40f4,0xf7c40f40fc5f7ce,0x2dfbd7c7c56f56fd,0xf7c40f40fb1f7cb6,0x40f95f7c38f38faa,0xf0a8fa8f21f7c40f,0xc5f571df90f90fd0,0xf90f371df086f86f,0x1df047f47f71f090,0xff7fb1f090f90f47,0xc0df90f90f21f0f7,0xff4f077f77f95f1,0x67f67f71fbdd0fd,0xfeafd1fd0fd0fb1f,0xf1c0dfb20df48f48,0x8f21f1c0dfd0fd0,0x71f71f671df008f,0x71f21f0f4ff4fb1f,0xf0f8ff8ffafbd71f,0x8f0cfd1fb1fb1f21,0xfb6f3e8421efb8fb,0xf7c1e91fc6fc6fb6,0xc1dfe8f7c90f7c90,0x7cd0f7cd0f7ce8fc,0x71f7c48f2f1df48f,0xc6bfbd6bf7c71f7c,0xdf0cf7c21f7c21f7,0xf40f90f7c0cfcd0,0x5f7ca5fa5fe8f7c4,0xf56fd0f7c40f40fc,0xf7c40f40f71f7c56,0xf70f7c7c17f17f6b,0xf7c40f40f95f7c24,0xf90fd0f0a8fa8f21,0x86f86fc5f971df90,0x71f090f90f871df0,0x90f90fc3f047f47f,0xf21f0f7ff7fb1f0,0xf77f95fcd0df90f9,0x1f8cd0fd0ff4f077,0xfd0fb1f067f67f7,0xdf48f48feaf70fd,0xdfd0fd0fcd0dfbd,0xfc3f008f08f21fcd,0xf4ff4fb1f071f71,0x8ffaf8c71f71f21f,0xfb1fb1f21f0f8ff,0x91f91fb8fb8f0cf7,0xfb6f91f91fc7fc7f,0x7c01e91fc6fc6fb6,0xc1dfe71df40f40f,0x40f40f90f0a5fa5f,0xdfa5fa5fe8ff71df,0xdf40f40f323df961,0x71f056f56fd0f081,0x7f17f6bf8c40f40f,0xaf32f40f40fb1f01,0xf95f720df38f38fa,0xa8f21fbe0df40f40,0xf4fb71dff4f0a8f,0xfc3fb1f071fbd71f,0x21f0eaf70feaf0b1,0xdf95fbe0df21f0af,0x381df181df95fbe0,0xc71df08e2df481df,0x47f47f71f090f90f,0xb1f090f90fd71df0,0x90f90f21f0f7ff7f,0xf077f77f95fbe0df,0x67f71f8cd0fd0ff4,0x32fd0fd0fb1f067f,0xdf720df48f48feaf,0x1fbe0dfd0fd0fbe0,0x71f281df008f08f2,0x1f0f4ff4fb1f071f,0xff8ffaf8c71f71f2,0xf32fb1fb1f21f0f8,0xefc7fc7fb8fb8f0c,0xf7c01e91f5e5321,0xa5fa5f6c1df340f4,0xff81df40f40f90f0,0xfc5f3a5fa5f4a1d,0xf56fd0f391df40f4,0xbd40f40f371df056,0xfb1f017f17fc91df,0xf38f38faaf340f40,0xd01df40f40f95f4b,0x1dfd0f0a8fa8f21f,0x1df65f591dfd0fb7,0xdfc3f781df065fff,0x1f0b1f70fb1f0a81,0xfddfd01df21f0af2,0xfd0f02fddfd01df2,0x86fc5f791df90f90,0xba2dfbdd91df086f,0xb1f090f90fb81df0,0x90f90f21f0f7ff7f,0xf077f77f95fd01df,0x91dfbdd0fd0f191d,0xfd0fb1f067f67fe,0x4bf48f48feaf32fd,0xd01dfd0fd0fd01df,0xf991df008f08f21f,0x1dfb1f0b91dfa91d,0xd21f4bf21f0b1f3a,0xf007bdfd01dffafb,0x8f0cf32fb1fb1f21,0x5221efc7fc7fb8fb,0x1fc6fc6fb6fb6f1e,0xf40f71f361df1e9,0xfa5fa5f6bfe81df4,0x1df40f40f90f461d,0x1dfa5fa5f5a1df09,0x491df40f40fc5fa6,0x1f871df56f56fd0f,0xfaaff91df40f40fb,0xf40f95f4bf38f38,0xfa8fa8f21fd01df4,0x1dff4ff4fd0fa71d,0x881df71f71f65f69,0xa1df71f71f981df,0xf21f4bff4ff4fb1f,0xf2fddfd01df71f71,0x90fd0fc71dff8ff8,0x6f86fc5f891df90f,0xf90fd81dfc81df8,0xff7ff7fb1f1a1df9,0xd01df90f90f21f4b,0x1f291df77f77f95f,0xfeaf2a1dfd0fd0fb,0xd0fd01df4bf48f48,0x8f08f21fd01dfd0f,0x1dfb1fb1f21f4bf0,0x7fc7fb8fb8f0cfd0,0xfb6fb6f1e5221efc,0xdf340f40f7c01e91,0xf90f0122dfc3fbc1,0xf9b1df9a1df40f40,0xf40f40fc5f3a5fa5,0x1f056f56fd0fca1d,0xf17f6bf8c40f40f7,0xf70f40f40fc3f017,0x95fabf38f38f5b1d,0x8f21f631df40f40f,0x3fd0fc3fd0f0a8fa,0x9b6df402df9b6dfc,0xbdf4f071fc3f71f0,0xc3f21f0af21f0f4f,0x9bfdf631df9bfdf,0x5ffa1df90f90fd0f,0x90fc81df086f86fc,0xdf047f47f71f090f,0xf21f03b2df70f6b1,0x77f95f631df90f90,0xf8cd0fd0ff4f077f,0xfd0fc3f067f67f71,0x48f48f7b1df70fd0,0xdfd0fd0f631dfabf,0xc3f008f08f21f631,0xff4f8b1df071f71f,0xaf8c71f71f21f0f4,0x1fabf21f0f8ff8ff,0x7bdf631df0cf70f2,0xfb6f1e91fc7fc7f8,0xc3f1e91fc6fc6fb6,0xaf8a1df40f40fb1f,0x90f561dfdf4dfaba,0xab1dfaa1df40f40f,0xfc5fb61dfa5fa5f,0x56f56fd0f13f40f4,0xdf40f40f71f471df,0xfabf17f17f6bf1b1,0x21f631df40f40f95,0xfb1fd0fc3fa8fa8f,0xfeaf9b6dfea1dfb1,0x71fa81df71fc3fea,0xfabfb1fb1ff4f72f,0xfdf631dfb1fb1f21,0xd0fd71dfb8fb8f9b,0x6fc5f0b1df90f90f,0xfd81dfb81df86f8,0x47f47f71f0bf90f9,0x31df90f90f21fabf,0xfba1df77f77f95f6,0x71f4b1dfd0fd0ff4,0xf631dfabf67f67f,0xf08f21f631dfd0fd,0xdf71f71f21fabf08,0xfc7ff8ff8ffaf631,0xc6fb6fb6f1e91fc7,0x1df7c7c91f91fc6f,0x71dfc5f7c0b5df86,0xfa5fd0ffc1dfc5f0,0xf71f771df71f7ca5,0xf7ca5fa5f6bf4d1d,0xaaf8d1dfa5fa5fb1,0xa5f95f7cdf4dfd7f,0xc30df21fc30dfa5f,0x8fe8fd0ff71df21f,0xf2a11efc5f0d1dfe,0xf091dff81df2a11e,0x1f5d1df5a1df4a1d,0xa1df9a1dfe8fe8f7,0x9d1dfab1df9b1dfa,0xf21f6afe8fe8fb1f,0x1ef95fc30dfe8fe8,0xdfeb1dfe901efe90,0x1df323dffb1df323,0x1dfd0fc02dfd0f1d,0xc1df4c1df3c1df2c,0xdf71fbd71f6d1df5,0xac1dfc3f9c1df8c1,0xdf6afb1f70fb1f6,0xfc30dfc00df0afc3,0xfdc1df21fc30df21,0x71f7d1dfd0fd0ff4,0xfb1fec1df67f67f,0xf48feafbd1dfd0fd,0xd0fd0fc30df6af48,0xdf08f08f21fc30df,0xdf71f71f3d1df2d1,0xf6aff4ff4fb1fcd1,0xfafc30df71f71f21,0xfb1f21f6aff8ff8f,0xb8fb8f0cfc30dfb1,0x6fb6f1e91fc7fc7f,0x90f01e91fc6fc6fb,0x5fe8fdc1df40f40f,0xdf340f40f7c0a5fa,0x5f3035df035dfee1,0xfd0fdd1df40f40fc,0xd40f40ff4f056f56,0xfb1f017f17f6bfb,0xf338f38faaf340f4,0x21fa41df40f40f95,0xf90fb71df0a8fa8f,0x9df149dfef1df090,0xd1df90f90fd0f014,0x191df086f86fc5fe,0x47f47ff4f090f90f,0xb1f090f90fba1df0,0x90f90f21f0f7ff7f,0xf077f77f95fa41df,0xf70feaf0b1fc3fb1,0x41df21f0af21f0ea,0x6fbdfafa41dffafa,0xfd0fb1f0b23dfbdf,0xdf48f48feaf32fd0,0xdfd0fd0fa41dfd70,0xf0b008f08f21fa41,0x4ff4fb1f01e1df39,0xfafbdf4ff4f21f0f,0xb1fb1f21f0f8ff8f,0xfc7fb8fb8f0cf32f,0x3e5521ef91f91fc7,0xf40f40f90f01e91f,0x7c0a5fa5fe8fec1d,0x37df1f1df340f40f,0x40f40fc5f3837df8,0xf056f56fd0f5e1df,0x17f6bf8c40f40f71,0x70f40f40fb1f017f,0x40f95f338f38faaf,0x8fa8f21f551df40f,0x2df090f90fc3f0a,0xfd0f0937df937df3,0x86fc5f6e1df90f90,0x90f90f291df086f,0x90fc3f047f47f71f,0x1f0f7ff7fb1f090f,0xf95f551df90f90f2,0x71fc3f71f077f77,0x21f01efdfbd1efdf,0x51df0cfc3f21f0af,0x8cd0fd0ff4f00cf5,0xe1df70f67f67f71f,0xdf480df333df70f7,0x1f551dfd0fd0f551,0x1f71fc3f008f08f2,0xf21f0f4ff4fb1f07,0xf8ff8ffaf8c71f71,0xcf70fb1fb1f21f0,0xe91fc7fc7fb8fb8f,0x91fc6fc6fb6fb6f1,0x1df56f56f90f7c1e,0xf7c7ca5fa5fe8ffc,0x6f71f7c9e2df171d,0x35df6bf5f1df56f5,0x6f56fb1f7c035df0,0xdf837dfaaf7f1df5,0xdf56f56f95f7c837,0x82bdf2a0df21f2a0,0x7b90f90fd0f081df,0x581df86f86fae2df,0x2df7b90f90f681df,0x1df391df86f86fc0,0x71f6f1df90f90f49,0xf13fca1df47f47f,0xff7fb1f8f1df90f9,0x90f90f21f220dff7,0xdf77f77f95f2a0df,0x1f7bd0fd0ff4fdd1,0xfb1f5e1df67f67f7,0x48f48feaf7bd0fd0,0xd0fd0f2a0df220df,0xf86adf2a0df21f7b,0xf7bf4f83ff4fce1d,0xfb1f0f1df71fbd71,0xaaf70faaf7bb1fc3,0xdf0af2a0df220df,0xf21f2a0df21f7bc0,0x1df71f71f4f1df33,0x220dff4ff4fb1f9f,0xaf2a0df71f71f21f,0xf21f220dff8ff8ff,0xb8f0cf2a0dfb1fb1,0xf91f91fc7fc7fb8f,0xf1e91fc6fc6f1eb6,0x1df40f40f86f661d,0xdfa5fa5f2a11ef0d,0xdf7b40f40fc5fc61,0x7c271df56f56fae2,0x56fc02df7b40f40f,0xf40f71f571df56f,0xf17f17f6bf702df4,0x2df40f40fb1f971d,0x10df38f38faaf90,0x1f4f0df40f40f95f,0x81df181dfa8fa8f2,0x791df8e2df481df3,0x802df86f86f891df,0x1df149df149df71f,0x2df86f86f0b1dffa,0xf937df937dfb1fa0,0xdf86f86f21f010d,0x611ef1611ef95f4f,0xbc5fc5ff4fed1df1,0xf6e1df65f65f71f7,0x6dfeaf7bc5fc5fb1,0xf0df010df9b6df9b,0xf0df21f7bc5fc5f4,0xbf1dfaf1df9aadf4,0xd71f7bdf1dfcf1df,0x3f102df002df71fb,0x1f70fb1f7b202dfc,0xdf0af4f0df010dfb,0x21f4f0df21f7bc00,0x71f71f602df502df,0xdff4ff4fb1fb02df,0xf0df71f71f21f010,0xf010dff8ff8ffaf4,0xcf4f0dfb1fb1f21,0xf91fc7fc7fb8fb8f,0x91fc6fc6f1eb6f91,0xd1df40f40f90f01e,0xfc5f3a5fa5fe8f2,0x56f56fd0f33f40f4,0xfb12df340f40f7c0,0x40f71f0b78dfb78d,0x17f17f312dfbd40f,0x2df70f40f40fc3f0,0x95f610df38f38f01,0x8f21fe51df40f40f,0xdf90f90fd0f0a8fa,0xc3f086f86fc5f502,0xfe8fd12df090f90f,0xf090f90fa91df0e8,0xf90fc3f047f47f71,0xf0f7ff7f112df090,0x95fe51df90f90f21,0xd0fd0fc3f077f77f,0x8df088dff12df26f,0x1fbdd0fd0f39f008,0xfd0fc3f067f67f7,0xf48f48f212df70fd,0xfd0fd0fe51df610d,0x1f008f08f21fe51d,0x811ef26f21f0af2,0xfbd00811efe51df,0x71f71f21f09b5df7,0x7bdfe51dffafbd,0xcf70f21f610df21f,0x7fc7f87bdfe51df0,0x91fb6fb6f91f91fc,0xdf1e91fc6fc6f91f,0xd1df40f40f90f761,0xfd61dfa5fa5fe8f3,0xd0f4f1df40f40fc5,0xf40fb1fc3f56f56f,0xfb78dfaafd02df40,0xf40f71f671dfb78d,0xf17f17f412dfbd40,0x1df40f40f95f610d,0x281dfa8fa8f21fe5,0x5f602df90f90fd0f,0xfa81dfc3f86f86fc,0xe8fb1fe02df90f90,0x90fb91df991dfe8f,0xdf47f47f71fbd90f,0x51df90f90f21f610,0xb1fc3f77f77f95fe,0xdfeaff02dfd0fd0f,0xf1e1df0b088df088,0x67f67f71fbdd0fd0,0xd0fd0fe51df610df,0xdf08f08f21fe51df,0x51dfb1fb1f21f610,0xdfb8fb8f0811efe,0xfafbd71f71f21f61,0xc7fc7f07bdfe51df,0xf91fb6fb6f91f91f,0x7c91f91fc6fc6f91,0x8f4d1df17f17f90f,0xf17fc5f7ca5fa5fe,0xf035dfd0f5f1df17,0xcb62dfbd7c7c035d,0xdfaaf317f17fb1f7,0x17f95f7cb78dfb78,0xb8cdf21f6c0df17f,0x90f90fd0f8cb8cdf,0xbd86f86fc5f702df,0x6bfbd90f90fc91df,0x90f6a1dfbd47f47f,0xf8c47f47fbdbd90f,0xfb1f8c90f90f1b1d,0x90f90f21f8cf7ff7,0xbd77f77f95f6c0df,0x201efbdd0fd0f6bf,0x5f3e1dfbd67f67f2,0x8cd0fd0fbdbdc5fc,0xafc40dfd0fd0fb1f,0xc0dff20df48f48fe,0xf21f6c0dfd0fd0f6,0xdf312dfbdbd08f08,0xbd6bf6bfb1fbd412,0xdffafbd6bf6bf21f,0xac3fbdbde1fdfe1f,0xf95fbdb1fbdb1fbd,0xc21fbd21fbd95f0a,0xfc40dfb1fb1f21f8,0x1fc7fc7fb8fb8f0c,0xf1ec6fb6fb6f91f9,0xdf40f40f47f01e91,0x61dfa5fa5fe8f5d1,0xf6f1df40f40fc5fe,0xf40f71f056f56fd0,0x7c017f17f6bfbd40,0x17f17fbdbd40f40f,0xaaf32f40f40fb1f0,0xf95f550df38f38f,0xfa8f21f031df40f4,0x2df47f47fd0f0a8,0xf0149df149dfc5f8,0xf0bf0ba2dfbdd91d,0xe8fe8fb1f047f47,0x5f031df47f47f21f,0xff4f0bccdfbccdf9,0x67f67f71fbdd0fd0,0xbdbdd0fd0f4e1df0,0xd0fd0fb1f0c5fc5f,0x50df48f48feaf32f,0x31dfd0fd0f031df5,0x71fbd008f08f21f0,0x1f0f4ff4fb1f071f,0xff8ffafbd71f71f2,0x1f0c12dfc3fbd0f8,0x21f0af21f0b1fbdb,0x1f21f095fbd95fbd,0xb8fb8f0cf32fb1fb,0xfb6f91f91fc7fc7f,0xf8c1e91f1ec6fb6,0xfe8f7d1df40f40f9,0xfb25dff61dfa5fa5,0x56f56f67f7b40f40,0x1efbd40f40f71fbd,0x40f7cbd17f17f220,0xf8c56f56fbd7b40f,0x8faaf26f40f40fb1,0xf40f95f080df38f3,0xa8fa8f21f051df40,0x65f7b90f90f67f8c,0x90fe91dfbd86f86f,0xbd47f47f71fbd90f,0xfbd7b90f90f7a1df,0xf90f4b1df8c86f86,0xf8cf7ff7fb1f8c90,0x95f051df90f90f21,0x3dfbdf6fbd77f77f,0xf7b67f67fb1f8cb2,0x80df088df088dfea,0x1f7b67f67f051df0,0xfbdbdb4ddfb4ddf2,0xf1efdfb1fbd71f71,0xd71f71f21fbd1efd,0xbd1efdf1efdffafb,0xdb1f7be12dfc3fbd,0xc00df0afbdbdb1fb,0xf21f8c21fbd21f7b,0x8fb8f0cf26fb1fb1,0xb6f91f91fc7fc7fb,0xf7c1e91f1ec6fb6f,0xe8f8d1df38f38f90,0x38fc5f7cd78dfd7f,0x837dfd0f7f1df38f,0x38f38f71f7c837df,0x7cb78dfb78df6bf3,0x38f95f7c24f70f7c,0x39edf21ffd0df38f,0xf90fd0f32f39edf,0x386f86fc5f902df9,0x1f32f90f90ff91df,0xf5b1df70f47f47f7,0x7ff7faaf70f90f90,0xf90f90fbb1df70ff,0x120dff7ff7f70f70,0x5ffd0df90f90f21f,0xfd0ff4f377f77f9,0x70f67f67f71f26fd,0x2edf70fd0fd0faaf,0xf8e1df70f48f48f2,0xfd0f70f70fc5fc5,0xfd0ffd0df120dfd,0xf08f08f21ffd0dfd,0x70f71f71f012df70,0x12df70ff4ff4faaf,0xff4fbd70f71f71f5,0xf26f71f71f21f3f4,0xaf21f70ff8ff8ffa,0xfe1ddf0cf70faafa,0x95f0af95f70fe1dd,0xfc7f21f70f21f70f,0x6fb6fb6f91f91fc7,0xc7fc7f91f91fc6fc,0x40f40ff7f091f91f,0x1fa5fa5fe8f9d1df,0xf8f1df40f40fc5fd,0xf40f71f056f56fd0,0x1f017f17f6bf8c40,0x38faaf70f40f40fb,0xf70f40f40f7c038f,0xf95fd1fa5fa5f70,0xfa8f21f441df40f4,0x2dff7ff7fd0f0a8,0xf0937df937dfc5fa,0x8f71f0f7ff7f1a1d,0x2df70f6b1df0e8fe,0x41dff7ff7f21f03b,0xf03dedf3dedf95f4,0x67f71f8cd0fd0ff4,0x70fd0fd0fb1f067f,0xf9e1df048f48feaf,0x5fc5f70f70fd0fd0,0xfd0f441df360dfc,0x8f08f21f441dfd,0xfb1f071f71f112df,0xdf70f612df0f4ff4,0x21f071f71fbd0712,0x8ff8ffaf8c71f71f,0xcf70fb1fb1f21f0f,0x1f0af21f0b8fb8f0,0xc7f95f70f95f70f2,0xfb6fb6f91f91fc7f,0x90fd1f3e91fc6fc6,0x5fe8fbd1df40f40f,0xf40f9b6dfd1fa5fa,0xd1f56f56f48f7b40,0xbfc40df40f40f71f,0x40feaf70f17f17f6,0x8f38f22edf70f40f,0xf7b40f40f7c70f3,0x40f95fd1f56f56f7,0x8fa8f21f851df40f,0xf7b90f90f48f32fa,0x1df32f86f86f9b6d,0x7f71f32f90f90f2a,0xf90f7b1df70f47f4,0xff7ff7feaf70f90,0xf7b90f90fcb1df7,0x90f21f32f86f86f7,0x7f77f95f851df90f,0xf7b48f48ff4f32f7,0xf70f088df088df71,0x80df333df70f7e1d,0x1f7b48f48f851df6,0xdf70f35fdf35fdf2,0xfeaf70f71f71f212,0x70f812df70ff4ff4,0xf71f71fbd7b912df,0xaf26f71f71f21f32,0xeaf21f70ff8ff8ff,0xdf1eddf0cf70feaf,0xdf0af70f70f1ed,0xfc7f21f70f21f7bc,0x6fb6fb6f91f91fc7,0xb6fb6f91f91fc6fc,0x40f40f90f091f91f,0x1fa5fa5fe8fcd1df,0xf9f1df40f40fc5fd,0xf40ff4f056f56fd0,0x1f017f17f6bfbd40,0x38faaf70f40f40fb,0xbdbd40f40f7c038f,0xf40f95fd1f17f17f,0xa8fa8f21f061df40,0xfb02df90f90fd0f0,0xf3a1df086f86fc5,0xf047f47ff4f090f9,0x7fb1f090f90f8b1d,0x90f90fdb1df0f7ff,0x90f21f047f47fbd0,0x7f77f95f061df90f,0xfdfbdd0fd0ff4f07,0xfd0fb1f067f67f1e,0xf048f48feaf70fd0,0xf67fbdbdd0fd0f18,0xfd0f061dfb80df67,0x8f08f21f061dfd0,0xf21f09b5df70fbd0,0xf8ff8ffafbdf4ff4,0xcf70fb1fb1f21f0,0x21f0af21f0b8fb8f,0xc7fc7ffafbdfafbd,0xfc6fb6fb6f91f91f,0x1fc6fc6f91f91fc6,37369]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := loopM_ok (cuts := cap_cuts) (D := cap_d_11) (CH := cap_CH) cap_T64 cap_raw cap_cuts_ok cap_l_11 cap_d_12 (decHints cap_H 130 [0xfab1dfaf1df361df,0xdf5d7dfc61dfab1d,0x2df461df905df905,0x61dfab1dfab1df00,0xf72dff72dffb1dff,0xfab1df005df561df,0xdf556df371dfab1d,0x4df661df2c3df2c3,0x71dfab1dfab1df41,0xac5dfac5df554df6,0xfab1df00bdfc00df,0xdffbadf7e0dfab1d,0x1df761dfad9dfad9,0x71dfaf1dfaf1dffb,0x82df082df002df0,0xfaf1df961df861df,0xdf005df471dfaf1d,0x1dfa61df204df204,0x71dfaf1dfaf1dfb6,0xa06dfa06df414df7,0xfaf1dffbadfc00df,0xdf00bdf7e0dfaf1d,0x6dfd61dfa1adfa1a,0x71dffb1dffb1df41,0x7c3df7c3df005df5,0xffb1df414dfe61df,0xdf815df871dffb1d,0xdfc00dffc5dffc5,0xe0dffb1dffb1df7e,0xa9adfa9adffbadf7,0xf005df271df171df,0xdf414df971df005d,0xadfc00df416df416,0xe0df005df005dffb,0x43edf43edf7ccdf7,0xf414dffbadfc00df,0xdffcedf7e0df414d,0xef0811ef43cdf43c,0xb711efb711ef0811,0x11ef1911ef1911ef,0x1eb711ef3811ef38]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 3674654713160031774
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.and, [4,1]⟩, ⟨.not, [0]⟩, ⟨.and, [7,3]⟩, ⟨.not, [9]⟩, ⟨.or, [2,6]⟩, ⟨.and, [11,10]⟩, ⟨.and, [3,8]⟩, ⟨.and, [2,6]⟩, ⟨.or, [13,5]⟩, ⟨.not, [14]⟩, ⟨.or, [15,16]⟩, ⟨.and, [12,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 1) (p1 := 5) (p2 := 37) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_127046__k13_aux

theorem PEqualNP.Outside.V_meta_127046__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674654713160031774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674654713160031774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127046__k13_aux.upper, PEqualNP.Outside.V_meta_127046__k13_aux.lower⟩
