import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127634__k13_aux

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
def autoK (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then pairK T m (c / 64) (c % 64) kid else chainK T m (c - 4096) kid)
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || autoK T CP kid m then checkKids T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH CP ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH CP (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH CP e hs with
    | none => false
    | some hs' => loopM T cuts D CH CP es hs'
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || autoK T CP x.1 x.2.2) = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : (Nat.blt (k + 1) kid.length || autoK T CP kid m)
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
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || autoK T CP kid m) = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact chainK_ok hc n run
      · rw [hb] at hc; exact pairK_ok hc n run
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

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH CP e hs = some r) : DeadN T e := by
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
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH CP D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH CP e hs with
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
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xeeeeeeeeeeeeeeee
def w7 : Nat := 0xfff0fff0fff0fff0
def w8 : Nat := 0xff000000ff0000
def w9 : Nat := 0xffeeffeeffeeffee
def w10 : Nat := 0xcccccccc00000000
def w11 : Nat := 0xfffff0f0fffff0f0
def w12 : Nat := 0x33333333ffffffff
def w13 : Nat := 0x11ff11ff11ff11ff
def w14 : Nat := 0xf0f00000f0f0000
def w15 : Nat := 0xee00ee00ee00ee00
def w16 : Nat := 0xffffff00ffffff00
def w17 : Nat := 0xa0a0aaaaa0a0aaaa
def w18 : Nat := 0xffccffccffccffcc
def w19 : Nat := 0xaaa0aaa0aaa0aaa0
def w20 : Nat := 0xffffccccffffcccc
def w21 : Nat := 0xffffffffff00ff00
def w22 : Nat := 0xff000000ff000000
def w23 : Nat := 0xf0f0f000f0f0f000
def w24 : Nat := 0xf0f00000f0f0
def w25 : Nat := 0xf0f0f0f0f000f000
def w26 : Nat := 0xf0000000f0000
def w27 : Nat := 0xfff00000fff0
def w28 : Nat := 0xccc0ccc0ccc0ccc0
def w29 : Nat := 0xfffffff0fffffff0
def w30 : Nat := 0xffff000000000000
def w31 : Nat := 0xff000000ff00
def w32 : Nat := 0xfff00000fff00000
def w33 : Nat := 0xaaaaaaa0aaaaaaa0
def w34 : Nat := 0xffff0000ff000000
def w35 : Nat := 0xff00f000ff00f0
def w36 : Nat := 0xfcf0fcf0fcf0fcf0
def w37 : Nat := 0xffffff00ff00ff00
def w38 : Nat := 0xf0f0f000f000f000
def w39 : Nat := 0x3330333033303330
def w40 : Nat := 0xff00fff0ff00fff0
def w41 : Nat := 0xcccccc00cccccc00
def w42 : Nat := 0xffffeeeeffffeeee
def w43 : Nat := 0xf0f0f000f0f0f00
def w44 : Nat := 0xff0fff00ff0fff00
def w45 : Nat := 0xaaa0aaaaaaa0aaaa
def w46 : Nat := 0xcc00cc00cc00cc00
def w47 : Nat := 0xffffffffeeeeeeee
def w48 : Nat := 0xf000f000f000f00
def w49 : Nat := 0xc0c0ccccc0c0cccc
def w50 : Nat := 0xffff0000eeee0000
def w51 : Nat := 0xfff0f0f0fff0f0f0
def w52 : Nat := 0xcccccc00cccccc
def w53 : Nat := 0xcc00cc00cc00cc
def w54 : Nat := 0xf0f00000f0f00000
def w55 : Nat := 0x11ee11ee11ee11ee
def w56 : Nat := 0x33223322ffeeffee
def w57 : Nat := 0xfffffcfcfffffcfc
def w58 : Nat := 0xaaaaaa00aaaaaa
def w59 : Nat := 0xf0fff0f0f0fff0f0
def w60 : Nat := 0xff00ff0000000000
def w61 : Nat := 0xffffff00ffffff
def w62 : Nat := 0xf000f000f000f0
def w63 : Nat := 0xffffcccc00000000
def w64 : Nat := 0xa8a0a8a0a8a0a8a0
def w65 : Nat := 0xffffffffcccccccc
def w66 : Nat := 0xeeeeee00eeeeee
def w67 : Nat := 0xffccffccff00ff00
def w68 : Nat := 0xfff0ff00fff0ff00
def w69 : Nat := 0x3333330033333300
def w70 : Nat := 0xffff0f00ffff0f00
def w71 : Nat := 0xcfcfcccccfcfcccc
def w72 : Nat := 0xffccffcc00000000
def w73 : Nat := 0xeeee0000eeee0000
def w74 : Nat := 0xeeeeeeee00000000
def w75 : Nat := 0xffffeeeeeeeeeeee
def w76 : Nat := 0xf0f0c0c0f0f0c0c
def w77 : Nat := 0x8880888088808880
def w78 : Nat := 0xa0aaaa00a0aaaa
def w79 : Nat := 0xf0ff0f00f0ff0f0
def w80 : Nat := 0xff0f0000ff0f0000
def w81 : Nat := 0xf0f0fff0f0f0fff0
def w82 : Nat := 0xffffffffee00ee00
def w83 : Nat := 0xee00ee00ee00ee
def w84 : Nat := 0xffff0000ee000000
def w85 : Nat := 0xf0f0c0c0f0f0c0c0
def w86 : Nat := 0x88aaaa0088aaaa
def w87 : Nat := 0xfcf00000fcf00000
def w88 : Nat := 0xccccccc0ccccccc0
def w89 : Nat := 0xff330000ff330000
def w90 : Nat := 0xa0a0aaa0a0a0aaa0
def w91 : Nat := 0xffff00ccffff00cc
def w92 : Nat := 0xffff0000ffff00
def w93 : Nat := 0xcccc0000cccc0000
def w94 : Nat := 0xffffffffffff0000
def w95 : Nat := 0xff00ee00ff00ee00
def w96 : Nat := 0xffffffffffeeffee
def w97 : Nat := 0xff11ff00ff11ff
def w98 : Nat := 0xf0f0f0f0f0e0f0e0
def w99 : Nat := 0xf000f000f000f000
def w100 : Nat := 0xafafaeaeafafaeae
def w101 : Nat := 0x5050505050505050
def w102 : Nat := 0xfafafafafafafafa
def w103 : Nat := 0xaaa00000aaa0
def w104 : Nat := 0xf0ff0000f0ff0000
def w105 : Nat := 0xfcf00000fcf0
def w106 : Nat := 0x2220222022202220
def w107 : Nat := 0xccc0ccccccc0cccc
def w108 : Nat := 0xff00f000ff00f000
def w109 : Nat := 0xcccc0000cccc
def w110 : Nat := 0xeeeeeeeeaaaaaaaa
def w111 : Nat := 0xeeeeee00eeeeee00
def w112 : Nat := 0xffee0000ffee0000
def w113 : Nat := 0xffeeeeeeffeeeeee
def w114 : Nat := 0xffff0000ffee0000
def w115 : Nat := 0x33333333eeeeeeee
def w116 : Nat := 0x3300330033003300
def w117 : Nat := 0xfcfcfcfcfcfcfcfc
def w118 : Nat := 0x303000003030
def w119 : Nat := 0xfffff000fffff0
def w120 : Nat := 0x30f0000030f0000
def w121 : Nat := 0xffff00f0ffff00f0
def w122 : Nat := 0xf0f0fcfcf0f0fcfc
def w123 : Nat := 0xf0000000f0
def w124 : Nat := 0xf000f0f0f000f0f0
def w125 : Nat := 0xf000ff00f000ff00
def w126 : Nat := 0xf0000000f000000
def w127 : Nat := 0x8080888880808888
def w128 : Nat := 0xffcc0000ffcc0000
def w129 : Nat := 0xffffffccffffffcc
def w130 : Nat := 0xffffffffffccffcc
def w131 : Nat := 0xffaaaaaaffaaaaaa
def w132 : Nat := 0x30303030f0f0f0f0
def w133 : Nat := 0x33003300ff00ff00
def w134 : Nat := 0xf0f0f0c0f0f0f0c0
def w135 : Nat := 0xf0f0f0f0f0c0f0c0
def w136 : Nat := 0xffffffccff00ff00
def w137 : Nat := 0xffeeff00ffeeff00
def w138 : Nat := 0xffeeffee00000000
def w139 : Nat := 0xffeeffeeff00ff00
def w140 : Nat := 0x1100110011001100
def w141 : Nat := 0x11ff11ff00000000
def w142 : Nat := 0xf0f0f0c0f000f000
def w143 : Nat := 0xffffee00ee00ee00
def w144 : Nat := 0xffffffeeffeeffee
def w145 : Nat := 0xf0f0f0e0f0e0f0e0
def w146 : Nat := 0xfc00fc00fc00fc
def w147 : Nat := 0xfc00fc00fc00fc00
def w148 : Nat := 0x5550555055505550
def w149 : Nat := 0xaaaababaaaaababa
def w150 : Nat := 0xf0f3c3c0f0f3c3c
def w151 : Nat := 0xfafac8c8fafac8c8
def w152 : Nat := 0xffff5050ffff5050
def w153 : Nat := 0xff000f00ff000f00
def w154 : Nat := 0xff303330ff303330
def w155 : Nat := 0xfff0f000fff0f0
def w156 : Nat := 0xff00f0f0ff00f0f0
def w157 : Nat := 0xc0cccc00c0cccc
def w158 : Nat := 0xcc0ccc00cc0ccc
def w159 : Nat := 0xaaa00000aaa00000
def w160 : Nat := 0x3030333030303330
def w161 : Nat := 0x3333333033333330
def w162 : Nat := 0x33ff30f033ff30f0
def w163 : Nat := 0xffffaaa0ffffaaa0
def w164 : Nat := 0xc0ccccccc0cccccc
def w165 : Nat := 0xfff00f00fff00f00
def w166 : Nat := 0xcccfcccccccfcccc
def w167 : Nat := 0xa8a0aaaaa8a0aaaa
def w168 : Nat := 0xaaaaa8a0aaaaa8a0
def w169 : Nat := 0xffffcc00ffffcc00
def w170 : Nat := 0xfcfcf0f0fcfcf0f0
def w171 : Nat := 0xfffffcf0fffffcf0
def w172 : Nat := 0xf0000000f00
def w173 : Nat := 0xf0000000f00000
def w174 : Nat := 0xf0fcf0fcf0fcf0fc
def w175 : Nat := 0xc0c00000c0c0000
def w176 : Nat := 0x33ff000033ff0000
def w177 : Nat := 0xa0a00000a0a
def w178 : Nat := 0x2020222220202222
def w179 : Nat := 0x3f3f00003f3f0000
def w180 : Nat := 0x8080aaaa8080aaaa
def w181 : Nat := 0xa0a0a8a8a0a0a8a8
def w182 : Nat := 0xffffff0000000000
def w183 : Nat := 0xeeeeaaaaeeeeaaaa
def w184 : Nat := 0x33330000ffff0000
def w185 : Nat := 0xeeeeeeeeee00ee00
def w186 : Nat := 0xff00ff00ee00ee00
def w187 : Nat := 0xffffffeeffffffee
def w188 : Nat := 0xffffeeee00000000
def w189 : Nat := 0xf0f0f0e0f0f0f0e0
def w190 : Nat := 0x33332222eeeeeeee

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
def s0_d_2 : List (List Nat) := [[w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (170,3,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(170,3,[1,2],false)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10011654737372416752
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(13107,4,[0,2,3],false)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,32,64,128,512,2048,32768]
def s2_QM : List Nat := [1,2,4,8,256,1024,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1504]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 13744632839234567870
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s4_s_0
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,128]
def s4_QM : List Nat := [1,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12680078233500692472
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (4369,3,[2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s5_QM : List Nat := [1,2,4,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[2,0,1,3,4,5,6]]
set_option maxRecDepth 16384 in
def s5_d_3 : List (List Nat) := [[w4,w3,w99,w7],[0xaafaaafaaafaaafa,w3,w1,w2],[0xafaaafaaafaaafaa,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
theorem s5_n_3 : 3 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
def s5_d_4 : List (List Nat) := [[w62,w4,w3,w1,w2],[w48,w4,w3,w1,w2],[w4,w3,w99,w1,w2],[w4,w3,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 14 [0x31231212051204]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
theorem s5_n_4 : 4 = s5_d_4.length := rfl
set_option maxRecDepth 16384 in
def s5_d_5 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 14 [0x436511221e122de0]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 9847964462712815488
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(252645135,5,[0,1,3,4],false),(168430090,4,[1,3,4],false),(808464432,4,[0,3,4],false),(2863311530,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
  · exact s6_s_3
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[7,8,9,10,11,12,13,14,15,17,19,21,23,27,31],[0,1,2,3,4,5,6,16,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s6_QM : List Nat := [1,2,4,8,16,32,64,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 7 7 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[1,2,0,3,4,5,6]]
set_option maxRecDepth 16384 in
def s6_d_6 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 14 [0x322111e2be106fe0,1620]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (51,3,[0,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s7_s_0
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [480]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (85,3,[1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [480]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 859074737361128428
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (1285,3,[1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (8738,3,[2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(1285,3,[1,3],false),(8738,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
  · exact s9_s_3
  · exact s9_s_4
  · exact s9_s_5
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,8,9,11],[0,1,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,256,512,2048]
def s9_QM : List Nat := [1,2,16,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 255 8 8 256 72340172838076673 18446744073709551615 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[4,5,0,1,6,7,2,8,9,3,10,11,17,14,18,19],[12,13,16,15]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w146,w48,w4,w3],[w4,w1,w147,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w48,w4,w3,w2,w7],[w116,w4,w1,w2,w18],[0x300030003000300,w4,w3,w1,w2],[w4,w3,w1,w2,0xfffcfffcfffcfffc],[w48,w4,w3,w117,w2],[w4,w1,w117,w2,w18],[w146,w4,w3,w1,w2],[0xf0c0f0c0f0c0f0c,w4,w3,w1,w2],[w116,0x88aa88aa88aa88aa,w3,w1,w2],[w39,w4,w3,w1,w2],[w148,w3,w1,w2,w7],[w4,w3,0xcfcccfcccfcccfcc,w1,w2],[w4,w3,w1,0xf3f0f3f0f3f0f3f0,w2],[w4,w3,w1,w147,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 20 [0x4235140296691100,21345]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 14 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w48,w4,w3,w1,w2],[w116,w4,w3,w1,w2],[w4,w3,w1,w117,w2],[w4,w3,w1,w2,w18],[w4,w3,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 14) (nx := s9_x_4) (decHints s9_P 75 [0x433a2e04271b21e0,0x373b325662b2e133,0xb0e32e17e02250e2,0xb3e175b84ba30e20,0xe0226b3835251e20,0x34340e38b28117b3,3]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 5 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
def s9_d_6 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 5) (nx := s9_x_5) (decHints s9_P 19 [0x28232711692e01e1,277045]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 241509215155913562
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (51,3,[0,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (204,3,[0,2],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(21845,4,[2,1,3],false),(51,3,[0,2],false),(204,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,256,512]
def s10_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[1,0,2]]
set_option maxRecDepth 16384 in
def s10_d_5 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 6 [0x9e05e27e1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 1079191527864536826
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s11_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s11_s_0
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s11_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 53481061631262910
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (255,4,[0,1,2],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(255,4,[0,1,2],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,128]
def s12_QM : List Nat := [1,64,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2016]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
theorem s12_n_4 : 1 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12392969376322333692
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s13_s_0
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,8,9,11,13,15],[0,1,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,256,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1248]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1152376138517843966
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(13107,4,[0,2,3],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s14_QM : List Nat := [1,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 2170205185142300190
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (51,3,[0,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s15_s_0
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16]
def s15_QM : List Nat := [1,32,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [736]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 434041037028460038
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (15,3,[0,1],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s16_s_0
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4]
def s16_QM : List Nat := [1,8,16,32,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 2 6 64 65 4095 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [480]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 49467835599011516
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (252645135,5,[1,0,4,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (65535,6,[0,3,1,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (5570645,4,[1,4,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (255,4,[0,1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(1431655765,6,[1,3,2,4],false),(252645135,5,[1,0,4,3],false),(50529027,4,[0,4,3],false),(4278255360,5,[0,1,2,4],false),(16711935,5,[0,1,4,2],false),(65535,6,[0,3,1,2],false),(858993459,7,[0,2,3,4],false),(2863311530,5,[1,2,3,4],false),(65280,4,[0,1,2],false),(168430090,4,[1,3,4],false),(572662306,4,[2,3,4],false),(5570645,4,[1,4,2],false),(1426085120,4,[1,2,4],false),(255,4,[0,1,2],false),(3342387,4,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
  · exact s17_s_4
  · exact s17_s_5
  · exact s17_s_6
  · exact s17_s_7
  · exact s17_s_8
  · exact s17_s_9
  · exact s17_s_10
  · exact s17_s_11
  · exact s17_s_12
  · exact s17_s_13
  · exact s17_s_14
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3)]),(0,[(1,2,3)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,0,3)]),(8,[(1,0,2)]),(5,[(1,0,3)]),(7,[(1,0,1),(1,3,4)]),(9,[(1,0,2)]),(4,[(1,1,2)]),(10,[]),(11,[(1,0,1)]),(9,[]),(12,[]),(11,[]),(10,[(1,0,2)]),(8,[]),(13,[]),(5,[(3,0,3)]),(8,[(3,0,2)]),(5,[(0,0,3)]),(8,[(1,0,1)]),(5,[(1,0,2)]),(6,[(2,0,3)]),(8,[(3,0,1)]),(5,[(2,2,3)]),(5,[(0,2,3)]),(5,[(0,2,3),(1,2,3)]),(2,[(1,0,1)]),(5,[(1,2,3)]),(5,[(3,2,3),(1,0,4)]),(5,[(3,2,3)]),(6,[(1,1,3)]),(6,[(3,1,3),(1,1,3)]),(5,[(2,2,3),(1,0,4)]),(6,[(1,1,2)]),(14,[]),(6,[(1,2,3)])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7,9,10,11,12,13,15,16,17,18,19,21,23],[0,1,6,8,14,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s17_QM : List Nat := [1,2,64,256,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 43 43 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[17,22,21,15,4,18,19,13,7,41,3,0,16,37,2,8],[40,11,42,10,1,9,5,43,23,44,30,45,47,46,24,48],[6,31,49,14,52,53,50,51,12,39,20,54,34,56,55,59],[57,58,60,61,29,26,28,33,38,32,35,25,36,27,62]]
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := [[w31,w4,w85,w2,w57],[w100,w2,w0,w20,w57],[w31,w149,w1,w2,w20],[w31,w100,w1,w2,w20],[w150,w4,w2,w0,w20],[w4,w151,w2,w0,w57],[w150,w4,w2,w0,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1997]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
theorem s17_n_4 : 7 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w76,w4,w2,w0,w20,w57],[w118,w31,w4,w1,w2,w20],[w118,w76,w4,w2,w0,w20],[w31,w76,w4,w1,w2,w20],[w31,w4,w85,w1,w2,w20],[w31,w4,w1,w2,w20,w57],[w101,w4,w2,w0,w20,w57],[w4,w85,w2,w0,w20,w57],[w4,w85,w2,w0,w57],[w4,w1,w2,w152,w20],[w4,w102,w2,w0,w20,w57],[0x323200003232,w4,w1,w2,w0,w20],[w76,0xa0a0a2a2a0a0a2a2,w1,w2,w0,w20],[w76,w100,w1,w2,w0,w20],[w4,0xafaf8c8cafaf8c8c,w1,w2,w0,w20],[w4,w1,w151,w2,w0,w20],[w4,w1,w2,w0,w20,0xffffdcdcffffdcdc],[w149,w1,w2,w0,w20],[w100,w1,w2,w0,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 7) (nx := s17_x_4) (decHints s17_P 68 [0xd1c121b0c120e4eb,0xdc21cb44cb1b2c7d,0x4cbed7c0e741c4dc,0xb4cdc448c8c3c3c4,0xb440e7eb0b0e340,0xc1eab440cfd0e44c,0x332cec7ebece]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
theorem s17_n_5 : 19 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := [[w31,w4,w1,w2,w20],[w101,w4,w3,w2,w0,w11],[w101,w4,w1,w2,w0,w20],[w4,w3,w102,w2,w0,w11],[w4,w1,w102,w2,w0,w20],[w118,w4,w1,w2,w0,w20],[0xfafa0000fafa,w4,w3,w1,w2,w0],[0xff00aa00ff00aa,w4,w3,w1,w0],[w76,w4,w1,w2,w0,w20],[w148,w3,w1,w2,w0],[0x5555444455554444,w4,w1,w2,w0,w20],[w4,0xaf00af00af00af00,w3,w1,w0],[w4,w3,w1,w153,w0],[w4,w3,w1,0xff00aa00ff00aa00,w0],[w4,w3,w1,w2,w0,w152],[w4,w3,w1,w40,w0],[w4,w3,w1,0xff50ff50ff50ff50,w0],[w4,w85,w1,w2,w0,w20],[w4,w1,w2,w0,w20,w42],[w4,w1,w2,w0,w20,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 19) (nx := s17_x_5) (decHints s17_P 341 [0x2ceb4c1cde1b2de1,0xf48aa0e20e022e1,0xb9b009b9b009b440,0x40e23e7aa5544dbd,0x44d41edb9cdb40e1,0x3c0b30b330b1e75d,0x441b1b47cdbdb3c,0xb0efc6b6b09b9b0e,0xe8b0e9b0e06b6b8,0x6b8b8b0e70b3e7aa,0xe6b8c8b8b8c7ac6b,0x7441b1bab0dab6d1,0x40e21e40b0e77d0e,0xf0c2e71d42b2b411,0x8b5c1e05e344eb10,0x8b8b6b6b3e05c8b,0x2d0b5e23e30afe50,0x211dcb0b0b3d38d3,0xb4fbfb1e70efb112,0x20afe3442cfb0c4c,0xb4b118b8b4e700fe,0xb0babab0b770e0b4,0xd9d1b1b770babab0,0xe05e13e40cfe6339,0xe33e1be006fe102f,0x3e49cdb4e306fe13,0xaa55c55c3ea3c3c,0x41e2de504fe204fe,0x6c11224e700fe27e,0x44ccbc46c6cfb40e,0x6e70b0b0e7441c6c,0x2abab131adad1b1b,0xac0bbdbd320f3323,0x4ccbc770b30b777c,0xe421214c1dcbfbcb,4]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
theorem s17_n_6 : 20 = s17_d_6.length := rfl
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := [[w24,w4,w3,w1,w2,w0],[w31,w4,w3,w1,w2,w0],[w62,w4,w3,w1,w2,w0],[w48,w4,w3,w1,w2,w0],[w101,w4,w3,w1,w2,w0],[0x5500550055005500,w4,w3,w1,w2,w0],[w4,w3,w99,w1,w2,w0],[w4,w3,w1,w102,w2,w0],[w4,w3,w1,w2,0xffaaffaaffaaffaa,w0],[w4,w3,w1,w2,w7,w0],[w4,w3,w1,w2,w0,0xffffaaaaffffaaaa],[w4,w3,w1,w2,w0,w11],[w4,w3,w1,w2,w0,w16],[w4,w1,w2,w0,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 20) (nx := s17_x_6) (decHints s17_P 321 [0x43d11e46d29e48e0,0x2441e83e404fe084,0x225e98e62e14e40e,0xe1cb18e9de64e211,0x4fe06e27e48e001f,0x154e98e68e24ce20,0xe146e17e900fe68e,0x5c1ea4dbb2eaae38,0x3b9e380ea5d0ea0d,0xe40c9e43b3b2e33e,0x56560eaeb0ea0e52,0x32e5de06e14e0be3,0x3e1ce409fe0de17e,0x306fe0ae147e10e4,0xe51e01e31c00fe,0x80e01e55c1e02c0e,0x3fe5650e6b7c0e0,0xe29e06e200fe31e2,0x1e59c4e53b01fe5b,0xe13ebb42e200fe5b,0xbe35e3bbe004fe20,0x2d03e1de05e31e8,0xc001e2b0e5bc052e,0xb9b0e811221eb002,0xe86e2b0e09b9b009,0x140e8111e245e2b1,0x6fe50e42211228e,0xbb8e12e7b4e17e7b,0x20b0c0b1c0bbe11e,0x21ac0b8d0b0e8112,0x8cc4c30f7d0e8112,0xe4b21211cb1e]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
theorem s17_n_7 : 14 = s17_d_7.length := rfl
set_option maxRecDepth 16384 in
def s17_d_8 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 14) (nx := s17_x_7) (decHints s17_P 31 [0xcc3b1c3bbc3b1e4b,0xd7e4b83bac3b4c3b,0xd82c0c9c7c0e4b2,0x8eb3d88cb]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_x_8 := toC16 s17_d_8
set_option maxRecDepth 16384 in
theorem s17_n_8 : 1 = s17_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def stop_T : Nat := 3472856004913139950
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,13,29),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,4,5,0,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (5787213827046133840,7,[4,3,5,1],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,9,[4,0,3,5,1],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(3689348814741910323,7,[2,4,5,0,3],false),(5787213827046133840,7,[4,3,5,1],false),(17361641481138401520,9,[4,0,3,5,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,1,4)]),(2,[(1,2,4)]),(2,[(2,2,4)]),(2,[(1,0,4)]),(2,[(2,0,4)]),(2,[(1,3,4)]),(2,[(2,3,4)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(2,0,2)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,12,17,18,19,21,22,23,28,29,30,31,33,37,44,49,52,53,60,61],[0,4,8,9,10,11,13,14,15,16,20,24,25,26,27,32,34,35,36,38,39,40,41,42,43,45,46,47,48,50,51,54,55,56,57,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,4096,131072,262144,524288,2097152,4194304,8388608,268435456,536870912,1073741824,2147483648,8589934592,137438953472,17592186044416,562949953421312,4503599627370496,9007199254740992,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,16,256,512,1024,2048,8192,16384,32768,65536,1048576,16777216,33554432,67108864,134217728,4294967296,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 21 21 549755813887 25 39 549755813888 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[1,8,0,2,3,4,5,6,7,9,10,11,12,13,14,15],[16,17,18,19,20]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w4,w3,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 30 [0x7262524205fe0300,0x3b2b1b0ba9ce1282,0x9b8b7b6b5b4b]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s18_T : Nat := 254457261656114056
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s18_s_0
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,128,256,512]
def s18_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12442509728149187756
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,128]
def s19_QM : List Nat := [1,2,16,64]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_2 : List (List Nat) := [[w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
set_option maxRecDepth 16384 in
theorem s19_n_2 : 1 = s19_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 772379121664133816
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (255,3,[0,2,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,512,2048]
def s20_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[1,0,4,2,3,5,6]]
set_option maxRecDepth 16384 in
def s20_d_3 : List (List Nat) := [[w62,w4,w1,w18],[0xaa88aa88aa88aa88,w1,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
theorem s20_n_3 : 2 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
def s20_d_4 : List (List Nat) := [[w62,w4,w3,w1,w2],[w4,w3,w1,w2,w7],[w4,w1,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 9 [0x112435332]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
theorem s20_n_4 : 3 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
def s20_d_5 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 11 [0x42540e163e19e0]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 40436326827272352
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (3342387,4,[0,4,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (3435973836,6,[0,2,4,3],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(16711935,5,[0,1,4,2],false),(858993459,5,[0,2,3,4],false),(202116108,4,[0,4,3],false),(168430090,4,[1,4,3],false),(2863311530,7,[1,2,3,4],false),(3342387,4,[0,4,2],false),(3435973836,6,[0,2,4,3],false),(13369548,3,[0,4,2],false),(11141290,4,[1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
  · exact s21_s_3
  · exact s21_s_4
  · exact s21_s_5
  · exact s21_s_6
  · exact s21_s_7
  · exact s21_s_8
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(4,[(1,1,2)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(5,[]),(2,[(2,0,1)]),(1,[(2,0,3)]),(6,[]),(4,[(2,0,1)]),(4,[(0,0,2)]),(4,[(0,0,1),(0,0,2),(1,1,5)]),(4,[(0,0,2),(1,1,4)]),(1,[(0,0,1)]),(6,[(1,1,3),(0,0,4)]),(2,[(0,0,2)]),(0,[(0,0,3)]),(6,[(1,1,3)]),(6,[(2,2,3),(1,1,3)]),(4,[(3,2,3),(0,0,2),(1,1,5)]),(6,[(1,2,3)]),(4,[(0,0,2),(1,3,4)]),(4,[(0,0,2),(2,3,4)]),(6,[(2,2,3)]),(4,[(1,1,2),(0,0,2)]),(4,[(0,0,2),(1,1,2)]),(4,[(3,2,3),(0,0,2)]),(4,[(2,0,2)]),(4,[(2,0,2),(1,1,4)]),(7,[]),(4,[(2,0,2),(1,3,4)]),(4,[(2,0,2),(2,3,4)]),(4,[(1,1,2),(2,0,2)]),(4,[(2,0,2),(1,1,2)]),(4,[(3,2,3),(2,0,2)]),(4,[(0,0,3)]),(4,[(0,0,1),(0,0,3),(1,1,5)]),(4,[(0,0,3),(1,1,4)]),(4,[(2,0,3)]),(4,[(2,0,3),(1,1,4)]),(5,[(0,0,2)]),(4,[(1,1,2),(3,0,4)]),(5,[(3,0,2)]),(4,[(1,1,2),(0,0,4)]),(4,[(1,1,2),(2,3,4)]),(4,[(1,1,2),(1,3,4)]),(4,[(1,1,2),(3,2,3)]),(4,[(3,2,3),(1,1,2),(0,0,5)]),(4,[(1,1,3),(1,1,2),(3,0,5)]),(4,[(1,1,2),(1,1,3)]),(4,[(1,1,3),(1,1,2),(0,3,5)]),(4,[(0,2,3),(1,1,2)]),(8,[]),(4,[(3,2,3),(1,1,2),(3,3,5)]),(4,[(1,1,2),(0,3,4)]),(4,[(1,1,2),(3,3,4)]),(4,[(1,1,2),(1,3,4),(0,0,5)]),(4,[(1,1,2),(1,3,4),(3,0,5)]),(4,[(1,2,3),(3,1,4)]),(4,[(1,1,3),(3,2,4)]),(4,[(1,1,2),(2,3,4),(1,0,5)]),(4,[(1,1,2),(2,3,4),(2,0,5)]),(4,[(3,2,3),(1,1,4)]),(4,[(3,1,3),(1,2,4)]),(3,[(2,0,1)]),(4,[(1,1,3),(3,1,3)]),(4,[(1,1,3),(3,1,3),(1,0,5)]),(2,[(1,0,1)]),(4,[(3,1,3),(2,0,4)]),(4,[(3,1,3),(1,0,4)]),(4,[(2,0,1),(0,3,4)]),(8,[(0,0,2)]),(4,[(1,2,3),(3,2,3)]),(4,[(1,2,3),(0,0,4)]),(4,[(3,2,3),(1,2,3),(0,0,5)]),(4,[(1,2,3),(3,0,4)]),(8,[(3,0,1)])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,11,13,15,16,17,18,19,23],[0,1,2,3,4,6,8,9,10,12,14,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,2048,8192,32768,65536,131072,262144,524288,8388608]
def s21_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,16384,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 83 83 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[11,2,4,58,1,35,46,12,74,3,8,6,14,50,18,51],[49,20,10,7,9,29,33,41,44,79,16,15,26,21,23,84],[83,5,85,47,52,86,69,60,68,64,65,59,75,22,19,55],[87,88,61,89,91,93,94,90,92,95,96,45,98,24,100,97],[99,81,71,101,104,109,107,106,114,115,102,103,111,112,108,113],[105,110,13,78,43,27,125,128,133,120,129,127,131,134,132,116],[118,119,121,126,122,123,130,117,124,28,37,143,142,136,135,140],[137,138,139,141,144,145,38,30,34,36,176,180,157,147,181,148],[149,166,156,152,161,167,168,182,178,179,171,183,159,163,160,162],[164,146,153,154,150,172,173,175,177,170,169,151,155,158,165,174],[32,202,72,205,184,187,0,53,185,190,204,186,203,198,197,194],[201,199,191,200,189,188,195,192,196,193,207,206,40,80,209,57],[25,210,48,208,42,77,67,217,236,286,218,237,281,211,230,229],[292,288,293,287,268,213,278,212,231,222,223,282,214,249,232,250],[252,283,254,226,227,255,228,294,215,257,246,269,284,279,274,299],[260,261,240,244,235,263,271,289,264,290,276,266,273,243,295,216],[297,298,219,220,221,225,256,224,247,248,253]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w103,w8,w77,w1],[w86,w3,w7,w11],[w8,w64,w3,w87],[w19,w1,w154,w0],[0xaaaaa000aaaaa0,w8,w3,w1],[0x8888a8a08888a8a0,w1,w2,w0],[w19,w1,0xff202220ff202220,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 7 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
def s21_d_4 : List (List Nat) := [[w27,w35,w4,w3,w1],[w43,w4,w3,w40,w0],[w4,w3,w44,w51,w0],[w24,w58,w3,w7,w0],[w24,w52,w4,w7,w0],[w27,w8,w39,w4,w1],[w27,w8,w19,w3,w1],[w27,w8,w4,w28,w1],[0xff0f0000ff0f0,w4,w3,w2,w0],[0xa0aaa000a0aaa0,w3,w1,w7,w0],[w58,w3,w7,w0,w11],[w52,w4,w7,w0,w11],[w8,w39,w19,w1,w0],[w8,w19,w28,w1,w0],[w8,w19,w3,w1,w32],[w8,w33,w3,w1,w0],[w8,w4,w28,w1,w32],[w35,w19,w3,w1,w0],[w35,w33,w3,w1,w0],[w35,w4,w28,w1,w0],[w35,w4,w41,w1,w0],[w35,w4,w88,w1,w0],[w35,w4,w3,w36,w0],[w155,w4,w3,w7,w0],[w119,w4,w3,w1,w0],[w43,w19,w3,w2,w0],[w43,w33,w3,w2,w0],[w39,w19,w1,w22,w0],[w17,w3,w1,w104,w2],[w17,w3,w2,w51,w0],[w4,w41,w1,w40,w0],[w4,w3,w156,w7,w0],[w4,w3,w89,w7,w11],[w103,w8,w19,w3,w1],[w103,w77,w1,w2,w0],[w105,w8,w4,w3,w1],[w105,w8,w4,w3,w36],[0xffff0000ffff0,w4,w3,w1,w2],[w86,w14,w3,w1,w2],[w86,w3,w1,w2,w11],[w86,w3,w1,w7,w0],[w78,w157,w1,w2,w0],[w78,w8,w3,w1,w2],[w78,w3,w1,w2,w16],[w58,w39,w1,w7,w0],[w58,w3,w1,w40,w0],[w58,w3,w1,w68,w0],[w158,w4,w7,w0,w11],[w52,w17,w1,w2,w0],[w52,w19,w1,w7,w0],[w52,w4,w1,w40,w0],[w52,w4,w1,w68,w0],[w8,w106,w19,w1,w0],[w8,w77,w19,w1,w0],[w8,w90,w3,w1,w0],[w8,w64,w3,w1,w0],[w8,w64,w3,w36,w0],[w8,w159,w19,w3,w1],[w8,w4,w3,w87,w36],[w35,w4,w3,w1,w91],[0xff0ff000ff0ff0,w4,w3,w1,w0],[w92,w69,w4,w1,w0],[w120,w64,w3,w2,w0],[w14,w64,w3,w2,w0],[0xf0f0ff00f0f0ff0,w4,w3,w2,w0],[w79,w17,w3,w2,w0],[w79,w4,w49,w2,w0],[w106,w19,w1,w22,w0],[w160,w90,w1,w2,w0],[w39,w45,w1,w2,w0],[w39,w33,w1,w2,w0],[w69,w33,w1,w2,w0],[w161,w33,w1,w2,w0],[0x333f3330333f3330,w4,w1,w2,w0],[w162,w4,w3,w7,w0],[w77,w1,w2,w0,w163],[w17,w164,w1,w2,w0],[w17,w28,w1,w2,w0],[w17,w107,w1,w2,w0],[w17,w41,w1,w2,w0],[w17,w3,w1,w2,w70],[w17,w3,w36,w2,w0],[w64,w3,w87,w2,w0],[w19,w3,w2,w165,w0],[w45,w49,w1,w2,w0],[w45,w28,w1,w2,w0],[w45,w107,w1,w2,w0],[w45,w166,w1,w2,w0],[w45,w71,w1,w2,w0],[w33,w28,w1,w2,w0],[w33,w41,w1,w2,w0],[w33,w88,w1,w2,w0],[w33,w3,w23,w2,w0],[w33,w3,w1,w22,w0],[w33,w3,w1,w108,w0],[w4,w3,0xf00ff0f0f00ff0f0,w2,w0],[w4,w3,0xf00fff00f00fff00,w1,w0],[w4,w3,w40,w51,w0],[w4,0xccccccf0ccccccf0,w1,w2,w0],[w4,0xcccfccc0cccfccc0,w1,w2,w0],[w4,w1,w154,w7,w0],[w27,w119,w4,w3,w1],[0x33330000333300,w92,w4,w1,w0],[0x80888800808888,w78,w1,w2,w0],[w8,w119,w4,w3,w1],[0xff00a000ff00a0,w19,w3,w1,w0],[0xf0f0a000f0f0a00,w19,w3,w2,w0],[w79,w4,0xc0c00c0cc0c00c0c,w2,w0],[0x2020222020202220,w90,w1,w2,w0],[0x2220222222202222,w45,w1,w2,w0],[0x2222222022222220,w33,w1,w2,w0],[0x80cc88cc80cc88cc,w17,w1,w2,w0],[0x8880888888808888,w45,w1,w2,w0],[0x8888888088888880,w33,w1,w2,w0],[0x8888a8aa8888a8aa,w1,w2,w0,w70],[0xa0a0aaa2a0a0aaa2,w3,w1,w2,w0],[w17,0xa0ff0000a0ff0000,w3,w1,w2],[w17,0xcc80cc88cc80cc88,w1,w2,w0],[w17,w3,w2,0xfff0f5f0fff0f5f0,w0],[w167,w3,w1,w2,w0],[w167,w3,w36,w2,w0],[w45,w3,w2,w51,w0],[w168,w3,w1,w2,w0],[w168,w3,w36,w2,w0],[w33,w3,w1,w40,w0],[w4,w88,w1,w40,w0],[w4,0xccccfcf0ccccfcf0,w1,w2,w0],[w4,0xcfcfccc0cfcfccc0,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 20 [0xc4c54c5c5c4cac55,0xdac7c2c8d7c7c5ca,27925]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
theorem s21_n_4 : 128 = s21_d_4.length := rfl
set_option maxRecDepth 16384 in
def s21_d_5_0 : List (List Nat) := [[w26,w4,w3,w2,w0,w11],[w8,w4,w3,w1,w0,w29],[w8,w4,w3,w1,w40,w0],[w4,w3,w2,w51,w0,w11],[w24,w26,w4,w3,w2,w0],[w27,w4,w3,w1,w2,w29],[w26,w53,w4,w3,w1,w0],[w26,w4,w46,w3,w1,w0],[w26,w4,w3,w1,w2,w32],[w26,w4,w3,w1,w44,w0],[w26,w4,w3,w59,w2,w0],[w35,w4,w3,w1,w0,w29],[w43,w4,w3,w2,w0,w29],[w4,w3,w1,w22,w0,w29],[w24,w31,w8,w4,w3,w1],[w24,w8,w4,w3,w7,w0],[w24,w4,w3,w22,w7,w0],[w24,w4,w3,w2,w32,w0],[w24,w4,w3,w2,w51,w0],[w31,w8,w4,w3,w54,w1],[w27,w4,w3,w1,w22,w0],[w27,w4,w3,w1,w2,w11],[w27,w4,w3,w1,w2,w16],[w53,w4,w3,w7,w0,w11],[w8,w43,w4,w3,w1,w0],[w8,w69,w4,w1,w0,w16],[w8,w4,w41,w1,w0],[w8,w4,w41,w1,w0,w16],[w8,w4,w3,w1,w2,w80],[w8,w4,w3,w1,w2,w32],[w8,w4,w3,w1,w44,w0],[w8,w4,w3,w1,w68,w0],[w8,w4,w3,w1,w0,w70],[w8,w4,w3,w1,w0,w169],[w8,w4,w3,w7,w0,w11],[w35,w4,w3,w1,w7,w0],[w35,w4,w3,w1,w0,w16],[w120,w4,w3,w1,w2,w0],[w14,w17,w3,w2,w0,w11],[w14,w4,w49,w2,w0,w11],[w14,w4,w3,w1,w104,w2],[w14,w4,w3,w1,w2,w32],[w14,w4,w3,w59,w2,w0],[w14,w4,w3,w170,w2,w0],[w14,w4,w3,w2,w51,w0],[w14,w4,w71,w2,w0,w11],[w43,w4,w3,w2,w7,w0],[w43,w4,w3,w2,w0,w11],[w17,w3,w1,w2,w0,w11],[w4,w49,w1,w2,w0,w11],[w4,w46,w3,w7,w0,w11],[w4,w3,w1,w22,w40,w0],[w4,w3,w1,w2,w0,w171],[w4,w3,w1,w2,w121,w16],[w4,w3,w1,w2,w70,w11],[w4,w3,w1,w40,w0,w16],[w4,w3,w1,w44,w7,w0],[w4,w3,w122,w2,w0,w11],[w4,w3,w81,w2,w0,w11],[w4,w3,w59,w2,w7,w0],[w4,w3,w22,w7,w0,w11],[w4,w3,w2,w80,w0,w11],[w4,w3,w2,w44,w0,w11],[w123,w43,w4,w3,w2,w0],[w123,w4,w41,w1,w2,w0],[w172,w35,w4,w3,w1,w0],[w109,w17,w3,w1,w2,w0],[w24,w58,w3,w1,w2,w0],[w24,w52,w4,w1,w2,w0],[w24,w14,w17,w3,w2,w0],[w24,w14,w4,w49,w2,w0],[w24,w43,w4,w3,w2,w0],[w24,w19,w3,w2,w7,w0],[w24,w4,w28,w2,w7,w0],[w24,w4,w41,w1,w2,w0],[w24,w4,w3,w81,w2,w0],[w24,w4,w3,w2,w44,w0],[w31,w35,w4,w3,w1,w0],[w31,w17,w3,w1,w2,w0],[w31,w4,w3,w1,w40,w0],[w27,w26,w4,w3,w1,w2],[w27,w8,w4,w3,w1],[w27,w8,w4,w3,w1,w2],[w27,w8,w4,w3,w1,w7],[w27,w8,w4,w3,w1,w0],[w27,w14,w4,w3,w1,w2],[w27,w39,w4,w1,w2,w0],[w27,w19,w3,w1,w2,w0],[w27,w4,w28,w1,w2,w0],[w27,w4,w3,w1,w40,w0],[w27,w4,w3,w2,w7,w11],[w26,w39,w4,w1,w2,w0],[w26,w17,w3,w1,w2,w0],[w26,w19,w3,w1,w2,w0],[w26,w4,w49,w1,w2,w0],[w26,w4,w28,w1,w2,w0],[w26,w4,w3,w124,w2,w0],[w26,w4,w3,w125,w1,w0],[w26,w4,w71,w1,w2,w0],[w58,w14,w3,w1,w2,w0],[w58,w3,w54,w1,w2,w0],[w58,w3,w1,w2,w0,w11],[w58,w3,w1,w7,w0],[w53,w35,w4,w3,w1,w0],[w53,w17,w3,w1,w2,w0],[w53,w19,w3,w1,w7,w0],[w53,w4,w3,w1,w59,w0],[w53,w4,w3,w1,w32,w0],[w52,w14,w4,w1,w2,w0],[w52,w4,w54,w1,w2,w0],[w52,w4,w1,w2,w0,w11],[w52,w4,w1,w7,w0],[w173,w4,w3,w59,w2,w0],[w62,w43,w4,w3,w2,w0],[w62,w4,w3,w59,w2,w0],[w8,w39,w4,w1,w7,w0],[w8,w17,w3,w1,w2,w0],[w8,w19,w3,w1,w2,w0],[w8,w19,w3,w1,w7,w0],[w8,w19,w3,w1,w0],[w8,w4,w28,w1,w7,w0],[w8,w4,w28,w1,w0],[w8,w4,w3,w124,w7,w0],[w8,w4,w3,w1,w81,w0],[w8,w4,w3,w1,w174,w0],[w8,w4,w3,w1,w36,w0],[w8,w4,w3,w1,w2,w121],[w8,w4,w3,w1,w32,w7],[w8,w4,w3,w1,w0,w91],[w8,w4,w3,w59,w7,w0],[w8,w4,w3,w36,w0],[w35,w48,w4,w3,w1,w0],[w35,w4,w46,w3,w1,w0],[w35,w4,w3,w7,w0,w11],[w155,w4,w3,w1,w2,w0],[w92,w4,w3,w1,w0],[w175,w17,w3,w1,w2,w0],[w126,w17,w3,w1,w2,w0],[w126,w4,w3,w1,w44,w0],[w48,w17,w3,w1,w2,w0],[w48,w4,w3,w1,w44,w0],[w14,w17,w49,w1,w2,w0],[w14,w17,w71,w1,w2,w0],[w14,w19,w3,w1,w2,w0],[w14,w4,w28,w1,w2,w0],[w14,w4,w41,w1,w2,w0],[w14,w4,w3,w1,w2,w89],[w14,w4,w3,w1,w2,w91],[w14,w4,w3,w1,w2,w70],[w14,w4,w3,w36,w2,w0],[w43,w69,w4,w1,w2,w0],[w43,w4,w41,w1,w2,w0],[w43,w4,w3,w1,w22,w0],[w79,w4,w3,w2,w0],[0xf0fff000f0fff00,w4,w3,w1,w2,w0],[w39,w19,w1,w2,w7,w0],[w39,w19,w1,w2,w0],[w39,w4,w1,w22,w7,w0],[w39,w4,w1,w2,w32,w0],[w39,w4,w1,w2,w0,w29],[w39,w4,w2,w7,w0,w11],[w69,w4,w1,w22,w0,w16],[w69,w4,w1,w2,w0,w29],[w176,w4,w3,w1,w7,w0],[w17,w49,w3,w1,w2,w0],[w17,w49,w1,w2,w0],[w17,w46,w3,w1,w2,w0],[w17,w93,w3,w1,w2,w0],[w17,w3,w125,w1,w2,w0],[w17,w3,w1,w22,w2,w0],[w17,w3,w1,w2,w44,w0],[w17,w3,w1,w2,w7,w0],[w17,w3,w1,w2,w0,w16],[w17,w71,w1,w2,w0],[w19,w46,w3,w1,w7,w0],[w19,w28,w1,w2,w7,w0],[w19,w28,w1,w2,w0],[w19,w3,w1,w22,w7,w0],[w19,w3,w1,w22,w0],[w19,w3,w1,w2,w32,w0],[w19,w3,w1,w2,w0,w11],[w19,w3,w1,w2,w0,w16],[w19,w3,w1,w2,w0,w29],[w19,w3,w2,w7,w0,w11],[w4,w49,w1,w2,w44,w0],[w4,w46,w3,w1,w59,w0],[w4,w46,w3,w1,w32,w0],[w4,w28,w1,w2,w32,w0],[w4,w28,w1,w2,w0,w11],[w4,w28,w1,w2,w0,w29],[w4,w28,w2,w7,w0,w11],[w4,w41,w54,w1,w2,w0],[w4,w41,w23,w1,w2,w0],[w4,w41,w1,w2,w0,w11],[w4,w41,w1,w2,w0,w29],[w4,w3,w54,w59,w2,w0],[w4,w3,w54,w2,w51,w0],[w4,w3,w23,w2,w0,w29],[w4,w3,w1,0xf0f0ff00f0f0ff00,w2,w0],[w4,w3,w1,w104,w2,w11],[w4,w3,w1,w22,w44,w0],[w4,w3,w1,w22,w68,w0],[w4,w3,w1,w108,w0,w29],[w4,w3,w1,w156,w2,w0],[w4,w3,w1,w2,w80,w16],[w4,w3,w1,w2,w89,w11],[w4,w3,w1,w2,w32,w11],[w4,w3,w1,w2,w32,w16],[w4,w3,w1,w2,w32,w29],[w4,w3,w1,w2,w91,w11],[w4,w3,w1,w89,w7,w0],[w4,w3,w36,w2,w0,w11],[w4,w3,w108,w7,w0,w11],[w4,w3,w2,w32,w51,w0],[w4,w3,w2,w32,w7,w11],[w4,w3,w2,w32,w0,w11],[w4,w3,w2,w68,w0,w11],[w4,w71,w1,w2,w44,w0],[w177,w14,w17,w3,w2,w0],[w177,w17,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 128) (nx := s21_x_4) (decHints s21_P 457 [0x15c19d0d0d010f10,0x3fa0f15c90f80f3e,0xf520fc0f0db0f0f,0x10d1004f0505dacd,0xf2e00e5e0f0d0d5c,0xf3e011b1f100e28,0xf201f15cf0f30f1d,0x8f110e011f124166,0x76f17c0521f398f9,0xc1f2014f131f176f,0xe100286f104fd1f1,0xfbdad2e14c141f0,0x3f41f34f4c24f1c,0x5d0d1f05ac0c1f05,0x3c64f66b4c54f44f,0x1fb0f55041f038f0,0xd0d8d1e0da6f96fe,0xd018d626d1b0f6dc,0x94f7384f8c74f0dc,0xfb4f5b5a4f866b4b,0x220f4f1de4fd4fc4,0x48fdd1e3ad0f1f05,0xacadb6fb6f02f0e0,0x12f311556b6b13f1,0x3305f0e033bd022f,0xd01d4f5dbd0e332f,0x668d40fedfd266de,0xffd142f43f33f23f,0xec6f0e0cd50fc6,0xf063f0d053f20f0,0xf000d50f40f52f02,0xe58f73f20f0e020,0x1f62f83f20f020f0,0x40df33d6f0c0f115,0x7c11f21f15f72b89,0xb876f7811f25fe4f,0x8f068f35f5b66b64,0x25f472f101c45fa,0xf165f44155f110df,0x1f6b6b66b8c622e6,0xf0161f02f005fed6,0x3f00630df8c75fc4,0x255f7860f85f34f9,0xf78f6221f12f772b,0xf2c2c0e78745f735,0x2fddfd0e66b66b78,0x9c4e2d95f6261f63,0x1f2c2c630f640f66,0x1630f31f6b62b9c3,0xf5ba5ff0f050f0e0,0xa8fb5f01f00f0f74,0x7c1024fc5f9d01f1,0x103f0d5f1022ff1f,0xe0f92f182f1d0f00,0xe0f105a2f113fe1f,0xd830dfb2f51f0014,553]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_d_5_1 : List (List Nat) := [[w103,w19,w3,w1,w2,w0],[0xf0fc0000f0fc,w4,w3,w1,w2,w0],[w105,w4,w3,w1,w2,w0],[w105,w4,w3,w36,w2,w0],[w26,w45,w3,w1,w2,w0],[w26,w4,w107,w1,w2,w0],[w26,w4,w3,w2,w51,w0],[w26,w4,w166,w1,w2,w0],[w86,w3,w1,w2,w0],[0xa000aa00a000aa,w17,w3,w1,w2,w0],[w78,w3,w1,w2,w80,w0],[w78,w3,w1,w2,w0],[w157,w4,w1,w2,w80,w0],[w158,w4,w1,w2,w0,w11],[0xf0fff000f0fff0,w4,w3,w1,w7,w0],[w8,w92,w4,w3,w1,w0],[w8,0xfff0f000fff0f00,w4,w3,w1,w0],[w8,w45,w3,w1,w2,w0],[w8,w4,w3,0xccffcc00ccffcc00,w1,w0],[w92,w4,w3,w1,w0,w16],[w120,w4,w3,w36,w2,w0],[w14,w79,w4,w3,w2,w0],[w14,w178,w17,w1,w2,w0],[w14,w127,w17,w1,w2,w0],[w14,0xa0aaaaaaa0aaaaaa,w3,w1,w2,w0],[w14,0xa2a2aaaaa2a2aaaa,w3,w1,w2,w0],[w14,w45,w3,w1,w2,w0],[w14,w4,w164,w1,w2,w0],[w14,w4,w107,w1,w2,w0],[0xf0f000c0f0f000c,w4,w3,w1,w2,w0],[0xf0f0c000f0f0c00,w4,w3,w1,w2,w0],[w79,w4,w3,w2,w0,w11],[w178,w17,w1,w2,w0],[w106,w19,w1,w2,w7,w0],[w106,w19,w1,w2,w0],[w160,w4,w1,w81,w2,w0],[0x3333030033330300,w4,w1,w2,w0,w70],[w161,w4,w1,w2,w0,w29],[w162,w4,w3,w1,w2,w0],[w179,w180,w3,w1,w2,w0],[0x4c4c44444c4c4444,w17,w3,w1,w2,w0],[0x555f0000555f0000,w19,w3,w1,w2,w0],[0x5f0055005f005500,w17,w3,w1,w2,w0],[w127,w17,w3,w1,w2,w0],[w127,w17,w1,w2,w0],[w180,w3,w1,w2,w0],[w77,w19,w1,w2,w7,w0],[w77,w19,w1,w2,w0],[0xa000aa00a000aa00,w17,w3,w1,w2,w0],[w181,w3,w1,w122,w2,w0],[w181,w3,w1,w2,w0],[w90,w3,w1,w81,w2,w0],[w90,w3,w1,w2,w0],[w17,w3,w1,w2,0xffa0ffaaffa0ffaa,w0],[w64,w3,w1,w36,w2,w0],[w64,w3,w1,w2,w0],[w64,w3,w36,w2,w0],[w159,w19,w3,w1,w2,w0],[w19,w3,w1,w2,w0,w163],[w45,w3,w1,w2,w7,w0],[w45,w3,w1,w2,w0],[w33,w3,w1,w2,w7,w0],[w33,w3,w1,w2,w0],[w33,w3,w1,w2,w0,w11],[w33,w3,w1,w2,w0,w16],[w33,w3,w1,w2,w0,w29],[w4,0xccc0cc00ccc0cc00,w1,w2,w68,w0],[w4,w88,w1,w2,w0,w11],[w4,w88,w1,w2,w0,w29],[w4,w3,0xcf0fcc00cf0fcc00,w1,w2,w0],[w4,w3,w1,0xf0fc0000f0fc0000,w2,w0],[w4,w3,w1,0xf3fff0f0f3fff0f0,w2,w0],[w4,w3,w1,w87,w2,w0],[w4,w3,w1,w2,0xfff3f0f0fff3f0f0,w0],[w4,w3,w1,w40,w0,w29],[w4,w3,w87,w36,w2,w0],[w4,w3,w36,w2,w0,w171],[w4,w3,w2,0xff0ff000ff0ff000,w0,w11],[w4,w3,w2,w165,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 128) (nx := s21_x_4) (decHints s21_P 278 [0x2f14100142fc2f62,0xff5fe5f262f01415,0xdf7c05f6f31f5fb8,0xf71f5571f0e5f240,0x2f92f5a2f71f5571,0xf0e707f2d2f72557,0xf1d2f640df1b1f82,0x117f3b93f3e0ddb2,0x76f854f144f2a3f4,0xf22072205220e81d,0x4fb8f1115f3a4ff4,0x5b778714127f2119,0xf033f95f6b6b668c,0x16f0e037f250df06,0xb871f7214f1f30df,0xe767f2257f47f766,0x1f7771f0e771f882,0x2c0e66b6b78f68c7,0x3d73d223f6c2f26f,0x606f626673d3d1e7,0x6b3d2787f53f377f,0xe2c3b3b6b3d2c3d,0xd65f2c2c6b6b3d3d,0x6b3d3b3b6b3d63f2,0xf36f2c6b6b3d3d6b,0x626f43f2673f2da3,0xb4f22a7f297f2c2c,0x5fa5f22c7fb7f84f,0xd5f10ff3fe7fd7f7,0xfa0fc5f85fb5f80f,0x180fa0f16f46f210,0x90f1e30df46f90f0,0x6f4c188f2f7f40e1,0x1f1143b08f83f143,0x1164f5]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ s21_d_5_1)
set_option maxRecDepth 16384 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 s21_l_5_1)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
theorem s21_n_5 : 299 = s21_d_5.length := rfl
set_option maxRecDepth 16384 in
def s21_d_6 : List (List Nat) := [[w8,w4,w3,w1,w2,w0,w16],[w8,w4,w3,w1,w0,w16],[w14,w4,w3,w1,w2,w0,w11],[w14,w4,w3,w2,w0,w11],[w26,w4,w3,w1,w2,w0],[w4,w3,w1,w2,w0,w29],[w109,w14,w4,w3,w1,w2,w0],[w109,w4,w3,w1,w2,w0,w11],[w24,w31,w4,w3,w1,w2,w0],[w24,w8,w4,w3,w1,w2,w0],[w24,w14,w4,w3,w2,w0],[w24,w4,w3,w1,w22,w2,w0],[w24,w4,w3,w1,w2,w0,w16],[w24,w4,w3,w2,w7,w0],[w31,w8,w4,w3,w1,w0],[w31,w14,w4,w3,w1,w2,w0],[w31,w4,w3,w54,w1,w2,w0],[w31,w4,w3,w1,w2,w0,w11],[w53,w8,w4,w3,w1,w0],[w53,w14,w4,w3,w1,w2,w0],[w53,w4,w3,w1,w2,w0,w11],[w53,w4,w3,w1,w7,w0],[w62,w8,w4,w3,w1,w2,w0],[w62,w4,w3,w1,w2,w0,w16],[w62,w4,w3,w2,w0,w11],[w8,w48,w4,w3,w1,w0],[w8,w14,w4,w3,w1,w2,w0],[w8,w4,w46,w3,w1,w0],[w8,w4,w3,w54,w1,w2,w0],[w8,w4,w3,w1,w2,w7,w0],[w8,w4,w3,w1,w2,w0,w11],[w8,w4,w3,w1,w7,w0],[w48,w14,w4,w3,w1,w2,w0],[w48,w4,w3,w1,w2,w0,w11],[w14,w4,w46,w3,w1,w2,w0],[w14,w4,w93,w3,w1,w2,w0],[w14,w4,w3,w1,w22,w2,w0],[w14,w4,w3,w1,w2,w7,w0],[w14,w4,w3,w1,w2,w0,w16],[w4,w46,w3,w1,w2,w0,w11],[w4,w46,w3,w1,w7,w0],[w4,w93,w3,w1,w2,w0,w11],[w4,w3,w54,w1,w22,w2,w0],[w4,w3,w54,w1,w2,w0,w16],[w4,w3,w54,w2,w0,w11],[w4,w3,w1,w22,w2,w0,w11],[w4,w3,w1,w22,w7,w0],[w4,w3,w1,w22,w0,w16],[w4,w3,w1,w2,w7,w0,w11],[w4,w3,w1,w2,w7,w0,w16],[w4,w3,w1,w2,w0,w11,w16],[w4,w3,w2,w7,w0,w11],[w123,w4,w3,w1,w2,w0,w16],[0xc0c00000c0c,w4,w3,w1,w2,w0,w11],[w172,w4,w3,w1,w2,w0,w11],[w27,w4,w3,w1,w2,w7,w0],[w27,w4,w3,w1,w2,w0],[w26,w8,w4,w3,w1,w2,w0],[w26,w14,w4,w3,w1,w2,w0],[w26,w4,w3,w1,w2,w7,w0],[w58,w3,w1,w2,w0],[w52,w4,w1,w2,w0],[w173,w8,w4,w3,w1,w2,w0],[0xf0f0f000f0f0f0,w4,w3,w2,w0],[w8,w4,w3,w124,w1,w2,w0],[w8,w4,w3,w1,w59,w2,w0],[w35,w4,w3,w1,w2,w0],[w35,w4,w3,w1,w2,w0,w11],[w175,w14,w4,w3,w1,w2,w0],[0xccc0ccc0ccc0ccc,w4,w1,w2,w0],[w126,w14,w4,w3,w1,w2,w0],[w14,w17,w3,w1,w2,w0],[w14,w4,w49,w3,w1,w2,w0],[w14,w4,w49,w1,w2,w0],[w14,w4,w3,w125,w1,w2,w0],[w14,w4,w3,w1,w2,w44,w0],[w14,w4,w71,w1,w2,w0],[w43,w4,w3,w1,w2,w0],[w43,w4,w3,w1,w2,w0,w16],[0xfff00000fff0000,w4,w3,w1,w2,w0],[0x30f030f030f030f0,w4,w3,w2,w0],[w39,w4,w1,w2,w7,w0],[w69,w4,w1,w2,w0,w16],[w176,w4,w3,w1,w2,w0],[w179,w4,w3,w1,w2,w0],[w17,w3,w1,w2,w0],[w19,w3,w1,w2,w7,w0],[w19,w3,w1,w2,w0],[w4,w49,w1,w2,w0],[w4,w28,w1,w2,w7,w0],[w4,w28,w1,w2,w0],[w4,0xcccc0c0ccccc0c0c,w1,w2,w0],[w4,0xccccc0c0ccccc0c0,w3,w1,w2,w0,w11],[w4,w41,w1,w2,w0],[w4,w41,w1,w2,w0,w16],[w4,w3,w23,w1,w2,w0,w16],[w4,w3,w1,w122,w2,w0],[w4,w3,w1,w81,w2,w0],[w4,w3,w1,w174,w2,w0],[w4,w3,w1,w104,w2,w0],[w4,w3,w1,w59,w2,w0],[w4,w3,w1,w36,w2,w0],[w4,w3,w1,w170,w2,w0],[w4,w3,w1,w153,w0],[w4,w3,w1,w108,w2,w0,w11],[w4,w3,w1,w2,w40,w0],[w4,w3,w1,w2,w80,w0],[w4,w3,w1,w2,w44,w0],[w4,w3,w1,w2,w89,w0],[w4,w3,w1,w2,w32,w7,w0],[w4,w3,w1,w2,w32,w0],[w4,w3,w1,w2,w51,w0],[w4,w3,w1,w2,w68,w0],[w4,w3,w1,w2,w7,w0,w29],[w4,w3,w1,w2,w0,w91],[w4,w3,w1,w2,w0,w121],[w4,w3,w1,w2,w0,w70],[w4,w3,w1,w2,w0,0xffffc0c0ffffc0c0],[w4,w3,w1,w2,w0,w169],[w4,w3,w1,w2,w0,0xfffff000fffff000],[w4,w3,w1,w2,w0,w11,w29],[w4,w3,w1,w2,w0,w16,w29],[w4,w3,w1,w40,w0],[w4,w3,w36,w2,w0],[w4,w3,w2,w51,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 299) (nx := s21_x_5) (decHints s21_P 1785 [0x61f03e81f5e0ab00,0xf200b0f4c31f0a0f,0xf72f70f1e132f112,0x70f2e15ca3f92fc1,0xf2b331df2e2b113e,0x1df0e1631df0b61d,0xcc9dbcdddcad4443,0x2e4b5d5c8dcd5e2b,0xf02e4bd61df071df,0xec1451df1010371d,0xb16d7dbdfc4cfded,0x1142e143f14154fd,0xf126f045f05517d,0x10f5d107c0abc8f4,0xf4e2d8f441df140f,0x25d15f75f184f270,0x5f2022fe8f05113e,0xf01c50f180f06f19,0x85f1114f014b0063,0x1df1001e10e3c0e2,0x4f11216f1e24d1d7,0x5d30f10f50f0e17,0x8f00e3f8fe31df,0x9f40ff0f3e381f0,0x183ff0f19f0594f3,0xe00eab35f0104b1,0xb0029f00f7f9918f,0xe18f0e08d97f00ea,0x9f39f54540ab0ab0,0x9f59f8d001a6fbb4,0x3f07f0c0f4554546,0x3f79f03e12e0b3fb,0xe3c720dfa7f1eb,0x8de6f1c0f0e0112e,0x7f11f38f9c2b1fc1,0xbc14b189f23f013,0x1df193f14d1d7f11,0x3f31df111e53e2c7,0xe0f9c002e311000e,0x67f31b1f0112b2e3,0xb0e0141df041f0ab,0x2e56f0e9cd99faba,0x42f99a9f88f0e0,0xf1b9f12b01ab0ab,0xf12b4b1113ff0f0d,0xc136f21f00ab0387,0x9c9c04cc2fe8f5,0x117c4c1186fc9f1,0xf1e9c66f57f2e9c0,0x27f0f6f17f020f20,0x64f4c68f10fc2f00,0xfd9f2b0ec055fa4f,0x3f4d0f9f01e9f2a2,0x3b1af0dc04b00af5,0x14e1f471df42af,0xf42e14afcb13afcd,0xf12b10055af31182,0x2102f77f1c4f206a,0x2b4b0073f4d017af,0x3b4fd2f19af28af0,0xcaf1baf19f01caaf,0xd1f14551df433f41,0x10dfeaf3ec3fdaf0,0xe01e1faf01e12e0f,0xcd0bf1d1f0110110,0x1cc1c7f105f2411,0x209f13bf12bf01bf,0xe41df170f114bf1e,0x1ace7f196f211d8f,0x3d6f5e30fdc8f03f,0xf3e048f48f6bf5bf,0xb6f101997bf1e047,0xd31df050f03fb6f,0x8bf1e05e301ffd9c,0x41df081f09bffd00,0xe1bbf2abf00f8f2,0x2b04b090fcbf52f0,0xf9cf1f1101c03dbf,0x11fbf2b14b151feb,0x1e4d014b162f0b2f,0x1cfc0fd1f2e4d0cf,0x3cf0c2f03f1e12cf,0x5cb5f6cf5cf4cf0,0x3f63f01c115c00ac,0x1143f65f1124f4b2,0x144f04b53f83f10,0xff5ff4f7de5fcc01,0x101e7d25f6d64fb5,0x1f0e1a5f0100101,0xfb4f90f7d7d4b6d0,0x3155fa4f36f51f01,0xad21f41f0ab041df,0xb41df1941df20e4f,0x5f34fc5f2bd2fb1f,0x1a61df204fdd5cd,0xd4f2bf3f4b73f13f,0xbe000fe325f9d46f,0xf95f96f05f0e0d6f,0x7fbe39e03e33e0c4,0x77f06fe7fc7f0e04,0x21b7f11fd0f2b1e0,0xabe4f1dc9e00efe,0xcc9f1adb7f86f07c,0x12bdc001101efc04,0xfdaf3efc01104bbd,0xc135f62f1af52f07,0x41df2144fbd4cf05,0x17cfc40df182f88,0x2b1e000fe29e17e2,0xf02fa41df1741df2,0xf0e209cf058cf3a2,0xdcfccf7bcf7acf7c,0xffcf8cf12f72fecf,0xdf641df22bf0dfc5,0x272f2a2d21dfa541,0xcf2e81101dcf884f,0xf032f92f0e1ecf8c,0x2f13e8110d5fb01d,0xbc05bf0df375f19,0x1dfc21dffcfbc04f,0xf2e1d0dd9cfa3fb0,0xf51c1f018bcf1dac,0xe13e1d11534fc21d,0xed01101eec11c1f0,0x3eec100112bbc14b,0xf9bf85fb2fd7ff1f,0xfed9e0dfae0df1b0,0xe24e05e11e2b0f65,0x18c8c9e00efe2004,0xdfee0df2e8c002e,0x12cf0e00e12e8cfe,0xdf1f0df27f7bf0e,0xe060f60f46ff5f2f,0xdf15f0df13e60f0,0x31fab31f08bf09e,0xf671df11e41ee2f0,0xaf440ee2f3e011e1,0x1df2651df2e20e9f,0xe24e01e20e41e1c5,0xa51df00224110e02,0x51dff41df77b51df,0xdff51df2e21dfaa7,0xa22951df831df461,0x74af7a6f72af1e7a,0x12f2e9f27af7754f,0xdf67f94faaf5afa2,0xe20b2d0b051dfd51,0x1df6a7feaf6b6b1,0xee0df6b66b301df2,0xcf0e2d22d2fe0df,0x601df57f5bf2216f,0x51df6f3fe5f901df,0x60b0b6151df6b6be,0x961df861df220e0b,0xe61e2c851dff21df,0xabf2620b2c2c66b2,0xf87f6dbf6bf68af2,0x8132f1de000fe866,0x1df201df4e5b1e0,0xe0100e12e02e5b3,0x1df17f01174f1cf,0xfe5bd4ff4f011dfe,0x9af1bbf100fe000,0x1e0de104fe2f6f2e,0xf3bfde000feeb011,0xeba0f2e0baf14ffb,0x511df311df0e1c5e,0xf061f0e0ae0df24f,0xfec1311df00a0f61,0xf061df2e00f1811d,0x12e42e12e00f161d,0x11e0143f0e011441,0x3361df261df2e31e,0x3f1e01251df5e02e,0x8f017d4b11e026f8,0xf5571dfbe03ed3f0,0x15e07e3f7f55031d,0xdc5e0a2f0af2b1dc,0xad2b97f99f10107e,0xc4b0b1fb9f37f13f,0xf561df4e3b01100f,0x40e3c3e42e3b661d,0x1caf12e91144112e,0xdf33f771df1e13af,0x5e91f88f0e1f131,0x4fe21e11e082f17e,0xc31df11e01e1be00,0xe20d11dffc3cf1ac,0xc45f63f22f00fe17,0xf931df6e207d4b07,0xb31df2e10e2a31d,0xc01193f2e193f4e1,0x7ebc1111f89f2b0b,0xec14b1f9f73f1010,0x41f6afdd2b15fa3f,0x5731df54ef2f1001,0x79f4550e40e52e05,0x49f69f51871df55,0xdfe01dfcc601df5e,0xf7d68f105cf101f0,0xe6f0bf7ecc9d321d,0x30f10821df011010,0x10d2f30f6cfcbf0,0xe09e32b9d21febf1,0xc1e002f80fac2bfd,0x171df0e17e22b11c,0xd0f1bf0e14bf8e10,0x1df4b901df2b00cc,0xf102f0df011df2c6,0x3f2b6d321df52ff1,0xf55139f59f3e43ee,0xc1c3e529f0e0c41d,0xb038f23f9e15e241,0x51df5e05e311fc04,0xec14b1d9f53f0013,0xe200e0f3e0e0f0e0,0xc1c45ea1f5e09e15,0x3f11c2e41c1c1e41,0x3e042f0e0d41df13,0xe03e13e05e24442f,0xb2f1271df2e61df5,0xf61df090fbdd11df,0xdf1c05f0df511df3,0xe2151f62f4ced811,0x5f971df22fde104f,0x9e3b761df4e3b7ca,0x110e3c4e42e3c2e4,0xf231dfb71dfa71df,0x6fe3a9f2e9341d,0xdf80fac821df00fe,1329]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 16384 in
theorem s21_n_6 : 125 = s21_d_6.length := rfl
set_option maxRecDepth 16384 in
def s21_d_7 : List (List Nat) := [[w109,w4,w3,w1,w2,w0],[w24,w4,w3,w1,w2,w0],[w31,w4,w3,w1,w2,w0],[w53,w4,w3,w1,w2,w0],[w62,w4,w3,w1,w2,w0],[w8,w4,w3,w1,w2,w0],[0xc0c0c0c0c0c0c0c,w4,w3,w1,w2,w0],[w48,w4,w3,w1,w2,w0],[w14,w4,w3,w1,w2,w0],[w4,0xc0c0c0c0c0c0c0c0,w3,w1,w2,w0],[w4,w46,w3,w1,w2,w0],[w4,w93,w3,w1,w2,w0],[w4,w3,w99,w1,w2,w0],[w4,w3,w54,w1,w2,w0],[w4,w3,w1,w22,w2,w0],[w4,w3,w1,w2,w7,w0],[w4,w3,w1,w2,w0,w11],[w4,w3,w1,w2,w0,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 125) (nx := s21_x_6) (decHints s21_P 624 [0xe010e4e4f3e45edb,0x2e1b2e4eedb1b1b7,0xe08d1cd11e01b5e4,0xe146f2e11b1b9e21,0x1107f01e186fa7f4,0xd6e1fd7e104fe28b,0xf5e08e3dd9dedbda,0xfe39b2e010e004,0xe010f9d30f50fde0,0xe434f3e45ebb40f3,0x77f0e437f0e41e10,0xb1b8e01e1b00febb,0xf101f10e090f1e01,0xb7e18e280f2e0f0,0x4fe297f0e127f0e1,0xe1b0f11000fe10,0xeab005e7b51f0c0f,0x43f05f44f1a3f001,0xb1e09b4c5c124f5d,0x61f0ab0ab003fe7,0xf21f0ab0ab0080f0,0xd41f11f31f051fd0,0xc40f004c5c00a0fd,0xc1144117e04e15e0,0x31e06e14e48e1ee0,0xe067f3e00b4e08e,0x10101fe002fe3c4f,0x6ea31f2e0e0f142f,0xb15f1006fb4fa85f,0xcf4f074f16f111b1,0xfe6f26f075f8bac7,0x4fea0e1014f5d83,0xd152f1f0f1c2f1e1,0xac7c11e0f1e1f118,0xa0f10f72f62fad11,0xe287f5e04e10afe2,0x23e0114e05e1a4f0,0x6f4e408fefb1e01e,0x7f3e925f11e408f9,0xe42e1b2e464f0e45,0x192f10e9a2f991b5,0x408fecb61f2e9c2f,0x2e1b7e010e4d6f3e,0xf1d2f14e01b1b7e0,0xe11b110bfe21e052,0x166f1e001fe184f0,0x1e01e12e01145f0e,0xe1b7f05fe10dfe2,0xb1f1e102f3e1a110,0xe3ace311f50f82f,0x3f0e01b6e09e303f,0x5f010f7f047fce09,0xc1fb1f0e0f1f1e06,0xb2f007b2e062fbd,0xbe5ff5f02fe0b1e,0xa2f03c113c119e,0x11b5fa5f0e090f,0x1100e10101b55f11,0xe1ffd122f12f12e9,0xf21f032ff1f00e1,0xf63f6dd7fe7fc7fd,0x1e10afe8b5d13f73,0xf1cd1d2f101f192f,0xf12f0e1023f110c5,0x1102f1142fb0f122,0xfd1fc1faca7cac7c,0x3f6d17f0a6f41f30,0xafe9b0e154f95f05,0x1c01c2e01c01c00,0xc1c001c1cf3fd5f0,0x2f0c0f32f01b36f1,0xf6f1d4f72fedd1f8,0x2f0035f94f133f6d,0xe04c7b5c4c5c00b]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
set_option maxRecDepth 16384 in
theorem s21_n_7 : 18 = s21_d_7.length := rfl
set_option maxRecDepth 16384 in
def s21_d_8 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 18) (nx := s21_x_7) (decHints s21_P 26 [0xad1b8d1bdd00fe6c,0xed1b5c1bbd1bac1b,0x9d4c50ffdcd5d10f,0x6d7c30f40f]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_x_8 := toC16 s21_d_8
set_option maxRecDepth 16384 in
theorem s21_n_8 : 1 = s21_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 10013906571546364664
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(13107,4,[0,2,3],false)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,9,11,15],[0,1,2,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,512,2048,32768]
def s22_QM : List Nat := [1,2,4,256,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 2871855652942832
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (2863311530,6,[2,1,4,3],false) := mkSlice (w := 1) s23_B s10_B s10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(2863311530,6,[2,1,4,3],false)]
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
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,8,9,12,13,17,19],[0,1,2,3,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,256,512,4096,8192,131072,524288]
def s23_QM : List Nat := [1,2,4,8,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s23_d_6 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [143328]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
theorem s23_n_6 : 1 = s23_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 49169799228338092
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(858993459,6,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7,8,9,10,11,13,15,17,18,19,21,23],[0,1,4,6,12,14,16,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128,256,512,1024,2048,8192,32768,131072,262144,524288,2097152,8388608]
def s24_QM : List Nat := [1,2,16,64,4096,16384,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s24_d_6 : List (List Nat) := [[w4,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [110560]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 16384 in
theorem s24_n_6 : 1 = s24_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 9870352142957185274
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s25_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s25_d_3 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
set_option maxRecDepth 16384 in
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12948046500200494
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32]
def s26_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 4095 4 12 4096 68736258049 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_3 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12320910682756000508
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s27_s_0
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s27_QM : List Nat := [1,2,256,1024,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s27_d_3 : List (List Nat) := [[w4,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def cap_T : Nat := 3472856004913139950
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,4,3,5,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (17361641481138401520,9,[4,0,3,5,1],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,4,5,0,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,4,0,3],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (13107,4,[2,0,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (281470681808895,7,[2,5,0,1,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,0,3,1,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (71776119077928960,5,[0,2,1,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (56294136348672,4,[2,0,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (3472328295419215872,4,[4,0,3],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],true) := mkSlice (w := 12) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (93823560602965,5,[2,3,5,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (1431655765,5,[2,4,1,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (21845,4,[2,1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,3,1,5],false) := mkSlice (w := 20) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (16557098929935,4,[0,1,5,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (4294901760,4,[2,0,1,3],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,5,0,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(6148914691236517205,9,[2,4,3,5,1],false),(17361641481138401520,9,[4,0,3,5,1],false),(3689348814741910323,7,[2,4,5,0,3],false),(3689348813882916864,5,[2,4,0,3],false),(13107,4,[2,0,3],false),(281470681808895,7,[2,5,0,1,3],false),(18446462603027742720,7,[2,0,3,1,5],false),(71776119077928960,5,[0,2,1,5],false),(56294136348672,4,[2,0,3],false),(3472328295419215872,4,[4,0,3],false),(67553994426286080,4,[0,1,5],false),(17294086455919964160,4,[1,5,0,4],true),(93823560602965,5,[2,3,5,1],false),(1431655765,5,[2,4,1,3],false),(21845,4,[2,1,3],false),(17361376567555522560,5,[0,3,1,5],false),(16557098929935,4,[0,1,5,3],false),(4294901760,4,[2,0,1,3],false),(3472328296227680304,6,[4,5,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,4)]),(2,[]),(1,[(1,1,4),(1,2,4)]),(0,[(0,2,4),(1,2,4)]),(1,[(1,1,4),(0,2,5),(1,2,4)]),(2,[(0,3,4)]),(3,[]),(0,[(1,2,4)]),(4,[]),(1,[(1,1,4),(1,2,5),(1,0,5)]),(0,[(0,1,2),(1,4,5)]),(1,[(1,1,4),(1,0,2),(1,5,6)]),(5,[(1,2,3),(0,0,4)]),(4,[(0,0,2)]),(6,[(1,1,3)]),(1,[(1,1,4),(1,0,4)]),(7,[(1,0,2)]),(1,[(1,1,4),(1,0,4),(0,3,6)]),(1,[(1,1,4),(0,3,4)]),(1,[(0,3,4),(1,1,4),(0,2,6)]),(6,[(0,3,4),(1,1,3)]),(0,[(3,3,4),(0,2,4)]),(1,[(0,3,4),(1,1,4),(1,2,6)]),(2,[(1,3,4)]),(0,[(3,3,4),(1,2,4)]),(1,[(1,1,4),(1,2,5),(0,3,4),(2,6,7)]),(8,[]),(1,[(0,3,4),(1,1,4),(1,0,6)]),(0,[(3,3,4),(1,1,4)]),(1,[(1,1,4),(0,3,4),(1,3,5)]),(1,[(1,1,4),(0,3,4),(1,3,5),(0,0,7)]),(0,[(3,3,4),(1,3,4),(0,1,6)]),(0,[(3,3,4),(1,3,4)]),(1,[(1,1,4),(0,3,4),(1,3,5),(3,6,7)]),(0,[(3,3,4),(1,1,2),(0,4,6)]),(1,[(1,0,2),(0,3,4),(1,1,4)]),(8,[(0,0,2)]),(0,[(3,3,4),(1,1,2),(0,0,6)]),(0,[(3,3,4),(1,1,2)]),(1,[(1,1,4),(0,3,4),(1,2,3)]),(9,[]),(0,[(3,3,4),(1,2,3),(0,0,6)]),(0,[(3,3,4),(1,2,3),(0,1,6)]),(0,[(3,3,4),(1,2,3)]),(1,[(1,1,4),(0,3,4),(0,0,3)]),(1,[(0,3,4),(0,0,3),(1,1,4),(1,6,7)]),(0,[(3,3,4),(0,1,3),(1,4,6)]),(1,[(0,3,4),(1,1,4),(0,0,1),(0,0,3),(1,2,8)]),(1,[(0,3,4),(1,1,4),(0,0,3),(1,2,7)]),(0,[(3,3,4),(0,1,3),(1,2,6),(0,0,7)]),(0,[(3,3,4),(0,1,3),(1,2,6)]),(0,[(3,3,4),(0,1,3)]),(0,[(3,3,4)]),(0,[(0,2,4)]),(1,[(1,1,4),(0,2,5)]),(1,[(0,0,1),(1,1,4),(0,2,6),(1,2,6)]),(1,[(1,1,4),(1,2,5),(0,2,5)]),(1,[(1,1,4),(0,2,5),(1,2,5),(3,6,7)]),(1,[(1,1,4),(2,2,5),(3,2,5)]),(1,[(1,1,4),(3,2,5),(0,2,5)]),(1,[(1,1,4),(2,2,5),(0,2,5)]),(1,[(1,1,4),(1,2,5)]),(1,[(1,1,4),(0,0,1),(0,0,5),(1,2,7)]),(1,[(1,1,4),(0,0,5),(1,2,6)]),(1,[(1,1,4),(0,0,5)]),(1,[(1,1,4),(1,0,5),(0,0,5)]),(1,[(1,0,2),(1,1,4),(0,0,6)]),(1,[(1,1,4),(1,0,5)]),(1,[(1,1,4),(1,0,5),(0,0,2)]),(1,[(0,0,2),(1,1,4),(3,5,6),(1,0,6)]),(1,[(1,1,4),(1,0,5),(0,2,6)]),(1,[(1,1,4),(1,0,5),(0,3,6)]),(1,[(1,1,4),(0,3,5),(1,2,6)]),(1,[(1,1,4),(0,3,5)]),(1,[(1,1,4),(0,0,2)]),(1,[(1,1,4),(0,0,2),(1,5,6)]),(1,[(1,0,2),(1,1,4),(0,0,2)]),(10,[(1,0,1)]),(1,[(1,1,4),(0,0,2),(2,5,6)]),(1,[(1,1,4),(1,0,2)]),(1,[(1,1,4),(1,0,2),(0,5,6)]),(1,[(1,1,4),(0,2,3)]),(1,[(1,1,4),(0,2,3),(1,5,6)]),(1,[(1,1,4),(0,0,3)]),(1,[(1,1,4),(0,0,3),(1,5,6)]),(1,[(1,1,4),(0,0,3),(1,2,6)]),(1,[]),(1,[(0,2,4),(1,1,5)]),(7,[]),(6,[]),(0,[(0,2,4),(1,3,5)]),(1,[(1,2,4),(0,2,4)]),(1,[(0,2,4)]),(1,[(1,2,4)]),(0,[(1,2,4),(1,1,4)]),(1,[(1,2,4),(1,0,4)]),(0,[(0,0,1),(1,1,4),(0,3,6)]),(0,[(1,2,4),(1,1,4),(0,3,6)]),(1,[(1,2,4),(1,0,4),(0,3,6)]),(0,[(1,2,4),(1,3,4)]),(0,[(0,1,2),(1,2,4)]),(1,[(1,2,4),(0,0,2),(1,1,6)]),(1,[(1,2,4),(0,0,2)]),(0,[(1,2,4),(1,1,2)]),(1,[(1,2,4),(1,0,2)]),(0,[(1,2,4),(1,1,2),(0,0,6)]),(11,[]),(5,[(0,0,4)]),(5,[]),(0,[(0,2,3),(1,2,4)]),(1,[(1,2,4),(0,2,3)]),(0,[(1,2,4),(1,2,3)]),(0,[(1,2,4),(0,1,5)]),(1,[(1,2,4),(0,0,5),(1,1,6)]),(1,[(1,2,4),(0,0,5)]),(0,[(0,0,1),(1,1,2),(1,4,6)]),(0,[(1,1,2),(1,4,5),(0,0,6)]),(0,[(1,1,2),(1,4,5),(0,3,6)]),(0,[(1,2,4),(0,3,5)]),(1,[(1,2,4),(0,3,5)]),(0,[(0,0,1),(1,2,3),(1,4,6)]),(0,[(1,2,3),(1,4,5),(0,0,6)]),(0,[(1,2,3),(1,4,5),(0,1,6)]),(0,[(1,2,4),(0,1,3)]),(1,[(1,2,4),(0,0,3)]),(0,[(1,1,3)]),(0,[(1,2,4),(1,1,3)]),(0,[(0,1,4)]),(1,[(0,0,4),(1,1,5)]),(12,[]),(1,[(0,0,4),(1,1,5),(1,2,6)]),(0,[(0,1,4),(1,2,5)]),(1,[(0,0,4),(1,2,5)]),(0,[(0,1,4),(1,3,5)]),(1,[(0,0,4)]),(0,[(1,1,4)]),(1,[(1,0,4)]),(1,[(0,0,2),(1,0,4),(0,3,6)]),(1,[(1,0,4),(0,2,5)]),(0,[(1,1,4),(0,2,5)]),(1,[(1,0,4),(0,2,5),(1,1,6)]),(0,[(1,1,4),(0,3,5)]),(1,[(1,0,4),(0,3,5)]),(0,[(1,1,4),(0,3,5),(1,2,6)]),(1,[(0,0,1),(1,0,4),(0,3,6),(1,2,7)]),(1,[(1,0,4),(0,3,5),(1,2,6)]),(0,[(0,3,4)]),(1,[(0,3,4),(1,1,5)]),(13,[]),(14,[]),(1,[(0,3,4),(1,1,5),(1,2,6)]),(1,[(1,0,2),(0,3,4),(1,1,6)]),(6,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,2,5)]),(1,[(0,3,4),(1,2,5)]),(1,[(0,0,3),(0,3,4),(1,2,6)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,0,5)]),(1,[(0,3,4)]),(1,[(1,0,2),(0,3,4)]),(6,[(0,3,4)]),(0,[(0,3,4),(1,1,2),(0,0,6)]),(15,[]),(16,[]),(6,[(0,3,4),(2,0,5)]),(17,[]),(0,[(0,3,4),(1,2,3)]),(0,[(0,3,4),(1,2,3),(0,0,6)]),(0,[(1,2,3),(0,3,4),(2,0,6)]),(0,[(1,2,3),(0,3,4),(2,1,6)]),(1,[(0,3,4),(0,0,3)]),(1,[(0,3,4),(0,0,3),(1,2,6)]),(0,[(0,3,4),(0,1,3),(1,2,6),(0,0,7)]),(18,[]),(0,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(0,[(1,1,2),(1,3,4)]),(1,[(1,0,2),(1,3,4)]),(6,[(1,3,4)]),(1,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2),(1,4,6)]),(0,[(0,1,2),(1,1,2)]),(1,[(1,0,2),(0,0,2)]),(0,[(0,1,2),(1,1,2),(0,0,6)]),(0,[(1,1,2)]),(1,[(1,0,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,0,5),(0,4,6)]),(0,[(1,1,2),(0,0,5),(0,3,6)]),(0,[(0,2,3)]),(0,[(0,2,3),(1,4,5)]),(1,[(0,2,3)]),(0,[(0,2,3),(1,2,3),(0,0,6)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(0,[(0,0,1),(1,2,3),(0,0,6),(0,1,6)]),(0,[(1,2,3),(0,0,5)]),(0,[(0,0,1),(1,2,3),(0,5,6),(0,0,6)]),(0,[(0,1,3),(1,2,3)]),(0,[(1,2,3),(0,1,5)]),(1,[(1,2,3),(0,0,5)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,4,5)]),(1,[(0,0,3),(1,4,5)]),(1,[(0,0,3)]),(0,[(0,1,3),(1,2,5)]),(1,[(0,0,3),(1,2,5)]),(0,[(0,1,3),(1,2,5),(0,0,6)]),(1,[(1,0,3)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CP : List Nat := [776,1999,2047,781,138,2407,3348,3184,2011,3364,3967,3193,3376,162,128,2852,3949,2152,782,324,1812,3187,1243,3437,2861,3382,1934,2381,463,1869,487,3961,16771948,16381586,16772721,11981442,3462428,3461634,8925697,16639553,6627905,10887745,16380546,16638796,14541637,9986316,16509505,16380545,14246732]
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [6626305,6754881,16376716,14243101,14243100,14243084,9376321,3429660,9982465,6757378,6624257,2496641,16376706,7197249,16376726,14505244,9187905,13439553,2896449,13447745,3695900,15145986,10377524]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[9,7,2,41,14,27,17,89,15,107,1,4,149,0,6,109],[13,90,78,37,19,3,40,150,24,5,11,12,10,130,147,222],[220,223,230,20,217,221,228,226,229,108,55,478,224,219,232,233],[30,18,225,227,1048,231,246,253,254,250,248,257,247,278,21,75],[468,8,218,2141,235,234,242,245,252,42,255,262,258,31,263,264],[280,23,288,2306,1528,241,249,251,261,256,244,243,77,271,267,281],[274,275,276,273,286,283,284,282,285,289,54,80,2324,119,16,236],[240,260,38,259,69,270,266,279,277,287,291,290,412,185,2316,62],[3127,238,239,268,272,39,296,1500,105,2314,1136,76,86,159,415,155],[82,84,94,50,237,43,49,164,57,1469,168,269,295,292,297,300],[163,309,1510,1518,396,330,113,502,70,46,51,265,44,294,293,438],[299,298,101,174,312,2453,1436,404,428,306,191,202,110,1544,142,87],[56,1079,34,47,79,381,45,29,1494,167,305,492,308,310,97,1444],[303,304,311,329,320,331,328,325,321,322,102,3204,126,2243,128,178],[201,2110,35,32,60,397,162,52,33,476,559,160,161,1534,307,405],[3493,327,469,2137,301,3161,314,316,317,318,319,64,324,313,326,323],[72,302,3196,1542,192,204,1504,340,154,88,148]]
set_option maxRecDepth 16384 in
def cap_d_4 : List EntM := [([w13,w12,w6,w38,w0],4,0)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_4 : LevelM cap_T cap_d_4 := loopM_ok (cuts := cap_cuts) (D := []) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok (LevelM_nil cap_T) cap_d_4 (decHints cap_H 0 []) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_5_0 : List EntM := [([w55,w12,w6,w1,w0,w5],5,0),([w55,w3,w6,0xf0f010e0f0f010e0,w5],4,1),([w13,w115,w6,w1,w2,w0],5,0),([w13,w12,w6,w25,w2,w0],5,0),([w13,w12,w6,w1,w2,w84],5,0),([w13,w12,w6,w1,w2,w50],5,0),([w13,w12,w6,w1,w2,w34],5,0),([w13,w12,w6,w1,w0,w37],5,0),([w13,w10,w6,w38,w0],4,1),([w56,w6,w25,w2,w0],4,1),([w56,w6,w98,w2,w0],4,1),([w56,w6,w1,w2,w50],4,1),([w56,w6,w1,w2,w34],4,1),([w56,w6,w1,w2,w114],4,1),([0x33333322ffeeffee,w6,w1,w2,w0],4,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_5_0 : LevelM cap_T cap_d_5_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_4) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_4 cap_d_5_0 (decHints cap_H 2 [40092]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_5_1 : List EntM := [([w12,w15,w6,w38,w0],4,1),([w12,w6,w145,w2,w0],4,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_5_1 : LevelM cap_T cap_d_5_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_4) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_4 cap_d_5_1 (decHints cap_H 1 [156]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_5 : List EntM := (cap_d_5_0 ++ cap_d_5_1)
set_option maxRecDepth 16384 in
theorem cap_l_5 : LevelM cap_T cap_d_5 := (LevelM_append cap_l_5_0 cap_l_5_1)
set_option maxRecDepth 16384 in
def cap_d_6_0 : List EntM := [([w83,w13,w12,w1,w2,w0,w5],6,0),([w66,w3,w6,w23,w2,w5],5,1),([w66,w3,w23,w2,w5],5,1),([w97,w12,w6,w1,w2,w0,w5],6,0),([w140,w13,w12,w6,w1,w0,w5],6,0),([w55,w10,w6,w1,w0,w5],5,1),([w55,w10,w1,w2,w0,w5],5,1),([w55,w3,w6,w1,0xffff11eeffff11ee,w5],5,1),([w141,w13,w12,w6,w1,w2,w0],6,0),([w13,w12,w6,w1,w2,w30,w0],6,0),([w13,w12,w6,w1,w2,w0,w82],6,0),([w13,w12,w6,w1,w2,w0,w47],6,0),([w13,w12,w6,w1,w2,w0,w21],6,0),([w13,w12,w6,w1,w9,w0,w5],6,0),([w13,w10,w6,w25,w2,w0],5,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM cap_T cap_d_6_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_0 (decHints cap_H 14 [0x1d70f9c6af47b6af,0x5c9c6c5c4c2dac]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6_1 : List EntM := [([w13,w10,w6,w1,w2,w84],5,1),([w13,w10,w6,w1,w2,w50],5,1),([w13,w10,w6,w1,w2,w34],5,1),([w13,w10,w6,w1,w0,w37],5,1),([w13,w3,w6,w38,w0,w5],5,1),([w13,0xddccddcc11001100,w6,w1,w0,w5],5,1),([w56,w15,w6,w1,w0,w5],5,1),([w56,w6,w1,w2,w30,w0],5,1),([w56,w6,w1,w2,w0,w47],5,1),([w56,w6,w1,w2,w0,w21],5,1),([w56,w6,w1,w2,w0,w96],5,1),([w190,w6,w1,w2,w0],5,1),([w190,w6,w1,w2,w0,w75],5,1),([w115,w15,w6,w1,w2,w0],5,1),([w115,w6,w1,w2,w9,w0],5,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM cap_T cap_d_6_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_1 (decHints cap_H 24 [0xc6af7d1d7d6c4cac,0x9d9d09d7c8ddcccb,0x2d0a51df009d9d0]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6_2 : List EntM := [([0x33333333ffeeffee,w6,w1,w2,w9,w0],5,1),([w12,w15,w6,w25,w2,w0],5,1),([w12,w15,w6,w1,w2,w84],5,1),([w12,w15,w6,w1,w2,w50],5,1),([w12,w15,w6,w1,w2,w34],5,1),([w12,w15,w6,w1,w0,w37],5,1),([w12,w6,w38,w2,w0],5,1),([w12,w6,w38,w2,w0,w37],5,1),([w12,w6,w25,w2,w9,w0],5,1),([w12,w6,w98,w2,w9,w0],5,1),([w12,w6,w1,w2,w9,w50],5,1),([w12,w6,w1,w2,w9,w34],5,1),([w12,w6,w1,w2,w9,w114],5,1),([w12,w6,w1,w2,w0,w143],5,1),([w12,w6,w1,w2,w0,w144],5,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_2 : LevelM cap_T cap_d_6_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_2 (decHints cap_H 27 [0x85f41d3d6c4cac5c,0x8d9dcc9d2e43d0e4,0xdad17c9ddc9dbc9d,20]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6_3 : List EntM := [([w12,w1,w2,w9,w0,w75],5,1),([w10,w15,w6,w38,w0],4,2),([w10,w6,w145,w2,w0],4,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_6_3 : LevelM cap_T cap_d_6_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_5) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_5 cap_d_6_3 (decHints cap_H 5 [0x4d7d3da51df9d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6 : List EntM := ((cap_d_6_0 ++ cap_d_6_1) ++ (cap_d_6_2 ++ cap_d_6_3))
set_option maxRecDepth 16384 in
theorem cap_l_6 : LevelM cap_T cap_d_6 := (LevelM_append (LevelM_append cap_l_6_0 cap_l_6_1) (LevelM_append cap_l_6_2 cap_l_6_3))
set_option maxRecDepth 16384 in
def cap_d_7_0 : List EntM := [([w83,w13,w10,w1,w2,w0,w5],6,1),([w83,w13,w3,w1,w18,w0,w5],6,1),([w83,w13,w3,w1,w9,w0,w5],6,1),([w66,w3,w6,w1,w2,w42,w5],6,1),([w66,w3,w6,w1,w2,w16,w5],6,1),([w66,w3,w1,w2,w9,w0,w5],6,1),([w66,w3,w1,w2,w42,w5],6,1),([w66,w3,w1,w2,w16,w5],6,1),([0xeeffee00eeffee,w3,w6,w1,w2,w0,w5],6,1),([w97,w10,w6,w1,w2,w0,w5],6,1),([w97,w3,w6,w1,w18,w0,w5],6,1),([w97,w3,w6,w1,w9,w0,w5],6,1),([0xffeeee00ffeeee,w3,w6,w1,w2,w5],6,1),([w61,w3,w6,w23,w2,w5],6,1),([w140,w13,w10,w6,w1,w0,w5],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM cap_T cap_d_7_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_0 (decHints cap_H 42 [0x1df58f80f0b9c80f,0xf0d6f670f6080f16,0x395df67b0e06d6,0x5c6002d67b255df,0xf5b951df6d52df0,0xac80f95f42d7]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_1 : List EntM := [([0x11cc11cc11cc11cc,w13,w3,w6,w1,w0,w5],6,1),([w55,w13,w3,w6,w1,w0,w5],6,1),([w55,w3,w15,w6,w1,w0,w5],6,1),([w55,w3,w6,w1,w2,w0,w5],6,1),([w55,w3,w6,w1,w9,w0,w5],6,1),([w55,w3,w6,w1,w0,w5],6,1),([w55,w3,w1,w2,w9,w0,w5],6,1),([w55,w3,w1,w2,w0,w5],6,1),([w141,w13,w10,w6,w1,w2,w0],6,1),([w13,w12,w15,w6,w1,w2,w0,w5],7,0),([w13,w12,w6,w1,w2,w0,w5],7,0),([w13,w10,w6,w1,w2,w30,w0],6,1),([w13,w10,w6,w1,w2,w0,w82],6,1),([w13,w10,w6,w1,w2,w0,w47],6,1),([w13,w10,w6,w1,w2,w0,w21],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM cap_T cap_d_7_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_1 (decHints cap_H 37 [0xdf80f4c1d0e80f0b,0xf6c680fa30df165,0xb8d7d165dfa30df8,0xcbc7c2e3b7dac9c3,0x8d3dcc90fccdc0e8,0xdca0fadbc4d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_2 : List EntM := [([w13,w10,w6,w1,w9,w0,w5],6,1),([w13,w10,w1,w2,w9,w0,w5],6,1),([w13,w3,w6,w25,w2,w0,w5],6,1),([w13,w3,w6,w1,w2,w84,w5],6,1),([w13,w3,w6,w1,w2,w50,w5],6,1),([w13,w3,w6,w1,w2,w34,w5],6,1),([w13,w3,w6,w1,w137,w0,w5],6,1),([w13,w3,w6,w1,w139,w0,w5],6,1),([w13,w3,w6,w1,w0,w37,w5],6,1),([0x1f1f1fff1f1f1fff,w3,w6,w23,w2,w0,w5],6,1),([0x30303000f0f0f000,w4,w3,w2,w0,w5],6,1),([w56,w6,w1,w2,w9,w0,w5],6,1),([w56,w6,w1,w2,w0,w5],6,1),([0x33332222ffffeeee,w6,w1,w2,w0,w5],6,1),([w115,w6,w1,w2,w0],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM cap_T cap_d_7_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_2 (decHints cap_H 56 [0xfa0f4d3dad6c7c4c,0xf8b0e4214df43f90,0x3f64fb0fdb2b0f54,0x4fa1fa10dfa10df5,0x54fd56df00254f7,0x50e05955df54f54f,0xf78f78f5e168f10,0x5055078f78f50bdc]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_3 : List EntM := [([w12,w4,w3,w38,w2,w0],6,1),([w12,w4,w3,w38,w2,w0,w37],6,1),([w12,w15,w6,w1,w2,w30,w0],6,1),([w12,w15,w6,w1,w2,w0,w82],6,1),([w12,w15,w6,w1,w2,w0,w47],6,1),([w12,w15,w6,w1,w2,w0,w21],6,1),([w12,w15,w6,w1,w9,w0,w5],6,1),([w12,w111,w6,w1,w2,w0,w5],6,1),([w12,w6,w23,w2,w0,w5],6,1),([w12,w6,w25,w2,w0],6,1),([w12,w6,w1,w95,w2,w0,w5],6,1),([w12,w6,w1,w2,w9,w30,w0],6,1),([w12,w6,w1,w2,w9,w0,w47],6,1),([w12,w6,w1,w2,w9,w0,w21],6,1),([w12,w6,w1,w2,w9,w0,w96],6,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM cap_T cap_d_7_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_3 (decHints cap_H 78 [0x995dfcd4da0df2e4,0xfccd0f063f4dd0e4,0xc1ffdbcedc0f8db1,0x17af7c64ff2cdfdc,0xe48b2e473f4961df,0xfd336e1e0f1148b0,0x1054554bbbb54f0f,0xf0d1f01f74f68f5c,0x1f68f00f1bd53f54,0xfb0f68f11f1f0fa,0x83fe1f1]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_4 : List EntM := [([w12,w6,w1,w2,w50],6,1),([w12,w6,w1,w2,w34],6,1),([w12,w6,w1,w2,w0,w75],6,1),([w12,w6,w1,w2,w0,w37],6,1),([w12,w1,w2,w9,w0,w42,w5],6,1),([w10,w15,w6,w25,w2,w0],5,2),([w10,w15,w6,w1,w2,w84],5,2),([w10,w15,w6,w1,w2,w50],5,2),([w10,w15,w6,w1,w2,w34],5,2),([w10,w15,w6,w1,w0,w37],5,2),([w10,w6,w38,w2,w0],5,2),([w10,w6,w38,w2,w0,w37],5,2),([w10,w6,w25,w2,w9,w0],5,2),([w10,w6,w98,w2,w9,w0],5,2),([w10,w6,w1,w2,w9,w50],5,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM cap_T cap_d_7_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_4 (decHints cap_H 89 [0xed21f21f6e18af11,0x112e021f21f0000f,0x11fc1f336e1a5f,0x2ff1f1e088f3e033,0xdf9011ef001fe6f0,0xf0101d1f0e6f0971,0x30dfd1f0d0f1e0f6,0xa011ef0cdddb5f00,0xadfd0951df54f101,0xfa0fc1f4ded3db1f,0xe431f0e490fd0f31,0xfe1ff0fdd4cd2]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7_5 : List EntM := [([w10,w6,w1,w2,w9,w34],5,2),([w10,w6,w1,w2,w9,w114],5,2),([w10,w6,w1,w2,w0,w143],5,2),([w10,w6,w1,w2,w0,w144],5,2),([w10,w1,w2,w9,w0,w75],5,2),([w3,w15,w6,w38,w0,w5],5,2),([w3,w6,w145,w2,w0,w5],5,2),([w3,w6,w189,w2,w112,w5],5,2),([w3,w6,w98,w2,w138,w0],5,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM cap_T cap_d_7_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_6) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_6 cap_d_7_5 (decHints cap_H 13 [0x1f141f63f183f11f,0xf43f31f01f971dfd,321]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := ((cap_d_7_0 ++ (cap_d_7_1 ++ cap_d_7_2)) ++ (cap_d_7_3 ++ (cap_d_7_4 ++ cap_d_7_5)))
set_option maxRecDepth 16384 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := (LevelM_append (LevelM_append cap_l_7_0 (LevelM_append cap_l_7_1 cap_l_7_2)) (LevelM_append cap_l_7_3 (LevelM_append cap_l_7_4 cap_l_7_5)))
set_option maxRecDepth 16384 in
def cap_d_8_0 : List EntM := [([w83,w13,w3,w6,w1,w2,w0,w5],7,1),([w83,w13,w3,w1,w2,w0,w5],7,1),([w66,w3,w6,w1,w2,w0,w5],7,1),([w66,w3,w1,w2,w0,w5],7,1),([w97,w3,w6,w1,w2,w0,w5],7,1),([w61,w4,w3,w23,w2,w5],7,1),([w61,w4,w3,w1,w2,w63],7,1),([w61,w3,w6,w1,w2,w9,w0,w5],7,1),([w61,w3,w6,w1,w2,w42,w5],7,1),([w61,w3,w6,w1,w2,w16,w5],7,1),([w140,w13,w3,w6,w1,w0,w5],7,1),([w141,w13,w3,w6,w1,w2,w0,w5],7,1),([w13,w10,w15,w6,w1,w2,w0,w5],7,1),([w13,w10,w6,w1,w2,w0,w5],7,1),([w13,w3,w15,w6,w1,w18,w0,w5],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_0 (decHints cap_H 169 [0xaf0b2db30df60beb,0xf9aff211ef60b2d9,0xc70f6188df60311e,0xf98f005c98f9af69,0xac0e06c05c04c6d6,0x4c698fd6f98f0e0,0x1d4e0d6f69e06c0,0x6bccc8d1311ef62e,0x5b772311ef740df6,0xb0df45b485b7b5b4,0x7b48b4767bc5f7cd,0xae08b48b47b64474,0x7b65e0767ba80df,0xc0867d4c3311ef1e,0xdf0dc804311ef6c5,0xac1e0893fa8f6182,0x675df8007b5df01d,0x60b60b0b607c812f,0x8dfb30df0311ef0e,0xff1f53fd30dfad18,0xf0e3b53fad9c3ba1,0x2fbd0e8cc0ffd10,0xbb0f3b]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_1 : List EntM := [([w13,w3,w15,w6,w1,w9,w0,w5],7,1),([w13,w3,w73,w6,w1,w2,w0,w5],7,1),([w13,w3,w74,w6,w1,w2,w0,w5],7,1),([w13,w3,w6,w1,w2,w18,w0,w5],7,1),([w13,w3,w6,w1,w2,w9,w0,w5],7,1),([w13,w3,w6,w1,w2,w30,w0,w5],7,1),([w13,w3,w6,w1,w2,w0,w5,w65],7,1),([w13,w3,w6,w1,w2,w0,w5,w82],7,1),([w13,w3,w6,w1,w2,w0,w5,w47],7,1),([w13,w3,w6,w1,w2,w0,w5,w21],7,1),([w13,w3,w6,w1,w18,w0,w5],7,1),([w13,w3,w6,w1,w9,w0,w5],7,1),([w13,w3,w1,w2,w9,w0,w5],7,1),([w132,w4,w3,w2,w0,w16,w5],7,1),([w132,w4,w3,w2,w0,w21],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_1 (decHints cap_H 89 [0xbaafdd3ba8fcda0f,0xc5dff0f02f90f0b0,0xaafc0fed3bf1f3bf,0xf154dfb1f3bbdc1f,0xb3b3beb3d70f0bd0,0xf95f43f4d2debeb0,0xd5fd5f585df58f10,0x5311effd74f64f66,0xa0dfc5f0585dfd5f,0x2012dfcb1b0300f5,0xe155033113310500,0x12df11509a0df1b3,0xe1504e10]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_2 : List EntM := [([w133,w4,w3,w1,w0,w21],7,1),([w184,w4,w3,w1,w2,w21],7,1),([0x33333300ffffff00,w4,w3,w1,w2,w0,w5],7,1),([w12,w4,w3,w23,w2,w0,w5],7,1),([w12,w4,w3,w25,w2,w0],7,1),([w12,w4,w3,w1,w2,w34],7,1),([w12,w4,w3,w1,w2,w0,w37],7,1),([w12,w15,w6,w1,w2,w0,w5],7,1),([w12,w6,w1,w2,w9,w0,w5],7,1),([w12,w6,w1,w2,w30,w0],7,1),([w12,w6,w1,w2,w0,w42,w5],7,1),([w12,w6,w1,w2,w0,w16,w5],7,1),([w12,w6,w1,w2,w0,w47],7,1),([w12,w6,w1,w2,w0,w21],7,1),([0x3f3f3fff3f3f3fff,w4,w3,w23,w2,w0,w5],7,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM cap_T cap_d_8_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_2 (decHints cap_H 321 [0x160330e160361176,0xe5f11503e16505e,0xaa0df1b333e15055,0xc5f6a0df0e1336e1,0x500e5f022022000f,0xc5b476400fc5f0e4,0xe4e5f8ba3f4baf4e,0x3322f1f5fde148b1,0x33e5f3e154f5ff5f,0x3320f1cbde154554,0x36311ef3e100cbcb,0xf01b1b51f01b8e03,0xf31fca0df0b5f0e5,0xb23b101e211ef001,0xf09b8c1e3b610df3,0x8cb3f84f1107f030,0xdbb0fa1f41f32f0e,0x1f0edbb5cdf910df,0x2f42f84fdbdb83f1,0x62f61f61f9b61f5,0xaf0082f1172f030f,0xb8f100100100100c,0xf0e0c3f0082f41f3,0xc8f1e051f5e03b8,0x2f186df063f30f1e,0xd75dfa8f7311ef04,0xf94f009bc10df05,0x21e0a4f011e053,0x30f420df0530f06f,0xaf0e11e05009ba3f,0x2fb3f5d5dd1f9e1d,0x5015d15505d5d505,0xe117f0e1d3f101e1,0x2f32fbbbb8311ef8,0xbb1550bbbb0e1506,0xe4120f10150122f1,0xef49311ef9311ef1,0xb311ef4a311]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_3 : List EntM := [([w4,w10,w3,w38,w2,w0],6,2),([w4,w10,w3,w38,w2,w0,w37],6,2),([w4,w3,w23,w67,w0,w5],6,2),([w4,w3,w142,w2,w0,w63],6,2),([w4,w3,w142,w2,w0,w63,w136],6,2),([w4,w3,w142,w2,w0,w5],6,2),([w4,w3,0xf0f0f0c0f0c0f0c0,w2,w0,w5],6,2),([w4,w3,0xf0f0f0c0f0f0f000,w67,w0,w5],6,2),([w4,w3,w134,w2,w128,w5],6,2),([w4,w3,w25,w2,w72,w0],6,2),([w4,w3,w135,w2,w72,w0],6,2),([w10,w15,w6,w1,w2,w30,w0],6,2),([w10,w15,w6,w1,w2,w0,w82],6,2),([w10,w15,w6,w1,w2,w0,w47],6,2),([w10,w15,w6,w1,w2,w0,w21],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM cap_T cap_d_8_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_3 (decHints cap_H 40 [0xe5f0e4e3f4da0df4,0x9e431f471f01f1e4,0xe141101fe43e8df,0xf02f41f92f027f14,0xfb3fb2ff1f07fa2,0xbd32fd2fc2fc]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_4 : List EntM := [([w10,w15,w6,w1,w9,w0,w5],6,2),([w10,w15,w1,w2,w9,w0,w5],6,2),([w10,w111,w6,w1,w2,w0,w5],6,2),([w10,w6,w23,w2,w0,w5],6,2),([w10,w6,w25,w2,w0],6,2),([w10,w6,w1,w95,w2,w0,w5],6,2),([w10,w6,w1,w2,w9,w30,w0],6,2),([w10,w6,w1,w2,w9,w0,w47],6,2),([w10,w6,w1,w2,w9,w0,w21],6,2),([w10,w6,w1,w2,w9,w0,w96],6,2),([w10,w6,w1,w2,w50],6,2),([w10,w6,w1,w2,w34],6,2),([w10,w6,w1,w2,w0,w75],6,2),([w10,w6,w1,w2,w0,w37],6,2),([w10,w1,w2,w9,w0,w42,w5],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM cap_T cap_d_8_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_4 (decHints cap_H 114 [0x406faaf1fd10f84f,0xe1a3f448b0e48b1e,0x4bbbb54e2fc2f336,0xfcc94f1022f15455,0x52ff3f182f016fb4,0x37f04f62f26f1e2f,0xfb2f21f21f6e172f,0x3f12e021f21f00f3,0x330026fd2f336e1d,0xb4fe6f0e020f12e0,0x116f0e6f0d91df00,0x16f092f1e0c3f010,0xe3f71fb5f0030df,0x42f0a8f51f01010]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_5 : List EntM := [([w3,0xe0e0e000e0e0e000,w6,w23,w2,w0,w5],6,2),([w3,0xeaeaeaaaeaeaeaaa,w23,w2,w0,w5],6,2),([w3,w15,w6,w25,w2,w0,w5],6,2),([w3,w15,w6,w1,w2,w84,w5],6,2),([w3,w15,w6,w1,w2,w50,w5],6,2),([w3,w15,w6,w1,w2,w34,w5],6,2),([w3,w15,w6,w1,w137,w0,w5],6,2),([w3,w15,w6,w1,w139,w0,w5],6,2),([w3,w15,w6,w1,w0,w37,w5],6,2),([w3,w73,w6,w23,w2,w5],6,2),([w3,0xeeeeee00ee00ee00,w6,w1,w2,w0,w5],6,2),([w3,w111,w1,w2,w9,w0,w5],6,2),([w3,w74,w6,w25,w2,w0],6,2),([w3,w110,w23,w2,w0,w5],6,2),([w3,w185,w1,w2,w9,w0,w5],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM cap_T cap_d_8_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_5 (decHints cap_H 30 [0xe40ce1f634df5b5b,0xfb2feda2fb1fc2f0,0xf92fddcdd0fd2fc1,0x5df0e15b5b4f0f36,0x440c4d7]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_6 : List EntM := [([w3,w6,w38,w2,w0,w37,w5],6,2),([w3,w6,w38,w2,w0,w5],6,2),([w3,w6,w23,w22,w2,w5],6,2),([w3,w6,w23,w2,w18,w0,w5],6,2),([w3,w6,w23,w2,w9,w0,w5],6,2),([w3,w6,w134,w2,w18,w0,w5],6,2),([w3,w6,w189,w2,w9,w0,w5],6,2),([w3,w6,w25,w2,w9,w0,w5],6,2),([w3,w6,w98,w2,w9,w0,w5],6,2),([w3,w6,w1,w95,w18,w0,w5],6,2),([w3,w6,w1,w95,w9,w0,w5],6,2),([w3,w6,w1,w186,w9,w0,w5],6,2),([w3,w6,w1,w2,w112,w187,w5],6,2),([w3,w6,w1,w2,w138,w0,w96],6,2),([w3,w6,w1,w2,w9,w50,w5],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM cap_T cap_d_8_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_6 (decHints cap_H 37 [0x45b36fe3f445b71f,0x5b144df5b5b40e5b,0xf447f5b5b47f7c5b,0xd47f46f04f4e2f57,0xf3f046f1057fbc8]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8_7 : List EntM := [([w3,w6,w1,w2,w9,w34,w5],6,2),([w3,w6,w1,w2,w9,w114,w5],6,2),([w3,w6,w1,w2,w9,w0,w63],6,2),([w3,w6,w1,w2,w9,w0,w188],6,2),([w3,w6,w1,w2,w9,w0,0xffffffee00000000],6,2),([w3,w6,w1,w2,w0,w143,w5],6,2),([w3,w6,w1,w2,w0,w144,w5],6,2),([w3,w1,w2,w112,w9,w42,w5],6,2),([w3,w1,w2,w113,w9,w0,w5],6,2),([w3,w1,w2,w9,w0,w75,w5],6,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM cap_T cap_d_8_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_7) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_7 cap_d_8_7 (decHints cap_H 18 [0x571df0037f026f,0xfb4f0167f16f127f,0xd95df0d99d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := (((cap_d_8_0 ++ cap_d_8_1) ++ (cap_d_8_2 ++ cap_d_8_3)) ++ ((cap_d_8_4 ++ cap_d_8_5) ++ (cap_d_8_6 ++ cap_d_8_7)))
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append (LevelM_append (LevelM_append cap_l_8_0 cap_l_8_1) (LevelM_append cap_l_8_2 cap_l_8_3)) (LevelM_append (LevelM_append cap_l_8_4 cap_l_8_5) (LevelM_append cap_l_8_6 cap_l_8_7)))
set_option maxRecDepth 16384 in
def cap_d_9_0 : List EntM := [([0xff33ff00ff33ff,w4,w3,w1,w2,w0,w5],8,1),([w61,w4,w3,w1,w2,w18,w0,w5],8,1),([w61,w4,w3,w1,w2,w20,w5],8,1),([w61,w4,w3,w1,w2,w16,w5],8,1),([w61,w3,w6,w1,w2,w0,w5],8,1),([w13,w3,w15,w6,w1,w2,w0,w5],8,1),([w13,w3,w6,w1,w2,w0,w5],8,1),([w132,w4,w3,w2,w0,w5],8,1),([w133,w4,w3,w1,w2,w0,w5],8,1),([w133,w4,w3,w1,w0,w5],8,1),([w184,w4,w3,w1,w2,w5],8,1),([w12,w4,w3,w1,w2,w30,w0],8,1),([w12,w4,w3,w1,w2,w0,w16,w5],8,1),([w12,w4,w3,w1,w2,w0,w21],8,1),([w12,w6,w1,w2,w0,w5],8,1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_0 (decHints cap_H 484 [0x80df4e0b511ef5e0,0xe0c511ef5e0767bb,0x6e0d511ef4e07b61,0xdf0e511ef777ffb,0xd8ff511ef7093f76,0xe00611ef8e070700,0xeaf4e0700767b2c4,0x7706c2e074e07b60,0xb0df0e076807b0e0,0x507877612f2cccb,0xdf600780d8f7012f,0x4c7cb0df7b12f595,0x5c2d1e080050508,0x3f40fbe00511ef1e,0xe093f6007d001d69,0xcadf2f3b662e0cc4,0xfc663d74f0e6eb6d,0x8d6ebfc70f9c0b3b,0xf90f3beb3b6bc66,0x6ebfc64f7c3b63bb,0xfa0f64df1f02f43f,0xbfcebfcfcebfc653,0x2231b695fa1f0e6e,0x1b0e210387f0387f,0x3e2faf10cb0fa0df,0x76227610bd10c0f0,0x77631b0e27106003,0x33767e210600b0df,0x17100760010687f0,0x37220b0df71010f,0x107031b0e210f107,0x24b01010387f03e2,0xe2104b034b0c4f2,0xf3e2101b0df2c32c,0xe01100fd1010387,0xf01b011001001001,0x1001b001b1b31be1,0xf5df1611ef001010,0xd5e03ba0dfc4f01c,0xb00760c0f0bf3e0c,0x11f0cb02b1f1bf04,0xf0bf0e02c4f5cb3c,0x35e11e05009bed1b,0x1fd50e110f70e1bd,0x8f1bbb363f1e8f3e,0xbb30e1c4f7e150e,0xf101501c1f13155,0x9b9b8e2530df221d,0x9b83f1000f0f0fdd,0x11f019b09b9b09b,0x1e1f063f1]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_1 : List EntM := [([w4,0xc0c0c000c0c0c000,w3,w23,w2,w0,w5],7,2),([w4,w10,w3,w23,w2,w0,w5],7,2),([w4,w10,w3,w25,w2,w0],7,2),([w4,w10,w3,w1,w2,w34],7,2),([w4,w10,w3,w1,w2,w0,w37],7,2),([w4,w3,0xf0f00000f0000000,w25,w2,w5],7,2),([w4,w3,0xf0f0f00000000000,w23,w2,w0,w5],7,2),([w4,w3,w38,w2,w0,w37,w5],7,2),([w4,w3,w38,w2,w0,w5],7,2),([w4,w3,w23,w22,w2,w5],7,2),([w4,w3,w23,w2,w18,w0,w5],7,2),([w4,w3,w23,w2,w0,w5,w65],7,2),([w4,w3,w23,w2,w0,w5,w21],7,2),([w4,w3,w134,w2,w18,w0,w5],7,2),([w4,w3,w25,w60,w2,w0,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_1 (decHints cap_H 343 [0xec90e437f41c0df4,0xe49654df7b1e45b,0xf4baff8f4baf4d1f,0x1f94456f7b448b51,0xe409f44c4f8445b4,0x2f1f5f2e1ed448b0,0x4fce154f5ff5f334,0xb2e1c1f15455433c,0xce100cbcb3371f1c,0x4f01b0d0f12e0330,0xb5f0c4f2e01b1b0,0x1010001f31fca0df,0xc0df0e3554554cd0,0x5445454550e4549d,0x5447cdf543ec3445,0xe42c0df442611ef5,0x74df47b0e45bec92,0x985f85f3bf2bf944,0xc95b45b0e931f949,0x5f19f7d0df48b49e,0x4948b4ec5b985f98,0xc5bec99401f445b9,0x45b8b49ec5b8b49e,0x5b7bc5f66fdb0df4,0x47445b7b48b47677,0x445b8b47b67b75b4,0xa60df73f29f4c78b,0x7d4f7b9d4f50f649,0x48b448b48ec5b98b,0xb45b8b448b4409f4,0xe8b40e8b73fe4f78,0x5b9df8b8bec8b990,0x7f8ec8b5b8b81f46,0x7b950f6499570df9,0xf418b48a3f498b79,0x43414bf11faf6c0d,0x2bf114414]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_2 : List EntM := [([w4,w3,w25,w60,w2,w0,w21],7,2),([w4,w3,w25,w2,w18,w0,w5],7,2),([w4,w3,w25,w2,w34,w5],7,2),([w4,w3,w25,w2,w0,w16,w5],7,2),([w4,w3,w135,w2,w18,w0,w5],7,2),([w4,w3,w135,w2,w0,w5],7,2),([w4,w3,w1,w22,w2,w63],7,2),([w4,w3,w1,w60,w2,w34,w21],7,2),([w4,w3,w1,w2,w128,w129,w5],7,2),([w4,w3,w1,w2,w72,w0,w21],7,2),([w4,w3,w1,w2,w72,w0,w130],7,2),([w4,w3,w1,w2,w67,w30,w0],7,2),([w4,w3,w1,w2,w18,w34,w5],7,2),([w4,w3,w1,w2,w18,0xffff0000ffcc0000,w5],7,2),([w4,w3,w1,w2,w18,w0,w63],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_2 (decHints cap_H 228 [0x3181f1faff4fe4f1,0xe0f12bf181f55a7f,0x954150e3150f0e19,0x49bc0df331e122f1,0x1e15411554338e15,0xc99595519e0f76f5,0xe19a70df114453e,0x194f19541533150f,0x38e1549a70df331e,0xdf0e01e154115543,0x7b6ae0760e07ba80,0x81f1f4fe4f16c6e0,0xaf70081f010a7f01,0x4f11e0a3f790eafe,0x2f1300a7f1e1e4ff,0xf09f1101005bf112,0x1b0010194f130109,0xf18e03c90df1011b,0x10033150f0e19a5,0xf0e19b70df11010e,0x9f01010e01033150,0x60df50f010260df3,0x7e06d3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_3 : List EntM := [([w4,w3,w1,w2,w18,w0,0xffffffcc00000000],7,2),([w4,w3,w1,w2,w0,w63,w136],7,2),([w4,w3,w1,w2,w0,w182,w21],7,2),([w4,w3,w1,w2,w0,w136,w5],7,2),([w4,w3,w1,w2,w0,0xffffffccffccffcc,w5],7,2),([w4,w3,w1,w72,w18,w0,w21],7,2),([w4,w3,w1,w67,w30,w0],7,2),([w4,w3,w1,w67,w0,w16,w5],7,2),([w4,w3,w1,w67,w0,0xffffffccffffff00,w5],7,2),([w4,w3,w1,w18,w0,w37,w5],7,2),([w10,w15,w6,w1,w2,w0,w5],7,2),([w10,w6,w1,w2,w9,w0,w5],7,2),([w10,w6,w1,w2,w30,w0],7,2),([w10,w6,w1,w2,w0,w42,w5],7,2),([w10,w6,w1,w2,w0,w16,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_3 (decHints cap_H 280 [0x7b950f0e09670df0,0x90df39fe4f77e0,0xf290df00190df010,0x4e081f2e06d07fb3,0x11050e010e4ff4f,0x9090020e4f92b70e,0xe010181f2e0a32f9,0x10a84f990092b012,0xe1f4f81f111e010,0xb000e15bf010a7f0,0x10101011e01b1b31,0x291b9e03c90df0,0x12e02020e0341f99,0x4e0306f9900291b0,0xb5f050f02085f01,0x3b2105bf00202009,0x1152f030f09b8c1e,0x72f0e8c62f20fd3f,0xdb61f7cdcdd3b82f,0x2ff3f20fd3f61fdb,0xd2f61f61f9b61fb,0xfdba2f1192f030f,0xb8f001001001001f,0xf0e0e2f00a2f82f3,0xe1f1e004f5e03b8,0xf14f00f3f0a6df0e,0xc2f009bc10df05b7,0x20e000f011e0530f,0xf420df0530fc3f00,0x11e050e09b51f30,287]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_4 : List EntM := [([w10,w6,w1,w2,w0,w47],7,2),([w10,w6,w1,w2,w0,w21],7,2),([w3,w15,w73,w6,w1,w2,w0,w5],7,2),([w3,w15,w74,w6,w1,w2,w0,w5],7,2),([w3,w15,w6,w1,w2,w18,w0,w5],7,2),([w3,w15,w6,w1,w2,w9,w0,w5],7,2),([w3,w15,w6,w1,w2,w30,w0,w5],7,2),([w3,w15,w6,w1,w2,w0,w5,w65],7,2),([w3,w15,w6,w1,w2,w0,w5,w82],7,2),([w3,w15,w6,w1,w2,w0,w5,w47],7,2),([w3,w15,w6,w1,w2,w0,w5,w21],7,2),([w3,w15,w6,w1,w18,w0,w5],7,2),([w3,w15,w6,w1,w9,w0,w5],7,2),([w3,w15,w1,w2,w9,w0,w5],7,2),([w3,w73,w6,w1,w2,w9,w0,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_4 (decHints cap_H 136 [0xd50b2f62f5d5d6e1,0x1e15015d15505d5,0xbbbb6e183f11e3f1,0xbbbb0e150d2f72f,0xf10150142f1bb155,0x14f67f88063f1171,0xd7fc7f57f1103b4d,0x2f43f90f0e0b2a0f,0x95f86f46f106bf08,0x6f63b52f64f10b3b,0x53fb4fd7f62f74f1,0xf36ff4f27f03b72f,0xb13b3beb7bf0b2a1,0xfd3fb0fadebeb0b0,0x3dd5fd5fc7f49f58,0xf58f6620f0b0b02f,0x88bff1f6c7f49fd5]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_5 : List EntM := [([w3,w73,w6,w1,w2,w42,w5],7,2),([w3,w73,w6,w1,w2,w16,w5],7,2),([w3,w183,w1,w2,0xffeeffaaffeeffaa,w0,w5],7,2),([w3,w111,w6,w1,w2,w0,w5],7,2),([w3,w74,w6,w1,w2,w9,w0,w5],7,2),([w3,w74,w6,w1,w2,w0,w47],7,2),([w3,w74,w6,w1,w2,w0,w21],7,2),([w3,w110,w1,w2,0xffeeffeeffaaffaa,w0,w5],7,2),([w3,w110,w1,w2,w0,w16,w5],7,2),([w3,w185,w6,w1,w2,w0,w5],7,2),([w3,w6,w23,w2,w0,w5],7,2),([w3,w6,w25,w2,w0,w5],7,2),([w3,w6,w1,w22,w2,w9,w0,w5],7,2),([w3,w6,w1,w22,w2,w42,w5],7,2),([w3,w6,w1,w22,w2,w16,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_5 (decHints cap_H 214 [0xbf14f0a2df14f0e0,0x8240dfcb9df14f8,0x9bf8340df896f4e,0x380df662c2cdb2db,0xdfc3f2b210802c3,0x59f96f108000ba15,0x7f61f150dfca9df8,0xf0b2dfd7f1e1abfc,0x130cb5dfd7fabfd7,0x1b7f96f0e03e1010,0x1bdb2db01069f130,0x22dfcb3790dfcb0e,0xdf0cb1b02010cb0e,0x22df3f8f990df890,0xba3112b21210e0e,0x51b7fe7f96f11800,0x51f445b29f47b453,0x89bf5b79f67b26f4,0xb8b4803f5b7b68b4,0x2f6e145b8b4866f5,0x69f154bbf27f3314,0xa6f1e15411554331,0x14f6000a2df01d86,0x1e0d8f7d1e0893f0,0x812f595df08064df,0xcc00064df66f]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_6 : List EntM := [([w3,w6,w1,w95,w2,w0,w5],7,2),([w3,w6,w1,w60,w2,w9,w0,w5],7,2),([w3,w6,w1,w60,w2,w0,w21],7,2),([w3,w6,w1,w186,w2,w0,w5],7,2),([w3,w6,w1,w2,w18,w0,w42,w5],7,2),([w3,w6,w1,w2,w18,w0,w16,w5],7,2),([w3,w6,w1,w2,w18,w0,w129,w5],7,2),([w3,w6,w1,w2,w112,w9,w0,w5],7,2),([w3,w6,w1,w2,w113,w0,w5],7,2),([w3,w6,w1,w2,w137,w0,w5],7,2),([w3,w6,w1,w2,w138,w9,w0,w5],7,2),([w3,w6,w1,w2,0xffeeffeeeeeeeeee,w0,w5],7,2),([w3,w6,w1,w2,w139,w0,w5],7,2),([w3,w6,w1,w2,w9,w30,w0,w5],7,2),([w3,w6,w1,w2,w9,w0,w20,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_6 (decHints cap_H 152 [0xbf0600bc2fcbffb2,0xf81080740df6a66d,0x181f1c7fac6054d,0x12181f010a7f0f4f,0x118056a6ebf00b0e,0xbf14f1c7bf1054df,0x29f25e5df00cfb0c,0x6f0097f7bf020d8f,0xf605f05f0fbf89fa,0xe00b80a05f1e0a6,0xf00b867f96f00b21,0xf61f12e0a0cff30d,0x350df006350df099,0xb202010e00b10a,0xbadfb7f0b157f96f,0xe05b9df00a940df9,0xf00b9f0a9fa2f011,0xc004bf1ca98df86,463]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_7 : List EntM := [([w3,w6,w1,w2,w9,w0,w42,w5],7,2),([w3,w6,w1,w2,w9,w0,w16,w5],7,2),([w3,w6,w1,w2,w9,w0,w187,w5],7,2),([w3,w6,w1,w2,w9,w0,w5,w65],7,2),([w3,w6,w1,w2,w9,w0,w5,w47],7,2),([w3,w6,w1,w2,w9,w0,w5,w21],7,2),([w3,w6,w1,w2,w9,w0,w5,w96],7,2),([w3,w6,w1,w2,w9,w0,w5,w94],7,2),([w3,w6,w1,w2,w50,w5],7,2),([w3,w6,w1,w2,w34,w5],7,2),([w3,w6,w1,w2,w0,w63],7,2),([w3,w6,w1,w2,w0,w188],7,2),([w3,w6,w1,w2,w0,w75,w5],7,2),([w3,w6,w1,w2,w0,w37,w5],7,2),([w3,w1,w2,w131,w18,w0,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_7 (decHints cap_H 174 [0xc9f0c00dbf8bf49f,0x2cf0c0079f59f49f,0x2f1004bfdb3cffbf,0xd2fd9f100ebfabfb,0x2fe9f100bbfe7fdb,0x10db4cf99fb31df9,0x4f21f31e3f6e186f,0xe021f310100d9fb,0x36f33171fae10011,0x110e03310100e9f,0xd6d0010010102e10,0x4fe06d62e01cf66,0xcf62e0c9f65cf5cf,0xf00a9fe6fe2fbe05,0x50df0cb5df00cb9d,0x2011e0101b9f60a5,0xb9f6cf046f04f0e0,0xa19f3bf15f0b5f0,0xf050f0e01001010e,0x1e077ffb007bf9]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9_8 : List EntM := [([w3,w1,w2,w131,w113,w0,w5],7,2),([w3,w1,w2,0xffaaeeaaffaaeeaa,w0,w5],7,2),([w3,w1,w2,w18,0xffeeaaaaffeeaaaa,w0,w5],7,2),([w3,w1,w2,w113,w0,w5],7,2),([w3,w1,w2,w9,w0,w42,w5],7,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := loopM_ok (cuts := cap_cuts) (D := cap_d_8) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_8 cap_d_9_8 (decHints cap_H 58 [0xc5f05f2c0ea9df00,0x1fe077f6fbfb07b,0x762e07bd80df7b6,0xf007b270df050fae,0xe00e05f6ae0b6fb6,0xa6dff3f7e0a6f62,0x6f14f089f0e61c1c,0x6b7f00a]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := (((cap_d_9_0 ++ cap_d_9_1) ++ (cap_d_9_2 ++ cap_d_9_3)) ++ ((cap_d_9_4 ++ cap_d_9_5) ++ (cap_d_9_6 ++ (cap_d_9_7 ++ cap_d_9_8))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 cap_l_9_1) (LevelM_append cap_l_9_2 cap_l_9_3)) (LevelM_append (LevelM_append cap_l_9_4 cap_l_9_5) (LevelM_append cap_l_9_6 (LevelM_append cap_l_9_7 cap_l_9_8))))
set_option maxRecDepth 16384 in
def cap_d_10_0 : List EntM := [([w61,w4,w3,w1,w2,w0,w5],9,1),([w12,w4,w3,w1,w2,w0,w5],9,1),([0x33ff33ff33ff33ff,w4,w3,w1,w2,w0,w5],9,1),([w4,w46,w1,w2,w18,w0,w5],8,2),([w4,w10,w3,w1,w2,w30,w0],8,2),([w4,w10,w3,w1,w2,w0,w16,w5],8,2),([w4,w10,w3,w1,w2,w0,w21],8,2),([w4,w10,w1,w2,w0,w5,w65],8,2),([w4,w3,w23,w2,w0,w5],8,2),([w4,w3,w25,w2,w0,w5],8,2),([w4,w3,w25,w2,w0,w5,w21],8,2),([w4,w3,w1,w22,w2,w18,w0,w5],8,2),([w4,w3,w1,w22,w2,w20,w5],8,2),([w4,w3,w1,w22,w2,w16,w5],8,2),([w4,w3,w1,0xff00cc00ff00cc00,w2,w0,w5],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_0 (decHints cap_H 576 [0x611ef704b0e04bfb,0xffbac24f0e04b05,0xf05024f7024ffb4,0x40f7002d0070f04,0x611ef5c705040f4b,0x21d25f4e204b0507,0x2e28d4b0e2cc7d0e,0x3c03c3c9b3cad23c,0x25f0e276f3e23c10,0xdc0125f09b25f09b,0xb30bde21bc07c10,0x375e210bf2f0bf2f,0x2101070103d50df0,0xbf12df0b0d0e0b0e,0xf323df30d64e23e0,0xd0106c50df03c50d,0x10607cf10d086f60,0x31b52f01b0100110,0x1001001b001b1b,0xe016b0e0184f11f,0x18cf0e01010191f,0x43f5e03ba0df76f,0x2f0cb46f0cb0bc1e,0x90003f0c005cb3c7,0x76f88020280e006f,0x4d1bf0bf0c6f0e02,0x3f1dc011e050e09b,0x1bbb320f1e8f1e11,0xe176f04fe150e8f,0x1501a0f131550bb3,0x1b330e27c1190f10,0x336e22e1c6f1001b,0x11af2df1c6f10e0,0x6f0e146cdf1c6f10,0x9cf73f76f118cf1c,0xf9cf73f56f73f6cf,0xf756f3d9cf73f873,0x6b56f702f4d86bb0,0x78a1f756f64f8f7f,0xe0f59facf186bf1f,0x11e0facf5acfe0f3,0x5308f1a0f151fd13,0x1e151bded513395f,0xf1113f1559e0f33,0xf1551310e533de1e,0xb011b1f151151110,0x777ffb051df077f0,0x760dfab000d0e020,0x70700bcf0710093f,0xe07b2c0e070f1e0,0xe1df1e022e070076,0xe070014e07b61e06,0xe7fbb0df02d00cd2,0x77a64df677012f2c,0xbcf70e012f05078,0xff95df612f70e078,0x508a1f7cb0df7b12,0x5c78005a64df0e0,0xdf02b07bb80df0e,0x4e035f76251df0c8,0x25e07b35f6a9e02,0x9c1e035f1e010e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_1 : List EntM := [([w4,w3,w1,w60,w2,w18,w0,w5],8,2),([w4,w3,w1,w60,w2,w0,w5,w21],8,2),([w4,w3,w1,w60,w2,w0,w21],8,2),([w4,w3,w1,w60,w0,w5,w21],8,2),([w4,w3,w1,0xff00ff00cc00cc00,w2,w0,w5],8,2),([w4,w3,w1,0xff00ff00ff000000,w2,w0,w5],8,2),([w4,w3,w1,w2,w128,w18,w0,w5],8,2),([w4,w3,w1,w2,0xffccccccffcccccc,w0,w5],8,2),([w4,w3,w1,w2,0xffccff00ffccff00,w0,w5],8,2),([w4,w3,w1,w2,w72,w18,w0,w5],8,2),([w4,w3,w1,w2,w72,w0,w5],8,2),([w4,w3,w1,w2,0xffccffcccccccccc,w0,w5],8,2),([w4,w3,w1,w2,w67,w0,w5],8,2),([w4,w3,w1,w2,w18,w30,w0,w5],8,2),([w4,w3,w1,w2,w18,w0,w20,w5],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_1 (decHints cap_H 566 [0xd010200e18f0b0,0x34f170e03f60dfab,0x18f101b71b0110e0,0x1bd1310033bb06e1,0x6f7c0df1101012e0,0x7a74df6713f031b6,0x134f710113111b60,0xdf03f99df6370110,0x4f60050110f368c0,0x4df11e0331e1dd03,0xdf12e01134f9e1a7,0x1e134f11001e1f99,0xb0df02b037b0df00,0x210110e035f768,0x335f6a0e01101001,0x10035f0213e011e0,0x6cb02b03cb001101,0x35f100210110e07,0x11e036a0e011001,0xf0b0100111e0113e,0xe00eb6f351df0b6,0xdf370dfab0e020d,0xe0f0f09100920027,0x2b01efb004901ef1,0xab0df7de0ccf0fb0,0x10e024e025e0a0e0,0xc90f5df732c0e200,0xae21070480df92b2,0x34b0a3580df9337,0x110087001107001,0x20d0101e23f0b01,0x2020e03870dfab0e,0x1000f191e032f19,0xf02b023f23f323f0,0x21010123f10e023,0xa0e03870df011010,0x1f10e02020e012e0,0x731b000af113e01e,0xe04c0df02b04c0df,0x10100af100100110,0xe020e011e0a0e037,0x31b0e210213e0110,0xdcf92b1bdcf91b1b,0xf93345f9be210cb0,0x145f0345f0a345,0x11008900110006f9,0xbc70df88f0111f0,0xdf0020d010c70df,0x15022f0900ab03d7,0xf1014e0b3f090e05,0x50dfc8f24901ef91,0x68df2286f0e270bf,0xe0ab0033f060df24,0x1f001108074e0171,29]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_2 : List EntM := [([w4,w3,w1,w2,w18,w0,w16,w5],8,2),([w4,w3,w1,w2,w18,w0,w129,w5],8,2),([w4,w3,w1,w2,w18,w0,w5,w65],8,2),([w4,w3,w1,w2,w18,w0,w5,w21],8,2),([w4,w3,w1,w2,w18,w0,w5,w130],8,2),([w4,w3,w1,w2,w18,w0,w5,w94],8,2),([w4,w3,w1,w2,w30,w0,w21],8,2),([w4,w3,w1,w2,w30,w5,w94],8,2),([w4,w3,w1,w2,w34,w5],8,2),([w4,w3,w1,w2,w34,w5,w21],8,2),([w4,w3,w1,w2,w0,w63],8,2),([w4,w3,w1,w2,w0,w63,w5],8,2),([w4,w3,w1,w2,w0,0xffffcccccccccccc,w5],8,2),([w4,w3,w1,w2,w0,w182,w5],8,2),([w4,w3,w1,w2,w0,w37,w5],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_2 (decHints cap_H 583 [0x860df7af0f5df97f,0xf727286f60d4f70b,0xf7d4fd4f0cd4fd4,0x7284b095bcf07abb,0x470df2cf10508872,0xf7997b90d60970b9,0xf0750f0f0957abc0,0xb460df8af20af101,0xcdf220af7cf0e210,0xe010101ab003346,0x70df1100e1010101,0xcf1e10b13f9e0f90,0xd1335bb0e3121217,0x1f195034f1750abf,0x1183f1050e12121e,0x3310d1e10b9970df,0xf19501abc1f135,0xbf70df1af1163f10,0x28f0331210d1e10,0xe10101100101ab,0xec0df731b55191f1,0x11551511550513f0,0x11e5055037101010,0x7330e18150550550,0xe1936df191f1001b,0x10e0331191f12af7,0xf100101cf6df191f,0xffc0df11012af191,0xb0fc0dfa5f3a5fa9,0x190f10183f131104,0x4b01034b030d0df,0x3f1509a5f331e101,0x3155033de1a5f111,0x11dd15011b1f1311,0x6d39fc41df38f015,0x1f06d038f08038f7,0xd08f80df06d71e0d,0x16b0031f08cd06,0xf02b0e038f76d39f,0x21010101510038,0x6d100a3e06d70101,0x2020e0510007f3e0,0xf388f0012af10100,0xdf02b0e02d0df88,0xcf0010010101102d,0xe010a3e033d0df18,0xe011020e010b3f3,0xe01b71b1b0e0216b,0x6f72e026e01b02b0,0x41f004b5e0a3e05,0xff6ff41df5d0df5e,0x2bf6f709f6ff6f15,0x2f9015f0505d0df9,0xf7043f0b3f920e02,0xd0df915f4b015f15,0x4b050a15f53f74f6,0x1e0874b4b0050070,21]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_3 : List EntM := [([w4,w3,w1,w2,w0,w16,w5,w65],8,2),([w4,w3,w1,w2,w0,w16,w5,w21],8,2),([w4,w3,w1,w2,w0,w5,0xffffffffcc00cc00],8,2),([w4,w3,w1,w2,w0,w5,0xffffffffcccc0000],8,2),([w4,w3,w1,w2,w0,w5,0xffffffffff000000],8,2),([w4,w3,w1,w2,w0,w5,w130],8,2),([w4,w3,w1,w2,0xffffccccffff0000,w5],8,2),([w4,w3,w1,w67,w0,w5],8,2),([w4,w3,w1,w18,w0,w5,w21],8,2),([w10,w6,w1,w2,w0,w5],8,2),([w3,w15,w6,w1,w2,w0,w5],8,2),([w3,0xeeaaeeaaeeaaeeaa,w1,w2,w0,w5],8,2),([w3,w73,w6,w1,w2,w0,w5],8,2),([w3,w183,w1,w2,w0,w5],8,2),([w3,w74,w6,w1,w2,w0,w5],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_3 (decHints cap_H 536 [0xf0e02504b0df8af0,0x2f6b0df5b0df0c6,0x80e010e050e00c03,0x557af13f7e0f7511,0x99bbf1f795950551,0xb50534f06050ced5,0x21184b57141f0784,0x13f100b50df7330e,0x10e033be2112b11,0xe10110100a1011,0x80df2c330e211011,0xbe2112b1128f1006,0xa101128f10e033,0xe101100e101128f1,0x2b1113f100cb7332,0x11010e033112ae1,0xaf100e10110100a1,0x70df332e14b10112,0x50338e12b0e15099,0x2e150a1d0f130e15,0xdf731b0e2114b10,0x90df0375e21080d9,0x216b01080191f08e,0x210cb0dcf1b31b0e,0x145f0345f0345f5e,0xf331e184f010a3f0,0x129e134f1509070d,0x1501e1315503310d,0x21e15112120e132f,0x62f082f94f9b9b6e,0xb09b9b09b9bd3f10,0x152f020f1072f019,0xbeb3b2bf2f23bad2,0xf94f3b63b71f42f3,0x2f068606aebfc6b2,0xf04fe2fc2febfc1d,0xfcebfc692f51f6c3,0x2fe3f0e6ebfcebfc,0xecf5e22b226c4c6a,0x3ecf1070f2ff2f3,0xb020101070103ecf,0xf10e0cbf0e0aae02,0xfc3f0cf691df140d,0xdf006a1df026f0f3,0x22e037f4e00cf140,0x7f2c3180df5e22b2,0x84b03180df10802,0x12b020211010801,0xbf0e0a1e01010101,0xf3691dfa40df1e0f,0x36f16a5df00b4f51,0xe012e03a40df47f1,0x10067f10]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10_4 : List EntM := [([w3,w110,w1,w2,w0,w5],8,2),([w3,w6,w1,w22,w2,w0,w5],8,2),([w3,w6,w1,w60,w2,w0,w5],8,2),([w3,w6,w1,w2,w18,w0,w5],8,2),([w3,w6,w1,w2,w9,w0,w5],8,2),([w3,w6,w1,w2,w30,w0,w5],8,2),([w3,w6,w1,w2,w0,w20,w5],8,2),([w3,w6,w1,w2,w0,w42,w5],8,2),([w3,w6,w1,w2,w0,w16,w5],8,2),([w3,w6,w1,w2,w0,w5,w65],8,2),([w3,w6,w1,w2,w0,w5,w47],8,2),([w3,w6,w1,w2,w0,w5,w21],8,2),([w3,w6,w1,w2,w0,w5,w94],8,2),([w3,w1,w2,w131,w0,w5],8,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := loopM_ok (cuts := cap_cuts) (D := cap_d_9) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_9 cap_d_10_4 (decHints cap_H 537 [0x57f1b3fcf5e22b22,0xf03fcf03fcf10cb0,0xe0101046f01832d,0x1df0e093f40f7e02,0xf8f0069f6ccf0b3,0xe7f015e093f6a2e,0x10101002101ac4e,0x19f6ebf0e0355f1,0x3e011e036a0e010e,0x2fd1df3e210166f1,0xf60f71f42fabab3e,0x1079f060f60f2b60,0x11097f02eaba2eab,0x1cdb10110082cf00,0xf82fdbd9fdb60fdb,0xe2fc2f1c44f44fc9,0x4f551dfe9ff3f04f,0xc44f44f1c44f3cfb,0xf1c44f1c44f44fa1,0xf0bbf6bf19f4cf69,0x9f99f1b9f0dbf81c,0x2f00101002101018,0xf0e099fa2f365f15,0xa0e0365f12e0e41d,0x11e0f41df0e011e0,0x24a8df4e291f1015,0xb1e0d9f633f33f0e,0xa3e033f33f10802,0x1df0e01101083e01,0x2f0e079f01c011c4,0xf6aa6df1c440df06,0xa1df026f0551dfe9,0x40df01c656a5df06,0x1c0a1c440df81c4,0x80e050883bf88f8f,0x97f00c018d41df0,0x60c03f072f08820e,0x508816f8837f04cf,0xcf803f80c03f00c6,0xe0500e7f00c0a0c6,0xc9fb2f337e2181,0xe10e033112b1101,0x8e102e100e100a10,0x1503cf92f5d31d3f,0xe15505d347f136f,0x102e129f0e150a13,0x112121120f9e1a6f,0x167f1506bfe3fbb3,0x1131550bb3119bf1,0x51166f150a159f13,0x311212ae1a9f1011,0x361100e10089f63,0xe100a101128f10e,0xdf0f9f091f100e10,0x71e0ccf151df0051,0xf75074b0f9f2cf9f,0x5070507024]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := ((cap_d_10_0 ++ cap_d_10_1) ++ (cap_d_10_2 ++ (cap_d_10_3 ++ cap_d_10_4)))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append cap_l_10_0 cap_l_10_1) (LevelM_append cap_l_10_2 (LevelM_append cap_l_10_3 cap_l_10_4)))
set_option maxRecDepth 16384 in
def cap_d_11 : List EntM := [([w4,w46,w3,w1,w2,w0,w5],9,2),([w4,w93,w3,w1,w2,w0,w5],9,2),([w4,w10,w3,w1,w2,w0,w5],9,2),([w4,w3,w1,w22,w2,w0,w5],9,2),([w4,w3,w1,w60,w2,w0,w5],9,2),([w4,w3,w1,w2,w18,w0,w5],9,2),([w4,w3,w1,w2,w30,w0,w5],9,2),([w4,w3,w1,w2,w0,w20,w5],9,2),([w4,w3,w1,w2,w0,w16,w5],9,2),([w4,w3,w1,w2,w0,w5,w65],9,2),([w4,w3,w1,w2,w0,w5,w21],9,2),([w4,w3,w1,w2,w0,w5,w94],9,2),([w3,w6,w1,w2,w0,w5],9,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := loopM_ok (cuts := cap_cuts) (D := cap_d_10) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_10 cap_d_11 (decHints cap_H 642 [0xb0e282f2f2f22b2,0xe210bf2f0bf2f0b3,0x1e241f0e26b0e2a0,0xdf0371e2ba1df5c,0xb22d2101070103d5,0x33af0e262f23af22,0x2a0e2106b03af3af,0x6b3e207f0e253f0e,0x4b03780df223b1df,0x3c22b210106b0103,0x9b3c22f23c22d3f2,0xaa1e23c103c03c3c,0x4f6b1e206ff1f1e2,0x1df1d223b5df3e28,0x5f09b25f09b25f3c,0xf21ac06c104c012,0x2b040ffb20f24f07,0x24ffb04f4b24f4b,0x74f02040f05024f7,0xa40f4b0e0dc00bc0,0x4b05040f4b040f7,0x4b04b0506b7c7b3f,0x5f18fc3f3c0df09c,0xc0df73c0df1b2b05,0x2f02055f01b0703,0x7a55f5c0df2e03d0,0x55f055f5c0df055f,0x90fa0f4d706b04b0,0xf0bab0b51f60f200,0xf0b60f60f2b0b60,0x5c22ab75f260f0b6,0xb75fb1f2bd2ba1df,0x75f75faab75f75fa,0xed3d10fbcab75fab,0xfa1f6bfd4b64fa3f,0xf0d0fc0f32fc1fb0,0xcaf65fcafc2f1d0d,0x1d0df4b2b01d0df,0xf020c0f065f0506b,0x65f4d0df0ac0e083,0x5065f4b0a65f4b0,0xcd506b4b0d1f4b4b,0x880df25c5dfdd6b0,0x80dfc8f33fc8fa2f,0x233f2506b82b0808,0xb5df23b1df6b22bd,0xdf08980df033f703,0xad08dc033f0a8980,0xf11f6b06b00506b8,0xd2feb0dfa4f6b000,0x4feb0dfa4f03fa4f,0xdfa4f6b82ba4f8a,0xb86b10f703ff7feb,0x6b03f701f4c6b826,0xfa87d6bf7f6b8f7f,0x6b31f76b7c703ff7,0x92f4af26b863f6b8,0x104af04afdaf3daf,0x202b1f2324af12b0,0xf033b0df3c1df1d2,0xa13b0df01033b0d,0x1032f143f01001f,0x317f71f5af16b14b,0x8df17f5af55af17f,0xd1315af12b17f11e,0x32f12116c151a3fe,0xf3108f3308f5308f,0xf4d31f5a1cc8d08,0xfe1f4b51cd590fa,0x731afe2f1af16b1f,0x1316b12b010801af,0x376b120e16b01d0f,0xf015d5df088d0df0,0xb195f01080a18d0d,0x1f2aa5c5dfdd6b06,0x4faa92f22f2a2f25,0xe3f72fb2f52f42f9,0xf71fc3fd2f20f4ea,929730]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := loopM_ok (cuts := cap_cuts) (D := cap_d_11) (CH := cap_CH) (CP := cap_CP) cap_T64 cap_raw cap_cuts_ok cap_l_11 cap_d_12 (decHints cap_H 26 [0x9ca48f5e2bdc2b2b,0xfa48fcc2d1d70f4c,0xac7d5ca48fa48f48,0xbc6c8d]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 3472856004913139950
def wit : Circuit := ⟨[⟨.and, [5,4]⟩, ⟨.or, [1,0]⟩, ⟨.or, [3,6]⟩, ⟨.not, [7]⟩, ⟨.and, [2,8]⟩, ⟨.and, [5,1]⟩, ⟨.not, [3]⟩, ⟨.and, [12,7]⟩, ⟨.not, [11]⟩, ⟨.or, [4,9]⟩, ⟨.and, [10,15]⟩, ⟨.or, [13,16]⟩, ⟨.and, [14,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 1) (p1 := 9) (p2 := 29) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_127634__k13_aux

theorem PEqualNP.Outside.V_meta_127634__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472856004913139950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472856004913139950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127634__k13_aux.upper, PEqualNP.Outside.V_meta_127634__k13_aux.lower⟩
