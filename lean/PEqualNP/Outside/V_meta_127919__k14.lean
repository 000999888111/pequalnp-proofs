import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127919__k14_aux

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
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xffffffffffff0000
def w7 : Nat := 0xffffccccffffcccc
def w8 : Nat := 0xff000000ff00
def w9 : Nat := 0x8888888888888888
def w10 : Nat := 0xff00ff00
def w11 : Nat := 0xffaaffaaffaaffaa
def w12 : Nat := 0xffffff00ffffff00
def w13 : Nat := 0xffccffccffccffcc
def w14 : Nat := 0x3300330033003300
def w15 : Nat := 0xffff00000000
def w16 : Nat := 0x3333333333330000
def w17 : Nat := 0xfff0fff0fff0fff0
def w18 : Nat := 0xdcdcdcdcdcdcdcdc
def w19 : Nat := 0xcccccccccccc0000
def w20 : Nat := 0x2222222222222222
def w21 : Nat := 0xff88ff88ff88ff88
def w22 : Nat := 0xffffffffcccccccc
def w23 : Nat := 0x5050505050505050
def w24 : Nat := 0xfcfcfcfcfcfcfcfc
def w25 : Nat := 0x5555555555550000
def w26 : Nat := 0xffffffffffffcccc
def w27 : Nat := 0xff00ff00ff000000
def w28 : Nat := 0xaa00aa00aa00aa
def w29 : Nat := 0xff00cc00ff00cc
def w30 : Nat := 0xf0f00000f0f0
def w31 : Nat := 0xff00ff00ff0000
def w32 : Nat := 0xffffffffff00ff00
def w33 : Nat := 65280
def w34 : Nat := 0xaaaaaaaaffaaffaa
def w35 : Nat := 0xaaaaaaaaaaaa0000
def w36 : Nat := 0xff00cc00ff00cc00
def w37 : Nat := 0x3030303030303030
def w38 : Nat := 0xf000f000f000f0
def w39 : Nat := 0xf000f000f000f000
def w40 : Nat := 0x3322332233223322
def w41 : Nat := 0x5500550055005500
def w42 : Nat := 0x7777777777770000
def w43 : Nat := 0xafafafafafaf0000
def w44 : Nat := 0xffffffccffffffcc
def w45 : Nat := 0xcccc0000cccc
def w46 : Nat := 0xf0f0f0f0
def w47 : Nat := 0xcc00cc00cc00cc
def w48 : Nat := 52428
def w49 : Nat := 0xcccccccc
def w50 : Nat := 0xffffffffffffaaaa
def w51 : Nat := 0xffffffffaaaaaaaa
def w52 : Nat := 0xffffffffffffff00
def w53 : Nat := 0xeeeeeeeeeeeeeeee
def w54 : Nat := 0xaaaaaa88aaaaaa88
def w55 : Nat := 0xfff00000fff0
def w56 : Nat := 0xccccccccffccffcc
def w57 : Nat := 0x4444444444444444
def w58 : Nat := 0xa0a0a0a0a0a0a0a0
def w59 : Nat := 0xc0c0c0c0c0c0c0c0
def w60 : Nat := 0xf0f0c0c0f0f0c0c
def w61 : Nat := 0xdddddddddddd0000
def w62 : Nat := 43690
def w63 : Nat := 0xffaa0000ffaa
def w64 : Nat := 0xf0f0f0f0f0f00000
def w65 : Nat := 0xffaaffaaffaa0000
def w66 : Nat := 0xfffffcfcfffffcfc
def w67 : Nat := 0xffff5050ffff5050
def w68 : Nat := 0xffffaaaaffffaaaa
def w69 : Nat := 0x88888888ff88ff88
def w70 : Nat := 0x330000003300
def w71 : Nat := 0xffff8888ffff8888
def w72 : Nat := 0x7070707070707070
def w73 : Nat := 0x8c8c8c8c8c8c8c8c
def w74 : Nat := 0x5555555555554444
def w75 : Nat := 0xfcccfcccfcccfccc
def w76 : Nat := 0xffff0000ffffff00
def w77 : Nat := 0xaaaaaaaa00aa00aa
def w78 : Nat := 0xcc00cc00cc00cc00
def w79 : Nat := 0xfc00fc00fc00fc
def w80 : Nat := 0xaaa0aaa0aaa0aaa0
def w81 : Nat := 0xffaacc88ffaacc88
def w82 : Nat := 61680
def w83 : Nat := 0xaaaaaaaa
def w84 : Nat := 0xfffcfffcfffcfffc
def w85 : Nat := 0xaa00aa00aa00aa00
def w86 : Nat := 0x3330333033303330
def w87 : Nat := 0xff88ff88
def w88 : Nat := 0xffff0000cccc
def w89 : Nat := 0xddccddccddccddcc
def w90 : Nat := 0xffccffccffcccccc
def w91 : Nat := 0xffccffccffcc0000
def w92 : Nat := 0xfff0ccc0fff0ccc0
def w93 : Nat := 0xff00fff0ff00fff0
def w94 : Nat := 0xfffffff0fffffff0
def w95 : Nat := 0xfffff0f0fffff0f0
def w96 : Nat := 0x3333330033333300
def w97 : Nat := 0xffff8888ffffff88
def w98 : Nat := 0x333333333333cccc
def w99 : Nat := 0xaaaaaaaaaaaaffaa
def w100 : Nat := 0xff00cc00ff00cccc
def w101 : Nat := 0xff88ff88ff888888
def w102 : Nat := 0x5555444455554444
def w103 : Nat := 0x888888888888ff88
def w104 : Nat := 0xffffdcdcffffdcdc
def w105 : Nat := 0xffffffff88888888
def w106 : Nat := 0x3333333322222222
def w107 : Nat := 0x505050505050f0f0
def w108 : Nat := 0xaaaaaaaaaaaa8888
def w109 : Nat := 0xffffffffffff5050
def w110 : Nat := 0xffffcccc
def w111 : Nat := 0xffccffcc
def w112 : Nat := 0xcc88cc88cc88cc88
def w113 : Nat := 0xf050f050f050f050
def w114 : Nat := 0x7700770077007700
def w115 : Nat := 0xf000c000f000c
def w116 : Nat := 0xff000000ff0000
def w117 : Nat := 0xffff00f0ffff00f0
def w118 : Nat := 65484
def w119 : Nat := 0xff00ff00ffff00
def w120 : Nat := 0xccccccccccccff00
def w121 : Nat := 0xffaaeeaaffaaeeaa
def w122 : Nat := 0xcc88cc88cc88ffaa
def w123 : Nat := 0xf0f0f0f0f0f0f000
def w124 : Nat := 0xdcdcdcdcdcdc0000
def w125 : Nat := 0x332200003322
def w126 : Nat := 0xffaaffaa
def w127 : Nat := 0xffff0000ffffcccc
def w128 : Nat := 0x3f3f3f3f3f3f0000
def w129 : Nat := 0xbbbbbbbbbbbb0000
def w130 : Nat := 0xffffffffffffc0c0
def w131 : Nat := 0xfff0fff0fff0000
def w132 : Nat := 0x3333333333333300
def w133 : Nat := 0xffff00aaffff00aa
def w134 : Nat := 0xfcfcfcfcfcfccccc
def w135 : Nat := 0xff0fff0fff0f0000
def w136 : Nat := 0xccccccccccccffcc
def w137 : Nat := 0xff33ff33ff330000
def w138 : Nat := 0xffcc0000ffcc
def w139 : Nat := 0xffff3300ffff3300
def w140 : Nat := 0xffffffff50505050
def w141 : Nat := 0x22aa22aa22aa22aa
def w142 : Nat := 0x30f030f030f030f0
def w143 : Nat := 0xccfcccfcccfcccfc
def w144 : Nat := 0xeeaaeeaaeeaaeeaa
def w145 : Nat := 0xccccccccfcfcfcfc
def w146 : Nat := 0x3333333333003300
def w147 : Nat := 0xffffc0c0ffffc0c0
def w148 : Nat := 0xaaaa0000aaaa
def w149 : Nat := 0xc0c0c0c0c0c0c0c
def w150 : Nat := 0xfc00fc00fc00fc00
def w151 : Nat := 0xf0a0f0a0f0a0f0a
def w152 : Nat := 0x333000003330
def w153 : Nat := 0xf0f0f0c0f0f0f0c
def w154 : Nat := 0xff0fff0cff0fff0c
def w155 : Nat := 0xff00fc00ff00fc
def w156 : Nat := 0xf0fff0fcf0fff0fc
def w157 : Nat := 0xff30ff30ff30ff30
def w158 : Nat := 0xfffff000fffff000
def w159 : Nat := 0xff50ff50ff50ff50
def w160 : Nat := 0x555555555555aaaa
def w161 : Nat := 0xff00ff00ff00cccc
def w162 : Nat := 0x880088008800ff00
def w163 : Nat := 0xccccccccffccff00
def w164 : Nat := 0xfcccfcccfccc0000
def w165 : Nat := 0xfcccfcccfcccf000
def w166 : Nat := 65450
def w167 : Nat := 0xdcdcdcdc
def w168 : Nat := 0x303000003030
def w169 : Nat := 0xcfcfcfcfcfcf0000
def w170 : Nat := 0xf0f0f0f0f0f03030
def w171 : Nat := 0xffffffffffff2222
def w172 : Nat := 0xffffffffffff4444
def w173 : Nat := 0xffffffffffff8888
def w174 : Nat := 0xffffccccffff0000
def w175 : Nat := 0x3333333333332222
def w176 : Nat := 0xffffffffffff00f0
def w177 : Nat := 0xfffffffffffff000
def w178 : Nat := 0xccccccccccccfcfc
def w179 : Nat := 0xddddddddddddcccc
def w180 : Nat := 0xffaaffaaffaacc88
def w181 : Nat := 0xffffffff33003300
def w182 : Nat := 0xffffffff00f000f0
def w183 : Nat := 0xfffffffff000f000
def w184 : Nat := 0xccccffccccccffcc
def w185 : Nat := 0xffffffff22222222
def w186 : Nat := 0xffffffff30303030
def w187 : Nat := 0xffffffff44444444
def w188 : Nat := 0xffffffffc0c0c0c0
def w189 : Nat := 0xffff00ccffff00cc
def w190 : Nat := 0xffff4444ffff4444
def w191 : Nat := 0xffffcc00ffffcc00
def w192 : Nat := 0x33ff33ff33ff0000
def w193 : Nat := 0x55ff55ff55ff0000
def w194 : Nat := 0xaaffaaffaaff0000
def w195 : Nat := 0xccffccffccff0000
def w196 : Nat := 0xccffccffccffcccc
def w197 : Nat := 0xff55ff55ff550000
def w198 : Nat := 0xa0a0a0a0a0a0a0a
def w199 : Nat := 0x300030003000300
def w200 : Nat := 0xf000f000f000f00
def w201 : Nat := 0xfffc0000fffc
def w202 : Nat := 0xffff3330ffff3330
def w203 : Nat := 0xaa008800aa0088
def w204 : Nat := 0xaaaaaaa8aaaaaaa8
def w205 : Nat := 0xfffffffcfffffffc
def w206 : Nat := 0xf0f0f000f0f0f00
def w207 : Nat := 0xff000000ff000000
def w208 : Nat := 0xaf00af00af00af00
def w209 : Nat := 0xddccddccddcc0000
def w210 : Nat := 0x50505050ffd8ffd8
def w211 : Nat := 0xffffccccffffff00
def w212 : Nat := 0xffffccccffffffcc
def w213 : Nat := 0xffffccfcffffccfc
def w214 : Nat := 0xffff0000ffffffcc
def w215 : Nat := 0xffffffffffff3030
def w216 : Nat := 0xf030f000f030f0
def w217 : Nat := 0x3333000033333030
def w218 : Nat := 0x3333101033331010
def w219 : Nat := 0x88888888cc88cc88
def w220 : Nat := 0xafaf8c8cafaf8c8c
def w221 : Nat := 0xf000f000fcccfccc
def w222 : Nat := 0xff0fcc0cff0fcc0c
def w223 : Nat := 0x88880000ff88
def w224 : Nat := 0xffeeffeeffeecccc
def w225 : Nat := 0x33223322
def w226 : Nat := 0xffff0000aaaa
def w227 : Nat := 0xffff0000ff00
def w228 : Nat := 0xffffffffdcdcdcdc
def w229 : Nat := 0xffffffffffff00aa
def w230 : Nat := 0xffffffffffff00cc
def w231 : Nat := 0xffffffffffff3300
def w232 : Nat := 0xffffffffffff5500
def w233 : Nat := 0xffffffffffffaa00
def w234 : Nat := 0xffffffffffffcc00
def w235 : Nat := 0xffff0000ffffaaaa
def w236 : Nat := 0xffff0000fffff0f0
def w237 : Nat := 0xff00ffaaff00ffaa
def w238 : Nat := 0xffc0ffc0ffc0ffc0
def w239 : Nat := 0xffffff00
def w240 : Nat := 0xbbaabbaabbaabbaa
def w241 : Nat := 0x3333222233332222
def w242 : Nat := 0xf0f0c0c0f0f0c0c0
def w243 : Nat := 0xffffffff00aa00aa
def w244 : Nat := 0xffffffff00cc00cc
def w245 : Nat := 0xffffffff55005500
def w246 : Nat := 0xffffffffaa00aa00
def w247 : Nat := 0xffffffffcc00cc00
def w248 : Nat := 0xffffeeeeffffeeee
def w249 : Nat := 0xcccccccc00cc00cc
def w250 : Nat := 0xffff2222ffff2222
def w251 : Nat := 0x50505050f050f050
def w252 : Nat := 0xdcdc0000dcdc
def w253 : Nat := 0xffff3322ffff3322
def w254 : Nat := 0xffffffff33223322
def w255 : Nat := 0xaaaaaaaaaaaa00aa
def w256 : Nat := 0x33003300
def w257 : Nat := 0xffffffffffccffcc

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w198,w23,w3],[w149,w37,w2],[w9,w53,w0],[0x2a2a2a2a2a2a2a2a,w3,w0],[0x3232323232323232,w2,w0],[0x4c4c4c4c4c4c4c4c,w2,w0],[0x5454545454545454,w3,w0],[0xa8a8a8a8a8a8a8a8,w3,w0],[w2,0xb0b0b0b0b0b0b0b0,w3],[w2,0xc8c8c8c8c8c8c8c8,w0],[w2,w3,0xd0d0d0d0d0d0d0d0],[w2,w3,0xf2f2f2f2f2f2f2f2],[w2,w3,0xf4f4f4f4f4f4f4f4],[w2,0xecececececececec,w0],[w3,0xeaeaeaeaeaeaeaea,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
def s0_d_3 : List (List Nat) := [[w198,w2,w3,w0],[w149,w2,w3,w0],[w20,w2,w3,w0],[w37,w2,w3,w0],[w57,w2,w3,w0],[w23,w2,w3,w0],[w9,w2,w3,w0],[w58,w2,w3,w0],[w2,w59,w3,w0],[w2,w3,w53,w0],[w2,w3,w0,0xfafafafafafafafa],[w2,w3,w0,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [0x73b62b2051b14310,764290]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
set_option maxRecDepth 16384 in
def s0_d_4 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [0x7135604a9280b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 779134624185977552
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(13107,5,[0,3,2],false)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[4,6,7,9,11],[0,1,2,3,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
theorem s1_n_5 : 1 = s1_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_2 : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (170,3,[1,2],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(170,3,[1,2],false)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 772379121664133816
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (255,3,[0,2,1],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,128,512,2048]
def s6_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[1,0,4,2,3,5,6]]
set_option maxRecDepth 16384 in
def s6_d_3 : List (List Nat) := [[w38,w2,w0,w13],[0xaa88aa88aa88aa88,w0,w1,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
theorem s6_n_3 : 2 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
def s6_d_4 : List (List Nat) := [[w38,w2,w3,w0,w1],[w2,w3,w0,w1,w17],[w2,w0,w1,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 9 [0x112435332]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
theorem s6_n_4 : 3 = s6_d_4.length := rfl
set_option maxRecDepth 16384 in
def s6_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 11 [0x42540e163e19e0]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 434041037028460038
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (15,3,[0,1],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(15,3,[0,1],false)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8,16,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [480]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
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
def s8_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 170013480133067356
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (255,3,[1,2,0],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (2570,3,[1,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(3855,4,[0,1,3],false),(43690,4,[1,3,2],false),(255,3,[1,2,0],false),(13107,5,[0,3,2],false),(2570,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
  · exact s9_s_3
  · exact s9_s_4
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(2,1,2)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,0,3)])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,64,512]
def s9_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[4,3,0,2,8,10,11,7,6,13,12,14,5,15,16,1],[9]]
set_option maxRecDepth 16384 in
def s9_d_2 : List (List Nat) := [[w79,w80,w24],[w80,w150,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 16384 in
theorem s9_n_2 : 2 = s9_d_2.length := rfl
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w79,w199,w2,w0],[w79,w2,w24,w17],[w80,w24,w1],[w80,w24,w1,w17],[w2,w150,w24,w17],[0x2aa02aa02aa02aa,w0,w24,w1],[0xaaa8aaa8aaa8aaa8,w0,w24,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 7 [0x6056005]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 7 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w2,w24,w1,w17],[w79,w2,w0,w24,w1],[w199,w2,w0,w24,w1],[w80,w3,w0,w1],[w80,w3,w0,w1,w17],[w2,w0,w150,w24,w1],[w2,w0,w24,w1,w84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 7) (nx := s9_x_3) (decHints s9_P 33 [0x10e01160b00a90e0,0xb090e0a05b005456,0x703b0b012]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 7 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w28,w2,w3,w0,w1],[w200,w2,w3,w0,w1],[w85,w2,w3,w0,w1],[w2,w3,w0,w1,w17],[w2,w0,w24,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 7) (nx := s9_x_4) (decHints s9_P 57 [0x76e030084e01e833,0x1e1b4b30035e031e,0x42e090b4e0337e0,0x1de0220e30e23e45,0xa63b2b0e2522]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 5 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
def s9_d_6 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 5) (nx := s9_x_5) (decHints s9_P 17 [0x10b10054ba1e01e1,0x62924e]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 49465430417325196
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1431655765,7,[3,1,4,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(858993459,6,[2,0,4,3],false),(21845,4,[3,1,2],false),(4042322160,6,[0,1,3,4],false),(1431655765,7,[3,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
  · exact s10_s_3
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,1,2)]),(3,[(1,0,2)]),(3,[(2,0,2)])]
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,7,10,11,12,13,15,16,17,18,19,21,23],[0,1,4,5,6,8,9,14,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,128,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s10_QM : List Nat := [1,2,16,32,64,256,512,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[3,0,2,1,4,5]]
set_option maxRecDepth 16384 in
def s10_d_7 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 16 [0xe20e107e15e026e0,218165]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 2908723652220280
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(858993459,7,[0,2,3,4],false)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,8,10,12,14,17,19],[0,1,2,7,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,256,1024,4096,16384,131072,524288]
def s11_QM : List Nat := [1,2,4,128,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s11_d_7 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [126944]) s11_cfg (LevelN_nil true s11_T 6) rfl rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 2170205185142300190
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (51,3,[0,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(51,3,[0,2],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16]
def s12_QM : List Nat := [1,32,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [736]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 242635132242887518
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (255,4,[1,0,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (4369,3,[2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (1285,3,[1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (51,3,[0,2],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(255,4,[1,0,2],false),(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(4369,3,[2,3],false),(21845,4,[1,2,3],false),(1285,3,[1,3],false),(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
  · exact s13_s_5
  · exact s13_s_6
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,64,256,512]
def s13_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[6,7,4,0,8,9,10,11,12,1,13,14,3,5,2]]
set_option maxRecDepth 16384 in
def s13_d_3 : List (List Nat) := [[w24,w11,w17],[w79,w2,w24,w17],[w79,w0,w24,w11],[w151,w3,w11,w17],[w151,w24,w1,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 3 [738]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
theorem s13_n_3 : 5 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := [[w2,w24,w1,w17],[w3,w0,w11,w17],[w0,w24,w1,w11],[w79,w2,w0,w24,w1],[w151,w3,w0,w1,w11],[w2,w0,w24,w1,w84],[w3,w0,w1,w11,0xfffafffafffafffa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 45 [0x140100e1511e0410,0xe0490220033701e,0x117800561100698,0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
theorem s13_n_4 : 7 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := [[w28,w3,w0,w1],[w149,w2,w0,w1],[w2,w3,w0,w24,w1],[w2,w3,w0,w1,w11],[w2,w3,w0,w1,w17],[w2,w0,w24,w1],[w3,w0,w1,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 75 [0x5e25e31e00e19e0,0x10e04e17e05e17e2,0x3e2000e35e02e29e,0x305e14013e0536e0,0xe040112e06ae01e,0xb00e35ce160e17a1,919552]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
theorem s13_n_5 : 7 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 20 [0xa61142b0b71e02e2,0x31b82e11b53b]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
theorem s13_n_6 : 1 = s13_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 2893606913523066920
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (170,3,[1,2],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(170,3,[1,2],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32]
def s14_QM : List Nat := [1,2,4,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [480]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 210546495264129772
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s15_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(3855,4,[0,1,3],false),(13107,4,[0,2,3],false),(43690,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,512]
def s15_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[1,2,0]]
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 8 [0x1e27e07e13e0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 191405904785572520
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(3855,4,[0,1,3],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,512]
def s16_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2272]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 787016043794795244
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,512,2048]
def s17_QM : List Nat := [1,2,16,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 5 5 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[2,1,6,5,3,0,4,7]]
set_option maxRecDepth 16384 in
def s17_d_3 : List (List Nat) := [[w80,w3,w0,w1],[w2,0xcfcccfcccfcccfcc,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
theorem s17_n_3 : 2 = s17_d_3.length := rfl
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := [[w200,w2,w3,w0,w1],[w2,w3,w0,w1,w17],[w2,w0,w1,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 8 [0x55440312]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
theorem s17_n_4 : 3 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 11 [0x36260e173e1be0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 2870515623146168
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (252645135,5,[0,1,4,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (255,3,[0,2,1],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(252645135,5,[0,1,4,3],false),(43690,4,[2,1,3],false),(168430090,4,[1,4,3],false),(11141290,4,[1,2,4],false),(16711935,6,[0,1,2,4],false),(2863311530,7,[1,2,3,4],false),(50529027,4,[0,3,4],false),(3855,4,[0,1,3],false),(65535,6,[0,2,3,1],false),(3342387,4,[0,2,4],false),(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
  · exact s18_s_3
  · exact s18_s_4
  · exact s18_s_5
  · exact s18_s_6
  · exact s18_s_7
  · exact s18_s_8
  · exact s18_s_9
  · exact s18_s_10
  · exact s18_s_11
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,0,3)]),(6,[(1,1,3)]),(6,[(1,0,1)]),(5,[(1,1,2)]),(6,[(1,0,1),(1,0,3)]),(7,[]),(8,[]),(4,[(1,0,2)]),(6,[(1,0,1),(1,1,2)]),(9,[(1,1,3)]),(6,[(1,0,1),(1,2,4)]),(10,[]),(6,[(1,0,1),(1,3,4)]),(11,[]),(6,[(1,0,2)]),(9,[(1,2,3)]),(6,[(1,0,2),(1,0,3)]),(6,[(1,0,2),(1,3,4)]),(9,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(5,[(1,1,3)]),(6,[(1,0,3),(3,1,4)]),(9,[]),(6,[(1,0,3),(1,2,3)]),(10,[(0,0,2)]),(6,[(1,0,3),(3,2,4)]),(9,[(3,2,3)]),(6,[(1,1,2),(1,0,3)]),(3,[(1,0,1)]),(5,[(2,2,3),(1,1,3)]),(9,[(3,2,3),(1,1,4)]),(6,[(1,0,3),(1,2,3),(1,1,2)]),(6,[(1,0,3),(1,1,2),(3,3,5)]),(6,[(1,0,3),(1,1,4)]),(6,[(1,0,3),(1,2,3),(3,2,4)]),(6,[(1,0,3),(1,2,4)]),(5,[(1,1,3),(0,0,4)]),(6,[(2,0,3)]),(6,[(2,0,3),(1,1,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(3,0,4)]),(5,[(1,2,3)]),(6,[(1,1,2),(1,1,3)]),(6,[(1,2,3),(1,1,2)]),(6,[(1,1,2),(1,3,4)]),(6,[(1,1,2),(3,3,4)]),(5,[(2,2,3)]),(6,[(1,2,3)]),(6,[(1,2,3),(3,0,4)]),(6,[(1,2,3),(3,1,4)])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,7,9,12,13,17,19],[0,1,2,6,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,128,512,4096,8192,131072,524288]
def s18_QM : List Nat := [1,2,4,64,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 58 58 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[14,13,19,4,1,8,21,36,28,30,6,31,10,47,9,22],[55,7,58,29,45,33,59,60,43,23,34,61,63,64,3,62],[66,65,12,35,41,25,68,67,20,46,24,53,48,71,75,70],[69,72,73,74,76,5,39,18,52,51,16,50,57,32,37,77],[79,78,11,56,15,84,85,82,40,42,80,44,81,83,54,38],[17,26,95,92,93,86,94,91,87,98,88,96,90,97,89,0],[49,27,100,2,99,101,110,107,104,106,118,122,113,115,120,117],[121,103,114,119,116,108,109,102,112,111,105]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w30,w115,w2,w1,w7],[w115,w2,w0,w7,w12],[w2,w24,w17,w7,w12],[w30,w29,w2,w17,w7],[w201,w2,w0,w1,w7],[w29,w54,w3,w0,w4],[w29,w54,w0,w4,w7],[w2,w0,w1,w202,w7],[w2,w17,w7,w66,w12],[w152,w29,w2,w0,w4],[w30,w153,w2,w1,w7],[w30,w54,w0,w1,w7],[w30,w2,w1,w154,w7],[w30,w2,w1,w92,w7],[w55,w29,w2,w3,w0],[w55,w29,w2,w0,w7],[w29,w86,w2,w0,w4],[w29,w2,w0,w93,w7],[w155,w2,w0,w7,w12],[w2,w3,w0,w92,w12],[w2,w0,w156,w7,w12],[w2,w0,w92,w7,w12],[w203,w54,w3,w0,w4],[w203,w54,w0,w4,w7],[w60,0xf0ffcfc0f0ffcfc,w2,w1,w7],[0x8a8a8a888a8a8a88,w3,w0,w1,w4],[w204,w3,w0,w1,w4],[w204,w0,w1,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 8 [0x20f90f2120e141f]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 28 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
def s18_d_5 : List (List Nat) := [[w2,w3,w0,w1,w4,w205],[w55,w2,w3,w0,w1,w94],[w29,w2,w3,w0,w4,w44],[w29,w2,w0,w4,w7,w44],[w60,w2,w3,w1,w4,w66],[w60,w2,w1,w4,w7,w66],[w86,w2,w0,w1,w84,w4],[w2,w3,w1,w17,w4,w66],[w2,w0,w1,w84,w4,w7],[w152,w2,w3,w0,w1,w4],[w30,w2,w1,w17,w7],[w115,w2,w3,w0,w1,w4],[w115,w2,w0,w1,w4,w7],[w2,w3,w0,w17,w7,w12],[w2,w3,w24,w17,w4,w12],[w2,w0,w24,w1,w7,w12],[w2,w0,w1,w4,w7,w205],[w2,w0,w17,w7,w12],[w2,w24,w1,w17,w4,w7],[w30,w29,w2,w0,w1,w7],[w30,w60,w2,w1,w7],[w30,w2,w0,w1,w7,w44],[w55,w2,w3,w0,w1,w7],[w55,w2,w3,w0,w17,w12],[w55,w2,w3,w1,w17,w95],[w55,w2,w0,w1,w17,w7],[w55,w2,w0,w1,w7],[w29,w2,w3,w0,w17,w4],[w29,w2,w3,w0,w7,w12],[w29,w2,w0,w13,w4,w7],[w29,w2,w0,w17,w4,w7],[w29,w2,w0,w7,w12],[w60,w2,w0,w1,w7,w12],[w60,w2,w24,w1,w4,w7],[w206,w2,w3,w24,w1,w4],[w86,w2,w0,w1,w4,w7],[w86,w2,w24,w1,w17,w4],[w2,w0,w1,w93,w7],[w2,w0,w1,w7,w66,w12],[w2,w0,w1,w7,w12,w94],[w2,w1,w17,w4,w7,w66],[w152,w2,w0,w1,w4,w7],[w201,w2,w3,w0,w1,w4],[w155,w2,w3,w0,w1,w4],[w155,w2,w0,w1,w4,w7],[w60,w2,w0,w1,0xffff0c0cffff0c0c,w7],[w153,w2,w3,w0,w1,w4],[w153,w2,w0,w1,w4,w7],[0x3333333033333330,w2,w3,w0,w1,w4],[w54,w3,w0,w1,w4],[w54,w3,w0,w1,w4,w7],[w54,w3,w0,w1,w4,w12],[w54,w3,w0,w1,w4,w44],[w54,w0,w1,w4,w7],[w54,w0,w1,w4,w7,w44],[w2,w3,0xccccfffcccccfffc,w0,w1,w4],[w2,w3,0xcfcfcfcccfcfcfcc,w0,w1,w4],[w2,w3,w0,w156,w1,w4],[w2,w3,w0,0xf3f3f3f0f3f3f3f0,w1,w4],[w2,w3,w0,w1,w154,w4],[w2,w3,w0,w1,w92,w4],[w2,w3,w0,w1,w4,w202],[w2,w0,w156,w1,w4,w7],[w2,w0,w1,w154,w4,w7],[w2,w0,w1,w92,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 28) (nx := s18_x_4) (decHints s18_P 203 [0xe1422c11c113a0f,0xf3e761e13c4c3ca4,0xbb7b01107b2d0c30,0xe1cb3cb1140f10cb,0x5c223ebd4c5b0f0,0xcb1e12e0bb50f61e,0x1fc0f10c7b13d220,0x775d221e77b4d775,0x1d0fd0f0e06d11bc,0x8d17d30fd0fd0f3e,0xfe0fcc7d0c11226d,0xe0fe0f1e6bb60fe0,0xd06c140e162bb266,0xd215c223d30f7e78,0xcc6c11205c0e0119,0xacbc120e19d104c4,0xc20f20f61f61ff0f,0xfdb11fdb1c301f1,0x62f2c0e01f5d61f2,0x613321f20f2c562f,0xf141f41f116c40f6,0x1050f2d2124d60]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
theorem s18_n_5 : 65 = s18_d_5.length := rfl
set_option maxRecDepth 16384 in
def s18_d_6 : List (List Nat) := [[w2,w3,w0,w1,w84,w4],[w2,w3,w0,w1,w4,w66],[w2,w3,w0,w1,w4,w44],[w2,w3,w0,w1,w4,w94],[w45,w2,w0,w1,w17,w4],[w30,w2,w3,w1,w17,w4],[w30,w2,w0,w1,w7],[w37,w2,w3,w1,w17,w4],[w2,w3,w0,w24,w1,w4,w12],[w2,w3,w0,w1,w13,w4,w95],[w2,w3,w0,w1,w17,w4,w7],[w2,w3,w0,w1,w7,w12],[w2,w3,w0,w17,w4,w12],[w2,w3,w24,w1,w17,w4],[w2,w3,w1,w17,w4,w95],[w2,w0,w24,w1,w4,w7],[w2,w0,w1,w13,w4,w7],[w2,w0,w1,w17,w4,w7],[w2,w0,w1,w7,w12],[w55,w2,w3,w0,w1,w17,w4],[w55,w2,w3,w0,w1,w4],[w29,w2,w3,w0,w1,w4],[w29,w2,w3,w0,w1,w4,w7],[w29,w2,w0,w1,w4,w7],[w60,w2,w3,w0,w1,w4],[w60,w2,w3,w0,w1,w4,w7],[w60,w2,w0,w1,w4,w7],[w206,w2,w3,w0,w1,w4],[w86,w2,w3,w0,w1,w17,w4],[w86,w2,w3,w0,w1,w4],[w96,w2,w3,w0,w1,w4],[0x8a8a8a8a8a8a8a8a,w3,w0,w1,w4],[w2,w3,w0,w1,w93,w4],[w2,w3,w0,w1,w157,w4],[w2,w3,w0,w1,w17,w84,w4],[w2,w3,w0,w1,w17,w4,w94],[w2,w3,w0,w1,w4,w7,w66],[w2,w3,w0,w1,w4,w7,w44],[w2,w3,w0,w1,w4,w12,w44],[w2,w3,w0,w1,w4,w12,w94],[w2,w3,w0,w157,w4],[w2,w0,w1,w4,w7,w66],[w2,w0,w1,w4,w7,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 65) (nx := s18_x_5) (decHints s18_P 640 [0xc11e25c2c0e13ecd,0xc3e05edc3c72f7b3,0xc11a2fa7ba4c3e06,0xb222eacc2fb2f0ea,0x2cb2d2f17b166ebe,0x66e2f17b1003edd2,0xe15eec06e1bb0e0,0xe62e1337e00e2,0xf8e75e0bc00e13e3,0x5e1bc00fe745e171,0x340f30f50f30f60f,0x3e3001e23e1adad3,0xb181f16d7d5e01e1,0x5c0e109d027b0617,0xb0f22d16c1191f1,0x5e0b5dcc7bf2ff0f,0x60e282202e2027d0,0x23c3ca1f0e21122d,0x3d02d06d3eed2e,0x24e011f0062e01e2,0xf1e19db1f4e13efd,0x70f6d0e16ca11e70,0x4e06c00113e00f00,0xf82f661e0c0f0e02,0x1e02e19d447e7c82,0xe11e090f15c1c1f,0x15c15efc4007d5e0,0xe20eebd1f2e21e12,0xe07e8c110e62eeb0,0x80e0e1fbc1e00e20,0x21f1e0f1f0e83d0,0x114d92f8d03f0a0f,0x2f00e83d8802fe0b,0xe8660022f0012f00,0x210e20e80e3c32f1,0xd0bb11fc0f21f002,0xbb4e011cc13f11e0,0xf1e0a0f0f0f1e0d0,0x90f2efb1eab31f31,0xb3e2cb15d23f190f,0xfbfb2b0ffbfb1e2a,0xba1f28d1f0e26688,0x80c14d33f11eab2c,0xffb8f1f1eab3e22e,0x2880c0e832ffb840,0xd43f214c4e01e8b2,0x7e01e18b8b3e1665,0x1e8b14c110c1f0e1,0xe463f664d53f201c,0xc160f1e01e8b2e10,0xf11e10f10012f001,0x1f10f10f6e061673,0x1b1f0e1221e60e08,0x83f09e12c1e1d12c,0x91f0e20e11e1d0cc,0x211693f1261e80f1,0x3e104fe31e680f5e,0xde071f04e13e3de0,0x122c102fe05e15e3,0xf114c11010bb0061,0x83cb3f22cb2625a3,0xf31f06622f22fb66,0xe9cde03e104fe331,0x1c2e051f0e0e1f7,0x4e1c3f28d2002f1c,0xeb2edbe3fd3f2edb,0x80c2e8f3f18d150f,320012]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 16384 in
theorem s18_n_6 : 43 = s18_d_6.length := rfl
set_option maxRecDepth 16384 in
def s18_d_7 : List (List Nat) := [[w45,w2,w0,w1,w4],[w30,w2,w3,w0,w1,w4],[w38,w2,w3,w0,w1,w4],[w37,w2,w3,w0,w1,w4],[w2,w3,w0,w24,w1,w4],[w2,w3,w0,w1,w13,w4],[w2,w3,w0,w1,w17,w4],[w2,w3,w0,w1,w4,w7],[w2,w3,w0,w1,w4,w95],[w2,w3,w0,w1,w4,w12],[w2,w0,w1,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 43) (nx := s18_x_6) (decHints s18_P 306 [0x5e9214c1be9b5de4,0xe020e112f8e18e3,0x1c3e12c04e108fe3,0xfe35e0a7e18e3be0,0xb2e37e027e07e104,0xe1fc1f7e132f2e36,0x5e109fe35e0aa1e1,0xe10afe1bae06c3e0,0xe151f5e12d5e17dd,0xe1bb0e1a0e17b0,0x8dde208fe4b025c0,0x2eb1cc122117b7e2,0x110afe2b00e2cb7e,0x81f0e211ea6c112d,0x13dbc1d1fa1f117b,0x6d002ead1aa0e04c,0x1f000ea4da2e01c1,0xefe50060f40f0c9,0xe48d0e400e47d0e4,0x11e921bc2e05e480,0xc0f21f11bbb1f0e0,0x22cb71f220e95d99,0xafe3b0e42f50ff0f,0x1bb6e052f1cc2e10,0x52f0c02fe06d1e01,0x25c008fe5b2e052f,0xf221e99d95d92e20,0xea4daaf1f622cb02,0xab0f6000c22f3e00,0x803d002fe523e93e,0x99a0f092f002c1e9,0xe411f872f80e99d]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 16384 in
theorem s18_n_7 : 11 = s18_d_7.length := rfl
set_option maxRecDepth 16384 in
def s18_d_8 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 11) (nx := s18_x_7) (decHints s18_P 28 [0x41c40c44c400fe6b,0xacb2ca97b4bc6c4a,0x9acc99bb5c9]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_x_8 := toC16 s18_d_8
set_option maxRecDepth 16384 in
theorem s18_n_8 : 1 = s18_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 7668058320836127338
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (240,3,[0,1],false) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(240,3,[0,1],false)]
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
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64]
def s19_QM : List Nat := [1,4,16,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [736]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 551699372617238440
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(3855,4,[3,0,1],false),(13107,4,[0,3,2],false),(43690,4,[1,2,3],false)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,256,512,1024]
def s20_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def s20_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 8 [0x1e11e23e1be0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 502721979333871354
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s21_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
def s21_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 10 [0x7e03e11e03e11e2]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 1880844493789993498
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (51,3,[0,2],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(51,3,[0,2],false)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16]
def s22_QM : List Nat := [1,4,32,64,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 3 5 32 1057 32767 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [480]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 241509215155913562
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (51,3,[0,2],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (204,3,[0,2],false) := mkSlice (w := 2) s23_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(21845,4,[2,1,3],false),(51,3,[0,2],false),(204,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,64,256,512]
def s23_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[1,0,2]]
set_option maxRecDepth 16384 in
def s23_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 6 [0x9e05e27e1]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 2229315832208432880
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s24_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,128,512,1024,2048,4096]
def s24_QM : List Nat := [1,2,4,8,256,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def s24_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 5 [0x2e020e1]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 16993416067702636
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (2863311530,6,[1,4,2,3],false) := mkSlice (w := 1) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (16711935,5,[0,4,1,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (15728880,4,[0,4,1],false) := mkSlice (w := 4) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (61680,4,[1,3,0],false) := mkSlice (w := 4) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s25_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(858993459,6,[2,0,4,3],false),(1431655765,6,[1,2,3,4],false),(2863311530,6,[1,4,2,3],false),(16711935,5,[0,4,1,2],false),(15728880,4,[0,4,1],false),(61680,4,[1,3,0],false),(1431633920,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
  · exact s25_s_4
  · exact s25_s_5
  · exact s25_s_6
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(2,[(1,0,3)]),(3,[]),(4,[]),(5,[(1,0,1)]),(6,[(1,0,2)]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,8,9,10,11,12,14,18,19,20,21],[0,1,4,7,13,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,256,512,1024,2048,4096,16384,262144,524288,1048576,2097152]
def s25_QM : List Nat := [1,2,16,128,8192,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 11 11 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[6,0,1,2,4,9,5,7,3,8,10,11]]
set_option maxRecDepth 16384 in
def s25_d_6 : List (List Nat) := [[w2,w0,w1,w13,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 16 [0x72e61de0885e47e0,31127]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
theorem s25_n_6 : 1 = s25_d_6.length := rfl
set_option maxRecDepth 16384 in
def s25_d_7 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 1) (nx := s25_x_6) (decHints s25_P 18 [0x4e10b3e1226e36e2,0x5aa2e51e0]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 16384 in
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 2228752873664945902
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s26_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s26_s_0
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096]
def s26_QM : List Nat := [1,16,256,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2016]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 16384 in
theorem s26_n_4 : 1 = s26_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 13599952493558414524
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (85,3,[1,2],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(85,3,[1,2],false)]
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
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,128]
def s27_QM : List Nat := [1,2,64]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 7 5 3 8 4681 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s27_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [480]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 863578405709024252
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (4369,3,[2,3],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
set_option maxRecDepth 16384 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s28_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_P : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def s28_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 13 [0x1e13e032e21e05e1,480]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 13176959667196
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(65535,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s29_s_0
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s29_QM : List Nat := [1,2,1024,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s29_d_6 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [159712]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
theorem s29_n_6 : 1 = s29_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 52918103087775932
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (255,4,[0,1,2],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s30_s_0
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,16,32,128]
def s30_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s30_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2016]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
theorem s30_n_4 : 1 = s30_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 168324604502606422
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (255,4,[1,2,0],false) := mkSlice (w := 0) s31_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(255,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,16,64,512]
def s31_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s31_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1248]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 16384 in
theorem s31_n_4 : 1 = s31_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 17220338886723170042
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s32_QM : List Nat := [1,4,256,4096]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 15 12 4 16 18764998447377 281474976710655 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s32_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 16384 in
theorem s32_n_3 : 1 = s32_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 12316407014408104684
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s33_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 16918030148870662856
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s34_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s34_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
set_option maxRecDepth 16384 in
theorem s34_n_3 : 1 = s34_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 16927623387825242056
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (4042322160,4,[1,0,3,4],false) := mkSlice (w := 4) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (252645135,4,[0,3,1,4],false) := mkSlice (w := 0) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_Z : List SliceD := [(4042322160,4,[1,0,3,4],false),(252645135,4,[0,3,1,4],false),(16711935,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ p ∈ s35_Z, SliceProp true s35_R s35_T p := by
  intro p hp
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
set_option maxRecDepth 16384 in
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,4,5,16,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s35_QM : List Nat := [1,2,4,16,32,65536,262144,1048576,16777216,67108864,268435456]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s35_P : List (List Nat) := [[0,1,3,2]]
set_option maxRecDepth 16384 in
def s35_d_4 : List (List Nat) := [[w2,w3,w0,w4,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 16384 in
theorem s35_n_4 : 1 = s35_d_4.length := rfl
set_option maxRecDepth 16384 in
def s35_d_5 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 1) (nx := s35_x_4) (decHints s35_P 6 [0x320110]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 16384 in
theorem s35_n_5 : 1 = s35_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 1923066384551516848
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s36_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (8738,3,[2,3],false) := mkSlice (w := 1) s36_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_Z : List SliceD := [(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(8738,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_Z_ok : ∀ p ∈ s36_Z, SliceProp true s36_R s36_T p := by
  intro p hp
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s36_s_0
  · exact s36_s_1
  · exact s36_s_2
set_option maxRecDepth 16384 in
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[4,5,7,9,11,12],[0,1,2,3,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [16,32,128,512,2048,4096]
def s36_QM : List Nat := [1,2,4,8,64,256,1024,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s36_P : List (List Nat) := [[2,1,0]]
set_option maxRecDepth 16384 in
def s36_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 6 [0x1e22e103fe0]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
set_option maxRecDepth 16384 in
theorem s36_n_5 : 1 = s36_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 12461650318627745008
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s37_B s27_B s27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_Z_ok : ∀ p ∈ s37_Z, SliceProp true s37_R s37_T p := by
  intro p hp
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s37_s_0
set_option maxRecDepth 16384 in
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s37_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s37_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s37_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [1504]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
set_option maxRecDepth 16384 in
theorem s37_n_4 : 1 = s37_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 139050760241283566
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s38_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_Z_ok : ∀ p ∈ s38_Z, SliceProp true s38_R s38_T p := by
  intro p hp
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s38_s_0
set_option maxRecDepth 16384 in
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [2,4,8,32,64,128,256]
def s38_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s38_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [2272]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
set_option maxRecDepth 16384 in
theorem s38_n_4 : 1 = s38_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 1150687262887383032
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s39_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_Z : List SliceD := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_Z_ok : ∀ p ∈ s39_Z, SliceProp true s39_R s39_T p := by
  intro p hp
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s39_s_0
set_option maxRecDepth 16384 in
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [8,16,32,64,128,256,512,1024,2048]
def s39_QM : List Nat := [1,2,4,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s39_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s39_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [2784]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
set_option maxRecDepth 16384 in
theorem s39_n_4 : 1 = s39_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 121578223391731392
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (858993459,6,[0,2,4,3],false) := mkSlice (w := 0) s40_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s40_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s40_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s40_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (252645135,5,[0,1,4,3],false) := mkSlice (w := 0) s40_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s40_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s40_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s40_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s40_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s40_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (5570645,4,[1,4,2],false) := mkSlice (w := 0) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_11 : SliceProp true s40_R s40_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s40_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_12 : SliceProp true s40_R s40_T (84215045,4,[4,1,3],false) := mkSlice (w := 0) s40_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_Z : List SliceD := [(858993459,6,[0,2,4,3],false),(1431655765,6,[1,3,2,4],false),(16711935,5,[0,1,4,2],false),(4278255360,5,[0,1,2,4],false),(252645135,5,[0,1,4,3],false),(808464432,4,[0,3,4],false),(3435973836,6,[0,2,3,4],false),(4042322160,6,[0,1,3,4],false),(2863311530,5,[1,2,3,4],false),(251662080,4,[0,1,4],false),(5570645,4,[1,4,2],false),(1426085120,4,[1,2,4],false),(84215045,4,[4,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_Z_ok : ∀ p ∈ s40_Z, SliceProp true s40_R s40_T p := by
  intro p hp
  simp only [s40_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s40_s_0
  · exact s40_s_1
  · exact s40_s_2
  · exact s40_s_3
  · exact s40_s_4
  · exact s40_s_5
  · exact s40_s_6
  · exact s40_s_7
  · exact s40_s_8
  · exact s40_s_9
  · exact s40_s_10
  · exact s40_s_11
  · exact s40_s_12
set_option maxRecDepth 16384 in
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,1)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(3,0,1),(1,3,4)]),(6,[(3,0,1),(1,2,4)]),(1,[(1,1,2)]),(0,[(3,0,1),(2,3,4)]),(6,[(3,0,1),(2,2,4)]),(1,[(2,1,2)]),(1,[(1,2,3)]),(0,[(3,0,1),(1,2,4)]),(1,[(3,2,3)]),(8,[]),(7,[(0,0,3)]),(0,[(3,0,1),(2,2,4)]),(6,[(3,0,1)]),(9,[]),(6,[(1,0,2)]),(10,[]),(11,[]),(6,[(3,0,2)]),(7,[(3,0,2)]),(6,[(1,0,3)]),(12,[]),(7,[(1,0,3)]),(6,[(3,0,3)]),(7,[(3,0,3)]),(6,[(0,1,2)]),(7,[(2,2,3)]),(6,[(2,1,2)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(6,[(0,2,3)]),(7,[(0,2,3)]),(0,[(1,2,3),(3,0,4)]),(6,[(1,2,3),(3,0,4)]),(6,[(1,2,3)]),(0,[(3,2,3),(2,1,4)]),(6,[(2,2,3),(2,1,4)]),(6,[(2,2,3)]),(6,[(3,2,3)])]
set_option maxRecDepth 16384 in
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[6,7,9,10,11,13,14,15,16,17,18,19,21,23,24],[0,1,2,3,4,5,8,12,20,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216]
def s40_QM : List Nat := [1,2,4,8,16,32,256,4096,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 59 59 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s40_P : List (List Nat) := [[34,36,37,41,15,30,17,16,14,20,19,0,26,23,43,31],[46,39,44,27,4,59,22,49,57,47,33,38,5,9,12,7],[1,6,8,51,10,42,11,32,28,60,40,52,53,24,25,29],[55,56,21,18,65,67,66,13,58,70,63,68,64,3,45,69],[61,48,50,2,35,62,54,71]]
set_option maxRecDepth 16384 in
def s40_d_5 : List (List Nat) := [[0xffff0000ffff00,w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
def s40_x_5 := toC16 s40_d_5
set_option maxRecDepth 16384 in
theorem s40_n_5 : 1 = s40_d_5.length := rfl
set_option maxRecDepth 16384 in
def s40_d_6 : List (List Nat) := [[w8,w116,w2,w3,w0,w4],[w2,w3,w0,w207,w4,w12],[0xfff00000fff0000,w2,w3,w0,w1,w4],[0x5555550055555500,w3,w0,w1,w4],[w2,w208,w3,w0,w4],[w2,0xafaf0000afaf0000,w3,w0,w1,w4],[w2,w3,0xf0f000f0f0f000f0,w1,w4],[w2,w3,w0,w1,0xff0f0000ff0f0000,w4],[w2,w3,w0,w1,w4,w117],[w2,w3,w0,w1,w4,w67],[w2,w3,w0,w1,w4,w158],[w2,w3,w0,w159,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 1) (nx := s40_x_5) (decHints s40_P 150 [0x743e241e70e4ab74,0xde00baa0b1e144ab,0xe01d0d1d0d5e0de5,0xd3d2d1e6be4de1b9,0xe54d4d2e51e63d2,0x7740e61e4b0baa0b,0x4b4b664b0ecc0e64,0xd5d6d5d1e402fe36,0xbe0a0ba0b1e29e06,0x5b5b0e6a0ba0b3e2,0xedc3e8b5e75b2e6,0x1e16674743e6a0ba,0xebb2b2bbe0a0ba0b,0x1e71e61e2b77e2b0,0x1e75e6bb7dbb7d]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_x_6 := toC16 s40_d_6
set_option maxRecDepth 16384 in
theorem s40_n_6 : 12 = s40_d_6.length := rfl
set_option maxRecDepth 16384 in
def s40_d_7 : List (List Nat) := [[w30,w2,w3,w0,w1,w4],[w8,w2,w3,w0,w1,w4],[w38,w2,w3,w0,w1,w4],[w116,w2,w3,w0,w1,w4],[w23,w2,w3,w0,w1,w4],[w41,w2,w3,w0,w1,w4],[0x5555000055550000,w2,w3,w0,w1,w4],[w2,w3,w39,w0,w1,w4],[w2,w3,0xf0f00000f0f00000,w0,w1,w4],[w2,w3,w0,w207,w1,w4],[w2,w3,w0,w1,w11,w4],[w2,w3,w0,w1,w4,w68],[w2,w3,w0,w1,w4,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := levelStep_fast (nl := 12) (nx := s40_x_6) (decHints s40_P 419 [0x8dae02c2c0ecb8e3,0x2ccb2c1e003fe38d,0xedb8e11e097e6cb,0x49d61e4991e43c3c,0x1e405b5b0ce1222e,0x5b05b2e0db3cdb3c,0x4c4c0eeb8e2ab3e4,0x902fe3bd0e7ad6e0,0x9e0eb4ceb4c2e00e,0xb0b1e7aa9e21e79,0xdddcd5e0ce211ae0,0xc0efb3e5abbe0ddc,0xe6fd2e0ed5e05c5,0x92e81e510f0e600f,0x1e0991e61e83e01e,0x3e0995e0fb5cfb5c,0xe6b440e20e0c3e5,0x84e57e24422443e2,0xc20f1e406b6b053e,0xe46b06b2e00c20f0,0xb0e51c1c0e3b3e51,0x3b3e10e20e5330e7,0x37b7b1c84e57e81e,0x12213b1c3b1c1221,0xa09fe121217b37b3,0xf6c30f6c7e06c6c,0xce050f0e640f6e03,0x60b67c7ca6a09fe3,0xf7c60f7c1e0993e,0x14e0991e62e9ae06,0x9ca0e408c8c006fe,0x470f9c70f9c3e49c,0xe48c08c03e40090e,0x2fe11e51e4ec0e72,0x90f80fa1e7116e00,0x1771106fe090f80f,0xacac9b1e500fe871,0xbfc9bfc9b1229bfc,0xc3ac31221a2e59b9,0x2e511212192e533a,0xc5e0a0f4e2805fe2,0x2e7bcbcb0fbcb0fb,0x445e7ec00fe0a]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_x_7 := toC16 s40_d_7
set_option maxRecDepth 16384 in
theorem s40_n_7 : 13 = s40_d_7.length := rfl
set_option maxRecDepth 16384 in
def s40_d_8 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_8 : LevelN true s40_T 8 s40_d_8 := levelStep_fast (nl := 13) (nx := s40_x_7) (decHints s40_P 40 [0x840f8fd9980baa0b,0xba990b9d8ed810f,0x50f9bda0ba0ba0ba,0xfecc0f00f9ab9ad9,160]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
def s40_x_8 := toC16 s40_d_8
set_option maxRecDepth 16384 in
theorem s40_n_8 : 1 = s40_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 9 := lowSearch s40_B s40_l_8 (by decide +kernel)

def s41_T : Nat := 272471935047697352
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s41_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_Z : List SliceD := [(21845,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_Z_ok : ∀ p ∈ s41_Z, SliceProp true s41_R s41_T p := by
  intro p hp
  simp only [s41_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s41_s_0
set_option maxRecDepth 16384 in
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [8,64,128,256,512]
def s41_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s41_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s41_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [53216]) s41_cfg (LevelN_nil true s41_T 4) rfl rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
set_option maxRecDepth 16384 in
theorem s41_n_5 : 1 = s41_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 6 := lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T : Nat := 282605188830462956
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s42_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (1285,3,[1,3],false) := mkSlice (w := 0) s42_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_Z : List SliceD := [(13107,4,[0,3,2],false),(43690,4,[1,2,3],false),(1285,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_Z_ok : ∀ p ∈ s42_Z, SliceProp true s42_R s42_T p := by
  intro p hp
  simp only [s42_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s42_s_0
  · exact s42_s_1
  · exact s42_s_2
set_option maxRecDepth 16384 in
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [4,8,32,64,128,256,512]
def s42_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s42_P : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def s42_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 12 [0xe05e11e0225e03e1,1]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
set_option maxRecDepth 16384 in
theorem s42_n_5 : 1 = s42_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T : Nat := 7877588497988768
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s43_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (858993459,6,[2,0,3,4],false) := mkSlice (w := 0) s43_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (252645135,6,[1,0,4,3],false) := mkSlice (w := 0) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (1431655765,6,[2,3,1,4],false) := mkSlice (w := 0) s43_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (3435973836,6,[0,3,2,4],false) := mkSlice (w := 2) s43_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s43_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (4042322160,5,[0,3,1,4],false) := mkSlice (w := 4) s43_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_7 : SliceProp true s43_R s43_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) s43_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_8 : SliceProp true s43_R s43_T (4294901760,4,[3,2,1,0],true) := mkSlice (w := 16) s43_B s32_B s32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_Z : List SliceD := [(16711935,6,[0,1,4,2],false),(858993459,6,[2,0,3,4],false),(252645135,6,[1,0,4,3],false),(1431655765,6,[2,3,1,4],false),(3435973836,6,[0,3,2,4],false),(2863311530,6,[1,2,3,4],false),(4042322160,5,[0,3,1,4],false),(15728880,4,[0,1,4],false),(4294901760,4,[3,2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_Z_ok : ∀ p ∈ s43_Z, SliceProp true s43_R s43_T p := by
  intro p hp
  simp only [s43_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s43_s_0
  · exact s43_s_1
  · exact s43_s_2
  · exact s43_s_3
  · exact s43_s_4
  · exact s43_s_5
  · exact s43_s_6
  · exact s43_s_7
  · exact s43_s_8
set_option maxRecDepth 16384 in
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,1,3)]),(4,[(1,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1),(1,1,2)]),(1,[(1,1,2),(1,0,2)]),(5,[(1,1,2)]),(6,[(1,0,1)]),(3,[(1,0,1)]),(7,[]),(2,[(2,1,3)]),(1,[(2,1,2)]),(4,[(2,0,1)]),(1,[(1,0,2)]),(4,[(1,1,2)]),(2,[(0,2,3)]),(1,[(1,0,3)]),(4,[(1,2,3)]),(3,[(1,0,3)]),(5,[(1,1,3)]),(1,[(3,0,3)]),(4,[(3,2,3)]),(3,[(3,0,3)]),(5,[(3,1,3)]),(1,[(1,2,3)]),(4,[(1,1,3)]),(2,[(1,2,3)]),(3,[(1,1,3)]),(5,[(1,2,3)]),(0,[(0,1,2)]),(3,[(1,1,3),(0,2,4)]),(5,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(0,0,4)]),(7,[(0,1,2)]),(8,[]),(0,[(3,1,2)]),(3,[(1,1,3),(3,2,4)]),(5,[(1,2,3),(3,0,4)]),(2,[(1,2,3),(3,0,4)]),(7,[(3,1,2)]),(3,[(3,1,3)]),(5,[(3,2,3)]),(1,[(3,2,3)]),(4,[(3,1,3)]),(2,[(2,2,3)])]
set_option maxRecDepth 16384 in
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[5,7,10,11,12,13,14,15,16,17,19,20],[0,1,2,3,4,6,8,9,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [32,128,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576]
def s43_QM : List Nat := [1,2,4,8,16,64,256,512,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 50 50 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s43_P : List (List Nat) := [[14,0,39,3,5,2,11,12,1,4,6,29,30,49,31,47],[48,20,26,45,46,25,21,50,28,32,33,15,27,19,22,23],[40,34,13,51,10,9,44,38,16,17,18,55,52,24,54,53],[8,7,41,42,43,35,36,37,56]]
set_option maxRecDepth 16384 in
def s43_d_6 : List (List Nat) := [[w116,w2,w3,w0,w4,w12],[w3,w0,w11,w17,w4],[w55,w2,w3,w0,w1,w4],[w96,w2,w0,w1,w4,w12],[w2,0xcccccc00cccccc00,w0,w1,w4,w12],[w2,w3,w0,w1,0xfff00000fff00000,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 90 [0x1e71e6a2e71e22e0,0xea4e73e6ac9cac9c,0x899834431e74e62,0x8d227d5c5c0e0bde,0xe25c0e2bcbc229d,0xcd0e1bbd22ad6c6c,0xe26c0e2cccc22,0xe6b2e098984343,0x3e01e6b]) s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
def s43_x_6 := toC16 s43_d_6
set_option maxRecDepth 16384 in
theorem s43_n_6 : 6 = s43_d_6.length := rfl
set_option maxRecDepth 16384 in
def s43_d_7 : List (List Nat) := [[w28,w3,w0,w1,w4],[w116,w2,w3,w0,w1,w4],[0xf0f00000f0f0000,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w17,w4],[w2,w3,w0,w1,w4,w95],[w2,w3,w0,w1,w4,w12],[w3,w0,w1,w11,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 6) (nx := s43_x_6) (decHints s43_P 296 [0x1e10c000c1e319e3,0xc00c1e1ecdcecdc,0xb8b1e9b8b8b0e100,0xb2b4b4b1e5b4b4b8,0x4b1e1cb12b2b1e02,0xb3e12b002b4b5b5b,0x1e12b002b9b8b9b8,0x2b02b1e15b4b5b4b,0xedb0e00e1cb10e0,0xabab0e7b0e01c1c,0x1c7e0ab7b7babaae,0xbab7bab5e0db1cdb,0x62c2c7c1e057e07,0x7c42e032e08c163e,0x92e082e052e067c6,0xe02e5be02cfc2cfc,0x3c3cbb001d0e00d2,0x2d4c2d4c5e01e5bb,0xb5e04042e0304c4c,0x92e0bbbb3cbb3cb,0x1b1b0b55ee01e55e,0xb22eb3e13b003b0b,0xbfbebebfbfbebebf,0x1b220b1e13b003bf,0xb0b0b1b1b83d0b0b,0x3b0223b1e094d1b1,0xcb1e11e03b3b003b,0xe41e1a00a0e0cb11,0xe18c116d5d6d5d1,0x1e41e10e30a0a3e4]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_x_7 := toC16 s43_d_7
set_option maxRecDepth 16384 in
theorem s43_n_7 : 7 = s43_d_7.length := rfl
set_option maxRecDepth 16384 in
def s43_d_8 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_8 : LevelN true s43_T 8 s43_d_8 := levelStep_fast (nl := 7) (nx := s43_x_7) (decHints s43_P 42 [0x1cb3dd4153438998,0x9898189158984343,0xc10d11d53d5154d1,8]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_x_8 := toC16 s43_d_8
set_option maxRecDepth 16384 in
theorem s43_n_8 : 1 = s43_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 9 := lowSearch s43_B s43_l_8 (by decide +kernel)

def stop_T : Nat := 11016174505032840
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,5,2,3,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,5,4,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (11574427654092267680,7,[3,5,4,1],false) := mkSlice (w := 5) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,5,3,1,4],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,5,1,4,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (93823560602965,6,[3,1,2,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4222189076152335,5,[4,5,0,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,2,1,5,4],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,5,4],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (64424509455,4,[5,0,1],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (983055,4,[4,0,1],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56075093029632,4,[0,2,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (57421771435671756,5,[0,4,5,2],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,6,[0,2,1,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3377751260921868,4,[4,5,0],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4919131752989213764,5,[3,4,5,2],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2814792717434890,4,[4,5,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (361700864190383365,6,[5,1,4,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446744069414584320,6,[1,3,4,2,0],true) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (13245679143948,4,[0,3,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1095216660735,6,[0,2,5,1],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (16711935,6,[0,2,4,1],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294901760,4,[3,1,2,0],true) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18446462598732840960,4,[3,1,2,0],true) := mkSlice (w := 48) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (16711680,3,[1,2,0],true) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (281470681808895,9,[0,3,2,1,5],false) := mkSlice (w := 0) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1095216660480,3,[1,2,0],true) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4294967295,9,[0,2,1,3,4],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (360293467831665920,4,[1,5,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (655370,3,[1,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (42949672970,3,[1,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (786444,3,[0,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (65535,4,[1,3,2,0],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (687194767520,3,[1,5],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (10485920,3,[1,4],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1229782938247303441,7,[3,5,4,2],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,5,4],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (18691697676544,3,[2,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (10995116280320,3,[1,5],false) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (5497558140160,3,[1,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (538976288,3,[3,4],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (51539607564,3,[0,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (4415226381316,3,[3,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1085102592318504960,4,[1,3,4,0],true) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (2863311530,6,[2,1,3,4],false) := mkSlice (w := 1) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (67372036,3,[3,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (3472328296227680304,6,[0,5,3,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (264913582878960,6,[0,3,1,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (4042322160,6,[0,3,1,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (723401728380766730,6,[5,3,1,4],false) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(3689348814741910323,8,[0,5,2,3,4],false),(6148914691236517205,8,[3,1,5,4,2],false),(11574427654092267680,7,[3,5,4,1],false),(17361641481138401520,9,[0,5,3,1,4],false),(1085102592571150095,8,[0,5,1,4,3],false),(93823560602965,6,[3,1,2,5],false),(252645135,6,[1,0,3,4],false),(4222189076152335,5,[4,5,0,1],false),(18374966859414961920,7,[0,2,1,5,4],false),(3674993371882992384,5,[0,2,5,4],false),(64424509455,4,[5,0,1],false),(983055,4,[4,0,1],false),(56075093029632,4,[0,2,5],false),(57421771435671756,5,[0,4,5,2],false),(280375465148160,6,[0,2,1,5],false),(3377751260921868,4,[4,5,0],false),(4919131752989213764,5,[3,4,5,2],false),(2814792717434890,4,[4,5,1],false),(45036683478958240,4,[4,5,1],false),(361700864190383365,6,[5,1,4,3],false),(858993459,6,[2,0,4,3],false),(18446744069414584320,6,[1,3,4,2,0],true),(13245679143948,4,[0,3,5],false),(202116108,4,[0,3,4],false),(1095216660735,6,[0,2,5,1],false),(16711935,6,[0,2,4,1],false),(4294901760,4,[3,1,2,0],true),(18446462598732840960,4,[3,1,2,0],true),(16711680,3,[1,2,0],true),(281470681808895,9,[0,3,2,1,5],false),(1095216660480,3,[1,2,0],true),(4294967295,9,[0,2,1,3,4],false),(360293467831665920,4,[1,5,4],false),(655370,3,[1,4],false),(42949672970,3,[1,5],false),(786444,3,[0,4],false),(65535,4,[1,3,2,0],false),(687194767520,3,[1,5],false),(10485920,3,[1,4],false),(1229782938247303441,7,[3,5,4,2],false),(1224997790627664128,4,[2,5,4],false),(18691697676544,3,[2,5],false),(10995116280320,3,[1,5],false),(5497558140160,3,[1,5],false),(538976288,3,[3,4],false),(51539607564,3,[0,5],false),(1431655765,6,[1,3,2,4],false),(4415226381316,3,[3,5],false),(1085102592318504960,4,[1,3,4,0],true),(2863311530,6,[2,1,3,4],false),(67372036,3,[3,4],false),(286331153,5,[2,3,4],false),(3472328296227680304,6,[0,5,3,4],false),(264913582878960,6,[0,3,1,5],false),(4042322160,6,[0,3,1,4],false),(52982716575792,3,[0,3,5],false),(723401728380766730,6,[5,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
  · exact stop_s_34
  · exact stop_s_35
  · exact stop_s_36
  · exact stop_s_37
  · exact stop_s_38
  · exact stop_s_39
  · exact stop_s_40
  · exact stop_s_41
  · exact stop_s_42
  · exact stop_s_43
  · exact stop_s_44
  · exact stop_s_45
  · exact stop_s_46
  · exact stop_s_47
  · exact stop_s_48
  · exact stop_s_49
  · exact stop_s_50
  · exact stop_s_51
  · exact stop_s_52
  · exact stop_s_53
  · exact stop_s_54
  · exact stop_s_55
  · exact stop_s_56
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,3,4)]),(4,[(1,3,4)]),(7,[]),(6,[]),(9,[]),(10,[]),(0,[(2,3,4)]),(11,[]),(0,[(1,1,4),(2,3,4)]),(12,[]),(0,[(3,1,3)]),(0,[(1,1,4)]),(4,[(1,1,3)]),(0,[(3,0,2)]),(4,[(0,0,2),(1,4,5)]),(8,[(3,0,1),(1,2,5)]),(13,[]),(5,[(1,1,2)]),(6,[(0,0,1),(1,2,4)]),(14,[(3,0,1),(1,2,4)]),(8,[(3,0,1)]),(14,[(3,0,1)]),(7,[(0,2,3)]),(1,[(2,0,1)]),(11,[(0,1,2)]),(2,[(1,0,3)]),(15,[]),(8,[]),(16,[]),(14,[]),(17,[]),(18,[]),(19,[]),(20,[]),(14,[(3,0,3)]),(0,[(3,1,3),(1,0,5)]),(1,[(2,0,2)]),(21,[]),(19,[(3,0,3)]),(22,[(1,0,1)]),(23,[(1,0,1)]),(2,[(1,0,3),(1,2,3),(1,1,2)]),(14,[(3,0,1),(2,3,4)]),(2,[(1,0,3),(3,1,4)]),(2,[(1,1,2),(1,0,3)]),(2,[(1,0,3),(1,2,3)]),(19,[(1,1,2)]),(20,[(3,1,2)]),(0,[(1,1,4),(3,0,5)]),(12,[(3,0,2)]),(19,[(1,1,2),(1,0,2)]),(19,[(1,0,2)]),(24,[]),(25,[]),(2,[(2,0,3)]),(2,[(2,0,3),(1,1,2)]),(2,[(1,2,3)]),(24,[(0,0,3)]),(26,[]),(20,[(1,2,3)]),(2,[(1,2,3),(1,1,2)]),(1,[(2,0,2),(1,2,3)]),(27,[]),(28,[]),(29,[]),(2,[(1,1,3)]),(20,[(3,2,3)]),(30,[]),(31,[]),(22,[]),(6,[(0,0,1)]),(23,[]),(32,[]),(32,[(1,1,2)]),(13,[(1,1,2)]),(10,[(0,1,2)]),(32,[(1,0,2),(1,1,2)]),(2,[(1,1,2)]),(15,[(1,0,1)]),(2,[(2,1,2)]),(25,[(0,0,3)]),(1,[(1,2,3),(2,0,1),(3,3,6)]),(17,[(1,0,1)]),(1,[(2,0,1),(1,2,3)]),(33,[]),(34,[]),(29,[(3,0,3)]),(1,[(1,2,3),(1,1,3),(0,0,6)]),(1,[(2,0,2),(1,1,3),(1,2,3)]),(2,[(1,2,3),(1,1,2),(3,3,5)]),(35,[]),(36,[]),(1,[(1,1,3),(1,2,3),(0,0,6)]),(1,[(1,1,3),(1,2,3),(2,0,6)]),(3,[(1,2,4)]),(37,[]),(3,[(2,2,4)]),(38,[]),(3,[(2,2,4),(1,1,4)]),(1,[(2,0,3),(1,2,3),(0,0,6)]),(3,[(1,1,2)]),(1,[(1,2,3),(2,0,2),(1,3,6)]),(3,[(3,1,2)]),(2,[(1,1,2),(3,3,4)]),(3,[(1,1,4)]),(1,[(1,2,3),(0,0,5)]),(1,[(2,0,2),(3,3,5)]),(20,[(0,2,3)]),(1,[(1,2,3),(2,0,5)]),(3,[(2,1,4)]),(19,[(2,0,2)]),(39,[]),(31,[(1,0,2)]),(29,[(1,0,3)]),(40,[]),(41,[]),(42,[]),(39,[(1,1,2)]),(39,[(2,1,2)]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(29,[(3,0,2),(1,3,5)]),(39,[(1,2,3),(1,1,2)]),(29,[(3,0,2),(2,3,5)]),(39,[(1,2,3)]),(29,[(3,0,2)]),(29,[(3,0,2),(1,4,5)]),(48,[]),(29,[(3,0,2),(2,4,5)]),(31,[(1,0,3)]),(31,[(1,0,3),(3,2,5)]),(31,[(1,0,3),(3,4,5)]),(49,[]),(2,[(1,1,2),(1,3,4)]),(31,[(2,0,3)]),(29,[(1,0,4)]),(50,[]),(51,[]),(29,[(0,2,3)]),(29,[(0,2,3),(1,4,5)]),(29,[(0,2,3),(2,4,5)]),(52,[]),(29,[(2,2,3)]),(29,[(2,2,3),(1,4,5)]),(52,[(1,1,3)]),(29,[(2,2,3),(2,4,5)]),(3,[(2,2,3)]),(53,[]),(54,[]),(3,[(1,2,3)]),(31,[(1,2,3)]),(3,[(1,2,3),(1,3,4),(1,1,4)]),(3,[(1,3,4),(1,1,4),(1,2,3),(0,6,7)]),(3,[(1,2,3),(3,4,5)]),(31,[(1,2,3),(3,4,5)]),(3,[(1,1,4),(1,2,3),(3,4,6)]),(3,[(1,2,3),(3,1,5)]),(3,[(1,2,3),(1,1,4)]),(3,[(1,1,4),(1,2,3),(0,5,6)]),(31,[(1,2,3),(0,4,5)]),(3,[(1,3,4)]),(31,[(1,2,4)]),(3,[(1,3,4),(1,1,4)]),(31,[(3,3,4)]),(31,[(1,3,4),(3,3,4)]),(29,[(2,3,4)]),(29,[(3,3,4)]),(3,[(1,3,4),(1,1,4),(3,3,6)]),(3,[(1,3,4),(1,1,4),(1,2,6)]),(55,[]),(3,[(1,3,4),(1,1,4),(3,2,6)]),(29,[(1,3,4)]),(3,[(1,1,3)]),(29,[(0,3,4),(1,3,4)]),(3,[(1,1,3),(1,1,4)]),(31,[(3,2,4)]),(29,[(3,3,4),(2,3,4)]),(3,[(1,1,4),(1,3,5)]),(3,[(1,1,2),(1,4,5)]),(3,[(1,1,2),(1,1,4)]),(3,[(1,1,4),(1,2,5)]),(29,[(2,2,4)]),(31,[(1,3,4)]),(3,[(1,1,4),(2,2,4),(1,3,6)]),(3,[(2,2,4),(1,1,4),(3,2,6)]),(52,[(2,2,3),(1,1,3)]),(56,[]),(3,[(3,1,2),(2,0,5)]),(3,[(3,1,2),(1,3,5)]),(29,[(3,0,4)]),(29,[(0,3,4)]),(3,[(1,1,4),(3,3,5)]),(3,[(1,1,3),(1,4,5),(0,0,6)]),(3,[(1,1,4),(3,2,5)]),(29,[(0,3,4),(1,3,4),(3,5,6)]),(3,[(1,1,4),(1,3,5),(0,0,6)]),(29,[(1,3,4),(3,0,5)]),(29,[(2,3,4),(2,2,5)]),(29,[(0,2,4)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,10,11,12,13,14,15,16,17,18,21,32,33,34,37,40,41,45,48,49,50,53],[0,1,2,4,5,6,8,9,19,20,22,23,24,25,26,27,28,29,30,31,35,36,38,39,42,43,44,46,47,51,52,54,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,2097152,4294967296,8589934592,17179869184,137438953472,1099511627776,2199023255552,35184372088832,281474976710656,562949953421312,1125899906842624,9007199254740992]
def stop_QM : List Nat := [1,2,4,16,32,64,256,512,524288,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,34359738368,68719476736,274877906944,549755813888,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,2251799813685248,4503599627370496,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 208 208 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[127,96,121,91,145,123,35,15,58,129,117,5,83,126,39,90],[9,122,146,2,59,75,43,125,101,69,128,4,18,150,17,103],[66,78,141,97,34,62,31,11,0,153,32,1,36,157,60,85],[45,38,42,64,84,124,46,63,70,27,74,110,57,92,156,170],[159,80,16,77,118,22,120,73,180,136,174,54,68,144,40,76],[13,71,175,88,56,10,25,53,50,29,134,151,7,3,191,47],[12,20,8,89,184,198,19,200,130,115,199,6,109,37,147,158],[48,119,138,23,190,72,172,28,52,139,108,95,55,155,33,24],[30,171,186,169,87,208,135,65,104,102,202,209,81,113,100,182],[148,86,99,210,211,111,185,166,152,49,93,132,106,212,216,218],[214,213,215,217,163,143,207,94,14,223,222,221,227,225,224,226],[219,220,137,229,79,228,230,168,231,239,232,67,234,235,237,241],[236,233,238,240,242,142,167,181,243,251,250,252,249,248,244,246],[247,245,149,154,253,255,260,254,258,256,257,259,98,131,114,286],[306,299,262,263,264,267,265,268,266,269,272,273,281,282,283,300],[301,304,284,305,285,287,288,302,291,261,274,277,294,278,289,290],[271,275,303,297,298,270,276,279,280,61,292]]
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w43,w0,w21,w7,w6],[w61,w0,w1,w81,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 17 [0x42f42f3e5d42f42f,0xe53fbd42f42f5d5d,0xe20e2b1]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
theorem stop_n_5 : 2 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[w2,w3,w0,w1,w97,w6],[w23,w0,w21,w7,w6],[w33,w42,w2,w0,w1,w7,w6],[w118,w2,w3,w0,w36,w6],[w10,w42,w2,w0,w1,w7,w6],[w8,w98,w2,w0,w1,w6],[w8,w160,w3,w0,w1,w6],[w8,w2,w3,w0,w161,w6],[w15,w18,w0,w21,w4],[w119,w2,w3,w0,w7,w6],[w20,w0,w1,w81,w6],[w25,w0,w21,w7,w5,w6],[w25,w0,w21,w7,w6],[w42,w2,w3,w0,w1,w76,w6],[w9,w43,w0,w1,w7,w6],[w69,w2,w0,w1,w7,w6],[w2,w120,w0,w1,w7,w6],[w99,w19,w0,w1,w7,w6],[w34,w19,w0,w1,w7,w6],[w18,w0,w21,w4,w5,w6],[w18,w0,w21,w4,w6],[w61,w0,w1,w11,w7,w6],[w0,w121,w13,w7,w6],[w33,w2,w3,w0,w100,w6],[w10,w2,w3,w0,w100,w6],[w87,w18,w0,w21,w4,w5],[w8,w2,w3,w0,w101,w6],[w16,w2,w0,w100,w1,w6],[w16,w2,w0,w1,w81,w6],[w102,w61,w0,w1,w7,w6],[w42,w162,w2,w0,w1,w7,w6],[w103,w2,w0,w1,w7,w6],[w69,w2,w3,w0,w1,w97,w6],[w2,w122,w0,w1,w7,w6],[w2,w3,w123,w36,w6],[w2,w163,w0,w1,w7,w6],[w2,w124,w0,w1,w7,w6],[w2,w124,w0,w1,w104,w6],[w2,w209,w0,w1,w7,w6],[w2,w0,w164,w1,w7,w6],[w2,w0,w165,w1,w7,w6],[w2,w0,w1,w101,w7,w6],[w43,w3,w0,w21,w4,w5],[w43,w3,w0,w21,w4,w5,w6],[w43,w3,w0,w21,w4,w6],[w87,w210,w3,w0,w21,w4,w5],[w119,w2,w3,w0,0xffff00ffffffff00,w6],[w210,w3,w0,w21,w4,w5],[w42,w2,w3,w0,w1,0xffff8800ffffff00,w6],[w103,w2,w3,w0,w1,w97,w6],[w2,w3,w120,w0,w1,w211,w6],[w2,w3,w163,w0,w1,w211,w6],[w2,0xccccfcfccccc3030,w0,w1,w7,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 342 [0xfe5d0e71ecd0e8d,0xf42f5e5d3eeda4f0,0xf71e5d6eed0e5d42,0xb04f7700fe170b04,0xe8d1e23e8c3b3b70,0x21eeb07fe5dbebd7,0x17e705fee20e8d2e,0xe42f0b4e42f1e79e,0xf14f01fc1f3e31f1,0x1f91fde42f0b1ec1,0xe01f7e31f8e42f9,0xf53f2e91f1e8cc1f,0x5c0e91fab0e91fa4,0xc91f91f5c5c3e91f,0xb1e60f1e15fab5c5,0x1e3c6fbdbd1e72e3,0x2b8d8d7e2760f60f,0x5d12e22b2b12e22b,0xb1f2ebdaeb1f01fe,0xe2bbd5eb1f10fe5d,0x14fe6b1e205f2e22,0xe2aeeb2e25e8d1e1,0xbd3eb1f7ebd2eeb2,0x73960df5e9d2eb1f,0x21e11eeb0e8c5e27,0x7e2704f04f20e15e,0xf1e71e60f0b04f77,0x1e375f30e75f0e60,0x4f23e173760f60f,0x8c7e25e116fe23e7,0xb0eab2b4e10e2b8c,0x1de20eab2b2e10e2,0x31af1e9d8eeb4e21,0xd770e60f71ecd773,0xd5e53f4e5dd1f0eb,0xdd1f0ebd3e53f1eb,0x1f0ebd44f44fd1f5,0x53f5d5d0ebd1e5dd,0xf3e53fa4f5d5d53f,0xfbd1e53f5d5d0ed1,0x612eebbde5f44f44,0xe53fbd0ee5f2ebd6,0x31e8c53f53fbdbd5,0x5eeb5e20e1337]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
theorem stop_n_6 : 53 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7_0 : List (List Nat) := [[w2,w3,w0,w1,w212,w6],[w70,w20,w2,w0,w1,w6],[w70,w9,w2,w0,w1,w6],[w69,w34,w3,w0,w1,w4,w5],[w10,w9,w2,w0,w1,w7,w6],[w125,w2,w3,w0,w1,w6],[w15,w20,w14,w0,w11,w4],[w15,w9,w18,w0,w1,w4],[w88,w16,w2,w0,w1,w6],[w20,w14,w0,w11,w4,w5,w6],[w20,w14,w0,w11,w4,w6],[w20,w0,w1,w11,w7,w6],[w14,w23,w0,w21,w4,w5],[w23,w9,w0,w1,w7,w6],[w41,w2,w0,w13,w7,w6],[w9,w2,w3,w0,w1,w76,w6],[w9,w18,w0,w1,w4,w5,w6],[w9,w18,w0,w1,w4,w6],[w2,w3,w0,w1,w213,w6],[w2,w3,w0,w1,w104,w6],[w62,w8,w25,w3,w0,w1,w6],[w62,w8,w2,w3,w0,w27,w6],[w48,w8,w16,w2,w0,w1,w6],[w48,w8,w2,w3,w0,w27,w6],[w82,w2,w19,w0,w1,w7,w6],[w33,w31,w2,w3,w0,w7,w6],[w33,w9,w2,w0,w1,w7,w6],[w33,w2,w19,w0,w1,w7,w6],[w118,w2,w3,w0,w1,w7,w6],[w46,w2,w19,w0,w1,w7,w6],[w10,w31,w2,w3,w0,w7,w6],[w10,w2,w19,w0,w1,w7,w6],[w10,w2,w3,w0,w1,w71,w6],[w10,w34,w3,w0,w21,w4,w5],[w126,w2,w3,w0,w1,w7,w6],[w8,w31,w16,w2,w3,w0,w6],[w8,w31,w2,w3,w0,w22,w6],[w8,w31,w2,w3,w0,w6,w26],[w8,w16,w25,w2,w3,w0,w1,w6],[w8,w16,w2,w3,w0,w1,w6,w50],[w8,w25,w9,w3,w0,w1,w6],[w8,w25,w2,w3,w0,w1,w6,w26],[w8,w72,w2,w3,w1,w6],[w8,w9,w2,w3,w0,w27,w6],[w8,w73,w2,w0,w1,w6],[w8,w35,w2,w3,w0,w27,w6],[w8,w35,w3,w0,w1,w51,w6],[w8,w35,w3,w0,w1,w6,w50],[w8,w2,w19,w3,w0,w27,w6],[w8,w2,w19,w0,w1,w22,w6],[w8,w2,w19,w0,w1,w6,w26],[w8,w2,w3,w0,w1,w105,w6],[w8,w2,w18,w0,w1,w6],[w63,w2,w3,w0,w1,w22,w6],[w15,w28,w18,w0,w1,w4],[w15,w23,w3,w0,w21,w4],[w88,w31,w2,w3,w0,w1,w6],[w28,w3,w0,w1,w67,w5,w6],[w28,w3,w0,w1,w67,w6],[w28,w18,w0,w1,w4,w5,w6],[w28,w18,w0,w1,w4,w6],[w38,w2,w3,w0,w36,w6],[w31,w16,w2,w0,w1,w7,w6],[w31,w2,w3,w0,w76,w6],[w20,w102,w0,w1,w7,w6],[w20,w2,w0,w36,w1,w6],[w40,w2,w0,w1,w7,w6],[w106,w2,w0,w1,w7,w6],[w16,w25,w2,w0,w1,w7,w6],[w16,w2,w0,w1,w11,w7,w6],[w16,w2,w0,w1,w127,w6],[w16,w2,w0,w1,w7,w6,w50],[w16,w2,w0,w1,w7,w6,w52],[w23,w3,w0,w21,w4,w5,w6],[w23,w3,w0,w21,w4,w6],[w23,w0,w21,w4,w7,w5],[w25,w9,w0,w1,w7,w5,w6],[w25,w9,w0,w1,w7,w6],[w74,w3,w0,w1,w7,w6],[w9,w2,w0,w36,w1,w6],[w9,w2,w0,w27,w1,w7,w6],[w35,w2,w3,w0,w1,w76,w6],[w2,w19,w3,w0,w1,w76,w6],[w2,w19,w39,w0,w1,w7,w6],[w2,w19,w64,w0,w1,w7,w6],[w2,w19,w0,w27,w1,w7,w6],[w2,w3,w0,w36,w13,w6],[w2,w3,w0,w36,w44,w6],[w2,w3,w0,w27,w7,w6,w52],[w2,w3,w0,w1,w4,w97,w5],[w2,w3,w0,w1,w214,w6],[w2,w56,w0,w1,w7,w6],[w2,w18,w0,w1,w7,w6],[w2,w89,w0,w1,w7,w6],[w2,w0,w75,w1,w7,w6],[w2,w0,w36,w13,w7,w6],[w2,w0,w21,w7,w5,w6],[w2,w0,w21,w7,w6],[w34,w3,w0,w1,w7,w6],[w33,w42,w2,w3,w0,w1,w4,w5],[w33,w42,w2,w3,w0,w1,w4,w6],[w33,w2,w3,w0,w1,w71,w6],[w166,w2,w3,w0,w1,w7,w6],[w167,w2,w18,w0,w1,w4,w6],[w10,w42,w2,w3,w0,w1,w4,w6],[w87,w23,w3,w0,w21,w4,w5],[w168,w2,w19,w0,w1,w7,w6],[w125,w40,w2,w0,w1,w6],[w8,w128,w2,w3,w0,w1,w6],[w8,w107,w2,w3,w1,w6],[w8,w74,w3,w0,w1,w6],[w8,w42,w2,w3,w0,w1,w5,w6],[w8,w42,w2,w3,w0,w1,w6],[w8,w108,w3,w0,w1,w6],[w8,w2,w43,w3,w0,w1,w6],[w8,w2,w129,w3,w0,w1,w6],[w8,w2,w3,w169,w0,w1,w6],[w8,w2,w3,w61,w0,w1,w6],[w8,w2,w3,w170,w1,w6],[w8,w2,w3,w0,w1,w6,w171],[w8,w2,w3,w0,w1,w6,w215],[w8,w2,w3,w0,w1,w6,w172],[w8,w2,w3,w0,w1,w6,w109],[w8,w2,w3,w0,w1,w6,w173],[w8,w2,w3,w0,w1,w6,w130],[w63,w16,w2,w3,w0,w1,w5,w6],[w63,w16,w2,w3,w0,w1,w6],[w63,w35,w3,w0,w1,w5,w6],[w63,w35,w3,w0,w1,w6],[w63,w2,w3,w0,w1,w6,w26],[w88,w74,w3,w0,w1,w6],[w28,w43,w3,w0,w1,w4,w5],[w28,w43,w3,w0,w1,w4,w5,w6],[w28,w43,w3,w0,w1,w4,w6],[w216,w2,w3,w1,w7,w6],[w119,w2,w3,w0,w4,w5],[w119,w2,w3,w0,w4,w6],[0xff33cc00ff33cc,w2,w3,w0,w4,w5],[w131,w2,w3,w0,w1,w7,w6],[w20,w0,w1,w81,w4,w5],[w217,w2,w3,w0,w1,w6],[w218,w2,w3,w0,w1,w6],[w16,w2,w0,w1,w174,w7],[w16,w2,w0,w1,w174,w7,w6],[w175,w2,w0,w1,w7,w6],[w132,w2,w0,w1,w7,w6],[w98,w2,w0,w1,w4,w5],[w98,w2,w0,w1,w4,w6],[w107,w3,w1,w11,w4,w5,w6],[w107,w3,w1,w11,w4,w6],[w25,w3,w0,w1,w133,w6],[w25,w3,w0,w1,w71,w5,w6],[w25,w3,w0,w1,w71,w6],[w25,w3,w0,w21,w4,w5,w6],[w25,w3,w0,w21,w4,w6],[w160,w3,w0,w1,w4,w5],[w160,w3,w0,w1,w4,w6],[w42,w2,w0,w1,w7,w5,w6],[w42,w2,w0,w1,w7,w6],[w9,w43,w3,w0,w1,w4,w5],[w9,w43,w3,w0,w1,w4,w5,w6],[w9,w43,w3,w0,w1,w4,w6],[w219,w34,w56,w0,w1,w4,w5],[w69,w2,w3,w0,w1,w4,w6],[w69,w2,w0,w1,w4,w7,w5],[w2,w220,w3,w0,w1,w6],[w2,w43,w3,w0,w1,w7,w6],[w2,w19,w0,w75,w1,w4,w5,w6],[w2,w19,w0,w75,w1,w4,w6],[w2,w19,w0,w134,w1,w4,w5],[w2,w19,w0,w134,w1,w4,w6],[w2,w19,w0,w1,w90,w4,w5],[w2,w19,w0,w1,w90,w4,w6],[w2,w3,w120,w0,w1,w4,w5],[w2,w3,w120,w0,w1,w4,w6],[w2,w3,w221,w0,w1,w4,w6],[w2,w3,w123,w1,w7,w6],[w2,w3,w0,w36,w6,w52],[w2,w3,w0,w27,w1,w71,w6],[w2,w3,w0,w161,w1,w4,w5],[w2,w3,w0,w161,w1,w4,w6],[w2,w3,w0,w1,w222,w6],[w2,w3,w0,w1,w135,w7,w6],[w2,w3,w0,w1,w81,w5,w6],[w2,w3,w0,w1,w81,w6],[w2,w3,w0,w1,w65,w4,w5,w26],[w2,w3,w0,w1,w65,w4,w22,w6],[w2,w3,w0,w1,w65,w4,w6,w26],[w2,w3,w0,w1,w65,w7,w5,w6],[w2,w3,w0,w1,w65,w7,w6],[w2,w3,w0,w1,w91,w7,w6],[w2,w3,w0,w1,w7,w6,w176],[w2,w3,w0,w1,w7,w6,w109],[w2,w3,w0,w1,w7,w6,w177],[w2,w178,w0,w1,w7,w6],[w2,w136,w0,w1,w7,w6],[w2,w18,w0,w1,w104,w6],[w2,w61,w0,w1,w7,w5,w6],[w2,w61,w0,w1,w7,w6],[w2,w179,w0,w1,w7,w6],[w2,w0,w1,w137,w7,w6],[w2,w0,w1,w91,w7,w5,w6],[w2,w0,w1,w91,w7,w6],[w2,w0,w1,w90,w7,w6],[w99,w19,w3,w0,w1,w4,w6],[w99,w3,w0,w1,w7,w6],[w34,w19,w3,w0,w1,w4,w6],[w3,w61,w0,w1,w11,w4,w6],[w3,w0,w1,w121,w7,w6],[w18,w0,w1,w21,w4,w5],[w18,w0,w21,w4,w5],[w0,w121,w13,w4,w7,w5],[56540,w2,w18,w0,w1,w4,w6],[w87,w34,w3,w0,w21,w4,w5],[w223,w69,w2,w3,w0,w1,w4,w5],[w223,w2,w3,w0,w1,w4,w5],[0xf0000000fccc,w2,w3,w0,w1,w4,w5],[0xff33ff00ff0000,w2,w3,w0,w1,w7,w6],[0xf0f3f3f0f0f0000,w2,w3,w0,w1,w7,w6],[w16,w98,w2,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 53) (nx := stop_x_6) (decHints stop_P 3024 [0xe1773e14e81efe4,0x94f02fe75e328fe2,0x4f3e81fae94f667e,0x1e7d8efcae81f1e9,0xcdcd33bd33ae13e3,0xf5c5c332ec6fe6f7,0x1ec6f1e78e9d0ec6,0xf80f80f26f1e70e6,0x4fe1760f60f2e3c6,0x200febdae110fe20,0xe83f00fe41f15fe,0xf36fb1f4e83f0eab,0xe0ae7b26feab7e83,0x72ebd04fe304fe29,0xf04fe2bdde31afe2,0xfae746f70dfecb87,0xd06fec3f4eedbec3,0xe91fbeed3e54f4ee,0xb05fed6e0bf6f03f,0x1f2e5c6e91fab3e0,0xab54f0eab5c5c1e9,0xdf15f250df15f1e,0xfe11cfe21eab25,0x771e33edb0eb60df,0x71ecda4f371ecd66,0xeb60df3307fbbbb,0xe731e72e3b60df3,0x7fb1f0e83fd1fd1f,0xf60f01feab9e83f1,0x6ca0f41f60f97f60,0xd2e41f1e83f6ca0f,0x7fb1f6e10f0ed1f5,0xf0cfeab00fe10fa,0xf97f60f97f60f5d6,0x11e7ee11dfe20e41,0xaf3e60f02fe9be5c,0xb1eab3b06fe9d1e2,0x6b1e256f30b0b1e6,0xb0bfbfb1e20e36b,0x25e6b1ecb8e28d8d,0xe8d66f10e721e30e,0xdb9e28d8d772e8c4,0x5e8d76febeb0e10e,0x9d0b0dfec2e970e1,0xc0febeb0e9ecec8e,0x86febeb8d2eabc0f,0xe8d2e211d7fbeeb,0xc332e75fe7f7cdcd,0x5f778e9d0e75f5c5,0xf15f85f1e70e61e7,0x1171e60f2e375f15,0x28e137f711e227f2,0x2ae10e76e44eeb5e,0x7e2b5eeb95f1e1be,0xc0f110e2b1eec6e1,0x1f7fdeeb2b0e1c0f,0xe247f2110e8c2e21,0xb7e28e11e7d8f712,0xe08f0e5ccdcd2ee,0xd91f42f42f91f1e7,0x1ecd7e11fa4f71ec,0xf6efc0b1d1d0e11f,0x51f1e31f1efc4e31,0xe206fe131f31f51f,0xae74b4b0e12e72b6,0xf770e8c4e10e211,0x2e10e11f112e29ec,0x6b13e276f7eeb3e7,0xb30e20e9774e10e7,0xf14f14f7121e4710,0x4f3c1f1e33e14f31,0x31f3e14f1e97f0e1,0xb14f2e38d8d0b31f,0xcc00fe72323222b2,0xe79e0b00fecc5b1e,0xdb9e60f61e71ecc6,0x71ecd18f371e9d4e,0xe81f0e60f8c8d8d,0x4fe171e81f960df,0xdb00fe276e311fe2,0xe23ecb1e3226e30e,0x1e20e30e0b3e11f1,0x31e23e8d1e21e11f,0x70e23eeb2256f30b,0xf5e7ae14e25e160e,0x2e8d1e72e11f4ea3,0xe73e8d66f170e122,0x1f2e0b3e11f3b3b2,0xfa3f11f11f2ea3f1,0xb06fe13e11f0e7a3,0x2e76bee105fe33ec,0x1e2b2e23e11f3b3b,0xe3ce900fe11e76e0,0x36f2e5d02febd0bf,0x72e009feed04febd,0x9e37eeb0e0de23b,0x1fe010fe35e107fe,0x2e10efe08e32e911,0xe10efe003fe3be93,0x15e31afe2dbdb01f,0x2e70e11e2440e71e,0x1e12e20e128f7711,0x4e32e2302fe64eeb,0xbb2e31ebb5e01ebb,0x107fe738f02fe24e,0x332200fe320fe2de,0xce107fe21e107fe2,0xafe922ce19e911e7,0xf3e20b0e46e5ae10,0x1e404f3e41774e04,0x10e21e10e504f04f,0xf3e21e92e248f73e,0xd8c2e158f1e72e04,0xe1ee500fe10e78d8,0xb3e04f0e8d9e206f,0xe11e237f715e29ee,0xf5d5ddeeb0b0df73,0xd5df8fe8fde44f17,0xeed8e5d0ebdeded5,0xd0ed1f2e5d2ed1f0,0x5d0b2e44faeed1e5,0x5d09f04fe5da7f1e,0xe5d05f5d5d4eed4e,0xed3e5d1ed1f4eeda,0xbd4eed08fefcbd5e,0xd05fbd1e5ddeed9e,0xf1e0b4e5c0b5c5e5,0xc2ec1f30e0b57f31,0xc1fc1f314f0e30e5,0xc5c0b1ec1f14f01f,0x7f31f7e0bde5c0b5,0x339e5c1e0b33e0b6,0x314f314f4b14f14f,0x4c1f01f01f14f14f,0x506fe11e53e10cfe,0x1fde7669ef5f110e,0x708fe81f1ef5fee8,0xe719f33e1afcdcd7,0xe31af3e38c1e7663,0x30edb5e2cdcd6e75,0x21ebb3e21e31e2ae,0x1e76e00e9b75e04e,0xe16e729f17e21ebb,0xc4e40eeb2e10eeb7,0xc2e12bbe1ec112ee,0x1e7663e7665e20e8,0x2fe11cfe22eeb9e1,0xf02fe11cfe2195f0,0xeb885eeb1e122195,0xd0bcdcd3e8d86f2e,0x3f23f8d8dbd770ec,0xe43e7a4f0e8d1e72,0x776e10cfe4ce621f,0xe19e97e1be90dfe1,0xabab0e509fe139f8,0xfe40cfe149f17fe2,0xf7e11e0a0dfae10c,0xb7f5e21e15bee159,0xbd2e0b0afe10cfe2,0x2ebd1e657f03fe0b,0xb3b91f91f42f3b3b,0xfe642fbd42fbd3,0x3e0b7e3b773c0e3b,0x2f71e667fae0b05f,0x2f91f42f91f791f4,0x8fe5c3b0e3c7e64,0x1e19b09fe147f7e1,0xb13f778c8c0b13f7,0x8d85f4b78c8c07f0,0xd1e70b0b8d0e5c8d,0x4f2eeb10f42f42f8,0xe8d3ecd0e8d3e7a,0xc0e70e18d0e22e5c,0xeeb7e2114eeb1e5,0xb1eeb0edb8d8d0e7,0xe2bee00e11e08e2,0x8c07f0b13f1e72e1,0xbd99fbd26f3b3b0e,0xbdbd1ee5f9ebda9f,0xd7ebd68fbdbd3eed,0xf72e42eed0ebd5ee,0xd5e15e21eec6e1b9,0xe21e100fe204fe18,0xe23b3b3e73e35e1e,0x8fe170e37e75e35,0x121e102fe206fecb,0xc6bee107fe6b04fe,0xb6e70ea3f1e0b3e8,0xdbdbab1e71e0b3b3,0xc770b0b4e7338cab,0x6e111fe204fe18c8,0x33ecb5e30e6b5e32,0x3e6b4e30edb2e12e,0x73e36b2e3dbdb2e1,0x8c8c4e7ce93b3b3e,0xe16b01fe12e6b6e1,0xfe204fe128e1ee28,0x1e10e8d2e176e10f,0x1e21e10eeb2e1be2,0xe15e6b1e30e8d2e1,0xe6b1e32eeb3e38d6,0x332e21e31e8d1e71,0xe71e31eeb7e932e9,0x15e6b1e30e8d4e11,0x1e71e6b1e30eebbe,0xb8d0e0b2e73b1e8d,0xdb8d8dab3e78d3e0,0x30e8d2e14e731eeb,0x71e30eeb4e39e21e,0x11f11f2b1e72e11e,0x3e28e92e15e71e2b,0xe28d8dae270e013f,0xe22e1b12fe2becb0,0xd2e21e2b3e15ecb9,0xe0778e00e7303e28,0xae00bfe2b2ebb03f,0xfe01b0e12e34e9,0x9111b31b2e1334e1,0x2e14e31b0e12e34e,0x1afe413e31b1b6e0,0x12233211e79e17e7,0xcb2e26eebdbdb171,0xb1e32e14e01e4b5e,0xbdb37002233265eb,0xcb2e24e6c9f0eebd,0xb0e686f3e00ebb5e,0xe29b9b1ebb2e31eb,0xe1778c1e47eab22f,0x5b3e38c8c3ecb01f,0x4e702fecb14fe25b,0xfe2b04fe11e746f1,0x6e2b08fe12b1e112,0x8e722fe4de100fe3,0xe8dde1ce51e3b4e2,0xe1ee5ce19e471e53,0x7fe21e105fe208f,0x7112b2b11e500fe1,0x1e16e004fe7b0e17,0xcab1e53b0ebb6eeb,0xdfc0fc0f7700ece,0x6e002fe53b3b0ebc,0xeb66f1ebc0df0ebb,0x3fe20e5ae13b3b3e,0xfe23e50cfe032e11,0x6fe3ee500fe3112,0xf8d0e5c4ec1f3e0b,0xf00fe5c6e8d11f11,0xeb9e5cce01f10f10,0x31f31f4e0b1ebd9e,0xd1f8ec1f57f0b01f,0x1f0b2ec1fbe31f4e,0x1f10f10fded1f3e0,0x67f0b01f0e31f5e0,0xf9e31f9ed1f5e01f,0xe4b2231e1b1e5c1,0xb7eeb9e1b04fe7b,0xb332231e1b1e51e,0xf1e0b9e1b00fe54e,0xe70b0bfbfb3eeb56,0xb3b91f04f3b9e0b1,0xb1e3b73c7726f73,0x8c91f04f04f91f4e,0xb3e3b0e3c78f1e7,0x4f704f7791f00fe,0x4f91f04f91f791f,0xe3c0e785f78c1e7,0xf10f1b1b0e10f3b,0xebd3e10ff8f53f1,0xeab54f54f6eab1b,0xf54f54f2e41f1b1b,0xe80fe8fabab15f15,0x10f41f41f1bab1b0,0xf53f10f10f1b1b0e,0x10f1b0e5d3e10f09,0x5f15f1eab0e41f1e,0x1b1b0eabf6fabab1,0x9dabab1b1b10f10f,0x2edb0e2b41f41f0e,0xe15e33e7b1e31e2b,0xe3b6e360f60f4e31,0x8f336e7a4f788f73,0x3b772e3e6f772e30,0xfa0f8e32e3b1ea0f,0xdfe277e6f3b1e7a0,0xf6f3e9ae11e7be11,0xe5c3e1778c333e1,0xe18c8cae1775b4e1,0xb2e15b5b2e15c5c2,0xb771eeb3e911ebb2,0x41e11e8dec3e05b5,0xf3e97e8ce0fe0f3e,0x1eeb0e16e8ce0fe0,0xb9b771eeb6e8c3e1,0xfe17e2110e3b6e09,0xe0f0e037f7e27700,0x7e00e9bd9f5e0e0f,0x2ec0f02fe0ae2177,0x21be798fde116fe2,0x7ccccdb8d8d120fe,0xcc1e7da0df7e798f,0x2e71eeb0b42f0bcc,0xeeb3ecd10f42feb,0x5e22eebcdcd4e73b,0xfae08e21eeb00fe0,0xe21eeb76f6e70e25,0x101fe2101fedb24f,0xe25b5b3e11e701fe,0x9e72b2b21e2b5e11,0xe232e2b0e79e1771,0x72e5c4e2ce5c46f4,0xe71e5c7e758f03fe,0xc327abab2b2b24bc,0x322b2b0e70e2b8c8,0x1e71e8c0e2b78c8c,0x5c1e8c18cde24b4b,0x9e48c8c3e2b9e73e,0xbeb1e70eeb0e15e7,0xe210e73e11e7ce1e,0xeebdbdb7e12e711a,0xd8d0e16e91e11e78,0x5b1e8d01fe178d78,0x8d18d8d0e16e44e1,0xb880eeb3e18d5e17,0x6e10efe44e15b8ee,0x49e10b0dfde1ecec,0xe90dfe1776e10cfe,0xfe169f3e19e97e1b,0xb1e10e2b1eab5b09,0xe0bde13e8c2e12e0,0xb3e0b38f5e0b87fa,0x12e2ab0e511e22e2,0x522122e12bab2b6e,0x56e19e47e1be4ab5,0x4fe5110e505fe12e,0x8e1be413e516fe10,0x226b7ecb4eeb3e8c,0xdf3e6bebeb2e26b,0xc8cebeb2eab8c11a,0xeeb3e7ebeb77ce68,0x2e16102fe819fe40,0x9b9b3e2ae2b1e19b,0xe5c12e21e027f4e0,0x9b09fe127f7e108f,0xe09b9b3e2ae2b1e1,0xe25e512e21e047f4,0x7f6e1de26e2b87f0,0xf1be20efe100fe2b,0x9eb1fee62f0bfea0,0x510df510dfa0fa0f,0xd4ebcceb1fa0fa0f,0xeb1f8e62f2ebd2e5,0x7fbdbd68fb1f44f1,0xe6b36f44fb1fa7f1,0xe2b5e1b7f11e724f,0x2b3e02e14e01b1b6,0xe920df0ebd11e00e,0xd3e31fbdbd1ee5f1,0x32e31fbd1e31f1eb,0x8d2e378d7336c6c3,0x401fe27eeb1e77e3,0x12eeb6e15e21e77e,0xeeb7e100fe213eeb,0x8e43e7ae2b1eeb72,0xbe03e51e2b7e13e7,0x3eab1e10ebb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7_1 : List (List Nat) := [[w16,w98,w2,w0,w1,w4,w6],[w16,0x33333333ffffcccc,w2,w0,w1,w4,w6],[w42,w162,w2,w3,w0,w1,w4,w5],[w42,w162,w2,w3,w0,w1,w4,w6],[w103,w2,w3,w0,w1,w4,w5],[w103,w2,w3,w0,w1,w4,w5,w6],[w103,w2,w3,w0,w1,w4,w6],[w69,w2,w3,w0,w1,w4,w97,w5],[0x88888888ffffff88,w2,w3,w0,w1,w4,w5],[w2,w122,w3,w0,w1,w4,w5],[w2,w122,w3,w0,w1,w4,w5,w6],[w2,w122,w3,w0,w1,w4,w6],[w2,w3,w163,w0,w1,w4,w6],[w2,w3,w124,w0,w1,w4,w6],[w2,w3,w209,w0,w1,w4,w6],[w2,w3,0xf000f000f000fccc,w0,w1,w4,w6],[w2,w3,w0,w164,w1,w4,w5],[w2,w3,w0,w164,w1,w4,w6],[w2,w3,w0,w165,w1,w4,w5,w6],[w2,w3,w0,w165,w1,w4,w6],[w2,w3,w0,w100,w1,w5,w6],[w2,w3,w0,w100,w1,w6],[w2,w3,w0,w1,0xff00ff00ffcccccc,w4,w6],[w2,w3,w0,w1,w101,w4,w5],[w2,w3,w0,w1,w101,w4,w5,w6],[w2,w3,w0,w1,w101,w4,w6],[w2,w3,w0,w1,w65,w224,w4,w5],[w2,w3,w0,w1,w65,w224,w4,w6],[w2,w3,w0,w1,w180,w4,w5],[w2,w3,w0,w1,w180,w4,w5,w6],[w2,w3,w0,w1,w180,w4,w6],[w2,w124,w18,w0,w1,w4,w6],[0xdc54dc54dc54dc54,w18,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 53) (nx := stop_x_6) (decHints stop_P 393 [0x3b113e3b557e03e5,0xe3b5e8c3e214e00e,0xb13f78c8c75eeb0,0xe9f0b13f4b78c8c7,0xe13e31e7defc78f7,0x70ec4f31f31f0e7a,0xecd4b7113070df4e,0xecd1e76e360f60f2,0x5f15f7e7a4f7f9f0,0x2ecde7f772e33af1,0xfe388f78d7734b77,0xe7ce01e78e13e702,0x14e72e2b2377115,0x2e13f28e02b2b17,0x70e048f9e70e2b9e,0xfe0f0e0d8f7e211e,0x76e00e9b0af5e0e0,0xfab0e2b3e04e2b17,0xc8c1e04e2b1eab39,0xe049f9e26e13b3b8,0xb9e71ee0fae2103f,0x9f7e9ee000fe99ee,0xeab2b2b0e103fe05,0x2eec8e029f9e214,0x1eeb2e72e65e218e,0xf7f1773e11eeb4e1,0xf2e78e60cfe22eeb,0xf2b0dfebeb17e728,0x27d7f1e787e72b0d,0xc4ec0f0e25fce08e,0x4b4b1e30e74e3cef,0xcd7374b713a5f7e7,0xf1e9d4b4e73b3bcd,0x75e319f774e32ea5,0x5f2ecd718f3ecd0e,0x7712b2b24b3e70e2,0xbce02b31778c8c32,0xe2b20e13e7ae07e2,0xf2ce014e73b3b000,0x1e2bce070e05e7a8,0x1e04e2b04e2b12e7,0xeab69f4eab0e5b2b,0x6fe38e9c1e12b2b1,851456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
theorem stop_n_7 : 253 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8_0 : List (List Nat) := [[w14,w40,w2,w0,w1,w4,w5],[w2,w3,w0,w1,w7,w6,w26],[w33,w9,w2,w3,w0,w1,w4,w5],[w110,w2,w3,w0,w1,w4,w26],[w70,w20,w2,w0,w1,w4,w5],[w70,w9,w2,w0,w1,w4,w5],[w70,w2,w3,w0,w1,w6],[w16,w2,w0,w1,w4,w5,w26],[w16,w2,w0,w1,w4,w6,w26],[w77,w34,w3,w0,w1,w4,w5],[w2,w3,w0,w1,w11,w4,w5,w26],[w166,w2,w3,w0,w1,w4,w5],[w118,w2,w3,w0,w1,w4,w5],[w225,w2,w3,w0,w1,w4,w5],[w83,w8,w2,w3,w0,w1,w6],[w49,w8,w2,w3,w0,w1,w6],[w49,w2,w3,w39,w0,w1,w4,w6],[w46,w8,w2,w3,w0,w1,w6],[w46,w2,w3,w0,w1,w7,w6],[w10,w9,w2,w3,w0,w1,w4,w6],[w10,w9,w2,w0,w1,w4,w7,w5],[w10,w2,w3,w0,w1,w7,w6],[w111,w2,w3,w0,w1,w4,w22],[w110,w2,w3,w0,w1,w4,w22],[w125,w2,w3,w0,w1,w4,w5],[w8,w20,w2,w3,w0,w1,w6],[w8,w37,w2,w3,w0,w1,w6],[w8,w57,w2,w3,w0,w1,w6],[w8,w23,w2,w3,w0,w1,w6],[w8,w9,w2,w3,w0,w1,w5,w6],[w8,w9,w2,w3,w0,w1,w6],[w8,w58,w2,w3,w0,w1,w6],[w8,w2,w59,w3,w0,w1,w6],[w8,w2,w3,w53,w0,w1,w6],[w8,w2,w3,w0,w1,w51,w6],[w8,w2,w3,w0,w1,w22,w6],[w138,w2,w3,w0,w1,w7,w5],[w15,w28,w23,w3,w0,w1,w4],[w15,w20,w14,w2,w0,w1,w4],[w15,w20,w3,w0,w1,w11,w4],[w15,w14,w9,w2,w0,w1,w4],[w15,w14,w2,w3,w0,w11,w4],[w15,w23,w9,w3,w0,w1,w4],[w15,w41,w2,w3,w0,w13,w4],[w226,w2,w3,w0,w1,w6],[w88,w2,w3,w0,w1,w6],[w227,w2,w3,w0,w1,w6],[w28,w23,w3,w0,w1,w4,w5,w6],[w28,w23,w3,w0,w1,w4,w6],[w47,w2,w0,w1,w7,w5,w6],[w47,w2,w0,w1,w7,w6],[w38,w2,w3,w0,w1,w7,w6],[w20,w14,w2,w0,w1,w4,w5,w6],[w20,w14,w2,w0,w1,w4,w6],[w20,w14,w0,w1,w11,w4,w5],[w20,w14,w0,w11,w4,w5],[w20,w2,w0,w1,w7,w5,w6],[w20,w2,w0,w1,w7,w6],[w20,w3,w0,w1,w11,w4,w5,w6],[w20,w3,w0,w1,w11,w4,w6],[w20,w0,w1,w11,w4,w7,w5],[w37,w2,w3,w0,w1,w7,w6],[w14,w23,w9,w0,w1,w4,w5],[w14,w9,w2,w0,w1,w4,w5,w6],[w14,w9,w2,w0,w1,w4,w6],[w14,w2,w3,w0,w1,w7,w6],[w14,w2,w3,w0,w11,w4,w5,w6],[w14,w2,w3,w0,w11,w4,w6],[w14,w2,w0,w21,w4,w5],[w23,w9,w3,w0,w1,w4,w5,w6],[w23,w9,w3,w0,w1,w4,w6],[w23,w9,w0,w1,w4,w7,w5],[w23,w2,w3,w0,w1,w7,w6],[w41,w2,w3,w0,w1,w7,w6],[w41,w2,w3,w0,w13,w4,w5,w6],[w41,w2,w3,w0,w13,w4,w6],[w41,w2,w0,w13,w4,w7,w5],[w9,w2,w0,w1,w7,w5,w6],[w9,w2,w0,w1,w7,w6],[w9,w18,w0,w1,w4,w5],[w2,w3,w39,w0,w1,w7,w6],[w2,w3,w0,w1,w11,w4,w22,w6],[w2,w3,w0,w1,w11,w7,w5,w6],[w2,w3,w0,w1,w11,w7,w6],[w2,w3,w0,w1,w13,w7,w6],[w2,w3,w0,w1,w4,w212,w5],[w2,w3,w0,w1,w4,w213,w5],[w2,w3,w0,w1,w4,w104,w5],[w2,w3,w0,w1,w4,0xffffddccffffddcc,w5],[w2,w3,w0,w1,w4,0xfffffcccfffffccc,w5],[w2,w3,w0,w1,w4,w5,0xffffffffccfcccfc],[w2,w3,w0,w1,w4,w5,w228],[w2,w3,w0,w1,w4,w5,0xffffffffddccddcc],[w2,w3,w0,w1,w4,w5,0xfffffffffcccfccc],[w2,w3,w0,w1,w4,w5,w229],[w2,w3,w0,w1,w4,w5,w230],[w2,w3,w0,w1,w4,w5,w176],[w2,w3,w0,w1,w4,w5,w171],[w2,w3,w0,w1,w4,w5,w231],[w2,w3,w0,w1,w4,w5,w172],[w2,w3,w0,w1,w4,w5,w109],[w2,w3,w0,w1,w4,w5,w232],[w2,w3,w0,w1,w4,w5,w173],[w2,w3,w0,w1,w4,w5,w233],[w2,w3,w0,w1,w4,w5,w130],[w2,w3,w0,w1,w4,w5,w234],[w2,w3,w0,w1,w4,w5,w177],[w2,w3,w0,w1,w4,w181,w22],[w2,w3,w0,w1,w235,w6],[w2,w3,w0,w1,w127,w6],[w2,w3,w0,w1,w236,w6],[w2,w3,w0,w1,w76,w6],[w2,w3,w0,w1,w139,w7,w5],[w2,w3,w0,w1,w7,w51,w6],[w2,w3,w0,w1,w7,w22,w6],[w2,w3,w0,w1,w7,w32,w6],[w2,w0,w1,w13,w7,w5,w6],[w2,w0,w1,w13,w7,w6],[w62,w8,w2,w3,w0,w1,w5,w6],[w62,w8,w2,w3,w0,w1,w6],[w62,w25,w3,w0,w1,w4,w5],[w62,w25,w3,w0,w1,w4,w6],[w62,w2,w3,w0,w27,w1,w4,w5],[w62,w2,w3,w0,w27,w1,w4,w6],[w48,w8,w2,w3,w0,w1,w5,w6],[w48,w8,w2,w3,w0,w1,w6],[w48,w16,w2,w0,w1,w4,w5],[w48,w16,w2,w0,w1,w4,w6],[w48,w2,w3,w39,w0,w1,w4,w6],[w48,w2,w3,w64,w0,w1,w4,w5],[w48,w2,w3,w64,w0,w1,w4,w6],[w48,w2,w3,w0,w27,w1,w4,w5],[w48,w2,w3,w0,w27,w1,w4,w6],[w82,w8,w2,w3,w0,w1,w6],[w82,w2,w19,w3,w0,w1,w4,w5],[w82,w2,w19,w3,w0,w1,w4,w6],[w82,w2,w3,w0,w1,w7,w6],[w33,w31,w2,w3,w0,w4,w5],[w33,w31,w2,w3,w0,w4,w6],[w33,w9,w2,w3,w0,w1,w4,w5,w6],[w33,w9,w2,w3,w0,w1,w4,w6],[w33,w35,w2,w3,w0,w1,w4,w5],[w33,w35,w2,w3,w0,w1,w4,w6],[w33,w2,w19,w3,w0,w1,w4,w5],[w33,w2,w19,w3,w0,w1,w4,w6],[w33,w2,w3,w0,w1,w7,w6],[w83,w25,w3,w0,w1,w4,w6],[w83,w2,w3,w0,w27,w1,w4,w6],[w49,w16,w2,w0,w1,w4,w6],[w49,w2,w3,w64,w0,w1,w4,w6],[w49,w2,w3,w0,w27,w1,w4,w6],[w49,w2,w3,w0,w1,w4,w158,w5],[w46,w2,w19,w3,w0,w1,w4,w6],[w10,w29,w2,w3,w0,w4,w5],[w10,w31,w2,w3,w0,w4,w6],[w10,w40,w2,w0,w1,w4,w5],[w10,w72,w2,w3,w1,w4,w5],[w10,w9,w34,w3,w0,w1,w4,w5],[w10,w73,w2,w0,w1,w4,w5],[w10,w35,w2,w3,w0,w1,w4,w6],[w10,w2,w112,w0,w1,w4,w5],[w10,w2,w19,w3,w0,w1,w4,w6],[w10,w2,w3,w113,w1,w4,w5],[w10,w2,w3,w0,w1,w4,w71,w5],[w10,w2,w3,w0,w1,w4,w140],[w10,w2,w3,w0,w237,w4,w5],[w10,w2,w3,w0,w93,w4,w5],[w10,w2,w3,w0,w159,w4,w5],[w10,w2,w3,w0,w21,w4,w5],[w10,w2,w3,w0,w238,w4,w5],[w10,w2,w18,w0,w1,w4,w5],[w126,w2,w3,w0,w1,w4,w7,w5],[w126,w2,w3,w0,w1,w4,w6],[w111,w2,w3,w0,w1,w4,w68,w5],[w111,w2,w3,w0,w1,w4,w6],[w110,w2,w3,w0,w1,w7,w6],[w239,w9,w2,w3,w0,w1,w4,w5],[w168,w2,w3,w0,w1,w7,w6],[w70,w29,w2,w3,w0,w4,w5],[w70,w2,w3,w0,w1,w7,w6],[w45,w2,w3,w0,w1,w4,w5,w182],[w45,w2,w3,w0,w1,w4,w5,w183],[w45,w2,w56,w0,w1,w4,w5],[w45,w2,w0,w75,w1,w4,w5],[w45,w34,w3,w0,w1,w4,w5],[w8,w31,w2,w3,w0,w5,w6],[w8,w31,w2,w3,w0,w6],[w8,w16,w2,w3,w0,w1,w6],[w8,w25,w2,w3,w0,w1,w6],[w8,w72,w2,w3,w1,w4,w5],[w8,w73,w2,w0,w1,w4,w5],[w8,w35,w2,w3,w0,w1,w5,w6],[w8,w35,w2,w3,w0,w1,w6],[w8,w2,w19,w3,w0,w1,w5,w6],[w8,w2,w19,w3,w0,w1,w6],[w8,w2,w3,w64,w0,w1,w6],[w8,w2,w3,w0,w27,w6],[w8,w2,w3,w0,w1,w4,w5,w105],[w8,w2,w3,w0,w1,w67,w5],[w8,w2,w3,w0,w1,w6,w50],[w8,w2,w3,w0,w1,w6,w26],[w8,w2,w18,w0,w1,w4,w5],[w63,w2,w3,w0,w1,w4,w5,w22],[w63,w2,w3,w0,w1,w5,w6],[w63,w2,w3,w0,w1,w6],[w138,w2,w3,w0,w1,w5,w6],[w138,w2,w3,w0,w1,w6],[w15,w141,w3,w0,w1,w4],[w15,w142,w2,w3,w1,w4],[w15,w40,w2,w3,w0,w1,w4],[w15,w40,w2,w0,w1,w4],[w15,w72,w2,w3,w1,w4],[w15,w114,w2,w3,w0,w4],[w15,w73,w2,w0,w1,w4],[w15,w2,w112,w0,w1,w4],[w15,w2,w3,w143,w0,w1,w4],[w15,w2,w3,w18,w0,w1,w4],[w15,w2,w3,w89,w0,w1,w4],[w15,w2,w3,w113,w1,w4],[w15,w2,w3,w0,w75,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 253) (nx := stop_x_7) (decHints stop_P 4751 [0xfe2de4b01fe3be9c,0x4af10efe500fe316,0x71f1eab1e3cce60f,0x1d6e3b1e3c16fe9d,0xe0b1e1d0b1df71e,0xfc0b1d1d8b8b1d1d,0x771e1d5e23f1e78e,0x8fe7ae34e14e366,0xe361eab25fe04e7b,0xe305f4b2bfecb0bf,0x7e9c4e76e1d8e9c1,0xf0e70ffe1dee9c66,0xf9e863e81e785f65,0x326e305f1185f790,0xb3e17171e82e1332,0x5507fe10e8dbdb3d,0xfeab1100fe017fe9,0xbbb9e017fe93e502,0xb1e1d0e536fababb,0x3c0df2e1d8b8b8e7,0xfe7b07fe3ce7bee3,0xeb4e91e808fe4b05,0x7de91e53e2b3e24e,0x73e18c1df12e2b5e,0xbb0e2bb6e1b0e13e,0xb4b6e65e1b70ebb1,0xe2b6e703fe1b5e24,0xe6b0ebbde6be1b0,0xbb1b0ebb771e11e2,0x5e29e9114e60e10e,0xe02ebb0e613e74e4,0xde96e61fce61e17,0x9b7e2be021fe2bce,0xb0b4b4bdecb8e21e,0xfe21e4b9e24e4b0,0x2e126e4b5e26e4b0,0xf0e0be1be23e9b6,0xbe10cfe204fe11ef,0x8e01e7f71df17e27,0xf7e00e705fe90e1,0x18e387e16ec0f1ee,0x6b04fe12ed4f01fe,0xfe46b3e4cae109fe,0x42e64f5e12d7e104,0x64fee138f3e10efe,0x1ecd0e140f40f8e1,0x330e0b1ecd371df7,0xf6e31e70e08f1b1b,0x66771e35edb8e7e6,0xbb71ecd88f771ecd,0xf30e08f33831dfbb,0x774ecd26f772e308,0xe7471df7a0fa0f3b,0xd3fd3f33acac0e31,0xe3661e7a0f3e77e3,0x7726f3b1e71ea0fc,0x2e1551e15af5c1e1,0x5e1a4fde152e16af,0xb2de126f120f0e17,0x1fe1e7fae133ebe,0xe10e40f78f3e12e8,0xfe012fe7b7ebb09f,0xeab13fe7b0ffe70c,0xe23e18e004fe90af,0xfe11e766f1ce01ff,0xdfde17e2ae105f03,0x5fe2541df0e0b741,0x8e6b0efe1209fe10,0x441df0e3841dfce1,0x2e3d4f03fe105fe3,0x302fe780e762e76b,0xe7941dfde37e21e,0xe31e23e39e2341df,0x80e362e376e35e76,0x2e1b9f15e6b0afe1,0xdf0e382e365e309f,0xdb8e1241df0e3a41,0xe76b4e3dbdbee1ee,0x74e4b3b2e4b5e160,0x4b66771e4b5e4c0e,0xb1e0b0afa3fa3f3e,0xe1f31df8d8d0b4b4,0xe7be13e4b0b4e4b0,0xb6e785fae780e765,0xd4f2ed6f0e0b3e73,0x762e7f8f31e0bd4f,0xe0bb41df0e0b82e,0xb2ed6f0b0b041df,0xd6f29f5e0b9d9d2e,0xdb3db3ce70edbd6f,0xbe20efe11e7e8fdb,0x4e2dbdb33dbdb9e3,0xe366e32ee105fe3,0x363e30cfe202fe18,0xdf0e3c41df0e382e,0xefe60f70afe1c31,0xf60f22be9d19fe2,0x1fe9b6e6bbe9d226,0x37ae3c9fee6b3e30,0xfe34e111f11f212e,0x11e0b0e21f6b6b05,0xae13b3e14e9b02fe,0xb4b11f11f232e10b,0xf39f0ffe1f9f8e14,0xefe42e60efe71ed0,0x8e31e4dbe92ffe10,0xb04fe4b1ffe07af1,0x6f01fe311fe262ea,0x2fe008fe102fe35,0x75ead56f7701fecb,0xfe35e704fe3b0cfe,0xb12fe366e70eab00,0xfe356f0cfe208fe4,0x6fe41fee34ead03,0xe4d76f1eab0b0eab,0x5e0b8afed1e0b08f,0xb2e4dceab54f6eab,0xe7b2efe206fe13e0,0x1efbbe1b2efb801f,0xbbb35e1b5e7b2e1b,0xb2e3b801fe3b6bb,0xbbbb2e036f0bfe7b,0xe9b5e69afbbbb02b,0x4bbbbb5ecb2e20be,0xbbb3e1bbbb74e14b,0xb1b3e961e9b4c4cb,0xe3baf5e3aaf1be31,0x1df451df3e39b9b5,0x1b2e30e1b00fe035,0x1e1bae932e1ee30e,0x6e3dafee3caf0ee3,0xe31b1b10fe0551df,0x5de11e3bae19e51b,0x680e69e5724fe16e,0x1ec6e1de5891df2e,0xe103fe410e57e6ec,0xf0e1581df2e147f3,0x8fe2681df0e1f81d,0xbab1be7eaf03fe11,0xf8e4b4e302fe266a,0x1eab72e4b0efe386,0xfae305f9e315fe26,0x512fe6c4b12fe346,0xea1e7ce4b1afe33e,0x4b2e3552e35ea3d7,0xd746f86f4bce3d5e,0x1df07fe16e0b56fb,0x24fe16e0b01fe159,0x2e0b63f5e0b67e0b,0x5e0b57f3e0b691df,0x5cab5c6e11e0bfaf,0x2121105fabab0bf1,0xb9b9b6e26e1ab552,0xe11e586f74e2b3e0,0x72e107fe701fe01,0xfbe0f91df9e201fe,0x8fe057f2e75e546,0x1df738fecb105fe7,0x1ee95e757f1ce7b5,0xdfe92eec11ececde,0xe1ec00fe11e53e10,0x1d3e6c5eab110e58,0xc67f08fe6c7eab5e,0xabbe54f3eab02fe6,0xe65f0e73e4b0e71e,0x4b9e82f0e62e82f6,0xb7704fe4b2e82f5e,0xe785f00fe35e72e3,0x301fe82f667e82f4,0xe23b07fe31e82f9e,0x771e12e80e6be168,0x7e72e8de11afe211,0x32e24e386f04fe21,0xe2b3b3b1e2b2e20e,0xf11fe232e4b330df,0xe94e53e31e2ee346,0xedc5e1d4b5e309f,0x7f2ee1f79c79c3e6,0x1d23f1d5e69ee1f6,0x37fab0e10fbe623f,0x1bf61df071dfdeab,0xb9e0b1bfed0b0b3e,0xab0e80f54f54f1ea,0xb1b1b1e41f1b1b8e,0x1f54f1eab0e1b2ea,0xd97f1d41f15f97f4,0xf0b2e41f1e0b97f1,0x4fe10f27fab3e10,0xfed1e0b8e1b171df,0xab15f4eabde10f2b,0x10f2e1baeab07f5e,0xf15f9d3eab1b1b1e,0xe41f97f15f97f15,0x7e0b3bfed0ffed3f,0xfcde80f2eac7e80f,0x5eab07f80f2eabce,0x117fae16e54bf5e9,0x1091df0e1571df2e,0xe5c07f0e5671df0e,0xcce11e53e104fe9d,0xbf5e2110e5ae15c5,0xfe2112204fe13e55,0x1e206fe19e2f6f10,0x32e10efe010afe21,0xe210efe0f6f27fe2,0xb5e1f6f108fe028f,0xb20f3e0b6bf69e0,0xe0b112e0bd61dfae,0xf5c3b3b6e17bf02f,0x1f5c91f3b3b91f91,0x3b3b114b774b75c9,0x3c0e71717726f3b7,0x8bf6ae0b7e3b773c,0xe61df2e0b20f3e0b,0x1f9bfae0b07f2e0b,0xc91f791f5c75c779,0x785f77abf75c91f5,0xb3b3c3c7718f7bbf,0xa1df1a1df1e6d5e8,0xf1eab1ea0fde6d2,0xfa0f6ca0f8e6d2e8,0x41f41fa0f6ca0f83,0x976f41f83f27f37f,0xe60f50eabcbf13fe,0x8191df03fe9ddbfd,0xe864fde9da51df0e,0x24e91eab5b3e60f5,0x74e01e52e2b2308e,0xe2bebf776e09e97,0xbbba81df0e73e03b,0xe11e21e74e2b3e7b,0xe50e62b2b2119e22,0x81df6e77e1776e14,0xdf0e798f11e75e17,0x235e2b3e78d8dc81,0x5c01fe26e5c57f4e,0xf5e7fbf78e55e62e,0x881dfce703fe5c0c,0xe7d81df0e766f2e7,0x1afe44b4e7631df0,0xf09fe177115e75e6,0xf10e82e120f9e11c,0xe914e758f0e1e81d,0x9e1a4f18e06e836f,0x1e74e605fe12cfe2,0xcde9cbeac9e147f1,0xe80f17f12bfe06ea,0xe44e113fe028fe29,0xe1ce04e809fe123f,0xfe01b4e40b05fe44,0x12e61f0cfe2b1134,0x235fe911aeab25fe,0xdfe035fe41109fe,0xe39e5ae30efe0b11,0xfe01b10cfe5771ef,0xb72ebb18fedb1138,0x2b3316fedb8e02eb,0xb222ebb36eeb3cfe,0x73e12efe21ebb4e0,0x30cfe71b71b2e75b,0x4fe3b2e1b0efe9c3,0x2ebb36eeb02fe1b0,0xfe1b73e3b1ebb77,0xb8e02ebb3e2b5e01,0x12ebb0e3133119e1,0x3e5b1ebb6b6b2ebb,0xb3318fecb2cfe23,0x77eb08fe3bbb0efe,0xebb10f2ebb1e0beb,0x72ebb72f6eebd1f2,0x6b24fe51ebb4e0b7,0x4fe5b24fe53320fe,0x1ebb772ebb16eeb0,0x2e16e324fe533e3b,0xebb08fe80e4c2ebb,0xecb5b0ebb0df3e91,0xb8e04b4b2ebb2e46,0xbbe5b8e02ebb72eb,0x2dfe41ebb0afe8b,0xc03fe0b14e9b0bfe,0x4cbbbb6e4b00fe57,0xbbbb4b7c7c0e0b4c,0x2cf15fe53b1e0b22,0x1181181ecbbbb6e1,0xe2b3b3b0e577bbbb,0xbbbbb6ecb1c0e2d3,0xbc51df0e2d2e03e2,0x2d2d1e1c7e0bbbb2,0x1c6b6bbbbb31e2d8,0xcfae300e6f5b5b0e,0xe8a4f6e033bbbb3,0xdbbbbb7e0bbbb4cf,0xfe23b2e85cf7e8db,0xfe48e12e805fe02d,0x51e41e51e42e5c08,0x304fe42e56cf5c4e,0x211f11f371e5c4e4,0xe52e41e5fb5e40e,0x2e3b7e114fe40b0b,0xe2111e5ce3b1ffe1,0x1e7ae19b06fe126f,0x8771e12e79b4e19b,0xe19b07fe127fe40e,0x3e6b703fe1991dfc,0x6b2e21e655f6f0e6,0xf10a0df1eab7e6b2,0xddd8e67cf2e60a0d,0x17171e6a91df3e6d,0x3ecb4e20e4b660e2,0x8d442e22e30e4b66,0xae4b0e24b4b5e25e,0x67ecbbe282e266e2,0x4fe24ae25e382e2,0x1e287f2ecbde2a7f,0x6b9e5b61df1b0b0b,0xbde505fe7c3e0b0e,0x1df1b3e0b7eeb9e1,0xe7c1e0b0e6b9e5c6,0xb9e1b01fe5ee1b2,0x4e2fbfb3eeba7f1e,0x36e26eeb6b6b1ecb,0xb1ecb4e21e36e2be,0x2334e20e4b3e26b6,0x87f4e2433227e32e,0xc5e20e1660e73eeb,0x2e00e166771e10e4,0x79e19e25e8d3b3e1,0xd4fd4fce282e766e,0x2e762e7641df11e7,0x7f10fe23bee71e18,0x7f12c0df8d8d2e1b,0x1dfba1df3b3b1e7d,0xebb5e09e91de3b26,0x5f6eeb1e16e0ee51,0x5361dfca1df551eb,0x5f1e09e92cfb5fde,0xebb6e0ce53e7b0eb,0xb3b3eebb7f1eb5f0,0xe31e7bb1dfab7e23,0x22e14e01b1becec0,0x2b6eeb1ee0f7e0ce,0x1b1b0e2b74f74f4e,0xe10e76e001fe96e1,0xc1e9ab1ee0f0eab1,0xb1b0eec74f74f0ee,0xe00eec9e92e14e01,0x10ee0f1e0e0fe0f9,0xebeb0e10edb5e21e,0x79e08e26eeb381df,0xb0e00edb5e21e06e,0xe20e13e7481dfebe,0x7f4e70e25f776e0a,0x8e382e162e13eebd,0xbee15edb82e16ae1,0x6b2e1d4fbe109fe6,0x1be2bae0c2f2b2e9,0xc2e9ab2eec9eab8e,0xec3e90e2b9e0c2fe,0xf4eab0e5bec1e04e,0xbb0eabecec1eabf7,0x152e1291dfae41e1,0xdfe41eec52e12dde,0x164f00fe1f7f3e10,0x8751df6881e15b8e,0x5ecb2e207fe601fe,0xebb1e32e14e01e4b,0x5cfee8851df68865,0xebb5ecb2e2305fe6,0xe31ebb0e668f3e00,0x31b1df79b9b1ebb2,0xeb63db77c4f0b1b7,0xfbbbb74bbbbb73eb,0xd4b7113070df331d,0xe0b1ecd2b1df71ec,0x31e70e3af1b1b330,0x71e35edb0e7e6f5e,0xcd531df771ecd667,0xaf33431dfbbbb71e,0xd18f772e33af30e3,0x1b0e30e6b4b774ec,0x30edb6e26e34e21b,0xe6b334e4b4e200fe,0xcf5e34e21b1b0e30,0xbb4e2ae30edb7e23,0x2b114b224e30e2bb,0x2ae0d71df710e20e,0xdf2003e79e0ce15e,0x9e0e71df701e2c91,0x9b9b775e06e24cf,0x770e01e71e028f4e,0x1551e1d91df5c2e1,0x4fde152e1391df2e,0xd2de118f1e752e1a,0x1fe128fae1338d8,0xc1e19b168f4e12e8,0xbb4e7c0e6b8e51e7,0xe1b01fe500fe1b8e,0x4b4b3ec0f4b1e0b9,0xe31e26b6b4ecb4e2,0x2e2330e2be30e4b4,0x4b4b4e23b0e38e4b,0x3cda1df3c3c2ec0f,0x16e99ebb2cfb5fce,0xb6e002fe50e92f2e,0x3b3ec0f11eb5f0eb,0xb74f74fbbbb5e43b,0xb1b80f80f0e5b1eb,0xec05fe90e80f5e01,0xf1e0e0fe0f9e00e,0x113e04e21e51f0ee,0xe00e14e01e72c1df,0xb3fb3f0e07e19e29,0x9e77e42ec0f113e7,0x1fe000fe40e70e1,0x3b1eab2d3b5e90e1,0xb3eec2eab2b4e05e,0x4eab0e5b3b1e09e2,0xb0eab3b3b1eab38f,0xe20dfe10bfe01e12,0xfe86881e607fe12,0xecb2e230efe65cf0,0xbb0e678f3e00ebb5,0x9e19b9b1ebb2e31e,0xfe103fe3a2e31b1b,0x9e72f1e30ffe4b0b,0x70f0d0d1e72f8b8b,0xe70f05fe5baecc5e,0xf5e70f5e51f5ecc1,0x5f7d1e1d1eccae51,0x1e38efc2e7d1e1d9,0x1d7d1e1d4e23f0e1,0x334b1e3ae15e348f,0x3fe352e38b8b9e1,0x6b1e30ffe4b0dfe1,0x21b1b330e0b1e33e,0xedb00fe23cf6e34e,0xe30e2bbbb4e2ae30,0x3b52e31b2e34b224,0x5fedb4e3b03fe35e,0x2004e606fe3ce3b0,0x8b1df704e2e91df,0xe0ee24cf6e03e71e,0x1e0e7f4e09b9b775,0x7d8b2e31770e01e7,0xfe10bfe4b0bfe03e,0xe7d0eaccdcd1e313,0x330df330df6d1e70,0xe71ecd8cf77ecd6d,0xe711f11f4e72e7d2,0xe3b88f2e11f0ecd2,0x10efe38b8b10fe33,0x2fe39330b9e30cfe,0xe31efb9e303fefb0,0xbfe4b0dfe34efbe,0xc07fe38b5e30efe1,0xe7d4e616fe008fe4,0xe70f3e7dbcbc48f0,0xbca0fbc1d62fa0f5,0xe70f8e60e3b62f1d,0x6e70f9e7dfc2e7d3,0xf1e3b5e61e70f4e6,0xbc1e31e64e3b2e34,0x6fe115fe7b09fe0,0xe10bfe0a2e38b6e3,0xe11e30bfe102fe3e,0x6e7ce2b3e14e701f,0x1b3e198f1e11f8e1,0xbb7c7cbbbb0e7c6e,0xe7c8e64e1b7c7cbb,0x3e1b2ebbee1bce61,0xe1b1ebb0e698f3e7,0x23e4b4e2ee4bbe6b,0xebb0e4bbecb02fe,0xebb771eab1e20e6b,0xf616e60e00ebb1b0,0xebb5e26e4de69c,0xebb7e02ebb0e617e,0xb11ae707fe41be60,0x1e706fe115fe21e3,0xc1ecd4b1df71ecd1,0xb1e6cae31ea1f3e6,0xf34fa1fa1f1e33ed,0xe6c331ec4f4ecd34,0x1ecee130f8e45e75,0x1df3e10efe440f0e,0x15b8e164f04fe1a3,0xfe100feab951df4e,0x77ee168e210fe90e,0x72e802fe11bfe211,0xdb6e1bedb177115e,0xe18e2b0bfe09e43e,0x5fe08e40e2b1eab9,0xde91cfe006fe7b2,0x18fe00dfe91e2c6e,0x11fe2b6e004fe2b,0xecb2e2121fe617fe,0xd8d229b9b226b6b2,0x39f9b9b1e14b4b28,0xb1178d8d779b9b77,0x9b9b6b6b1c0df9b9,0xffe6778c8c8d8d1,0xf6b6b26b1ecb2e28,0x769f76b1c0df1c0d,0xc0df6b1c0df6bd8f,0xf04fe164e13b0e11,0x3fe10b0e130e192,0xe149f259f24e13e2,0xfe6bd8fae1b7fb,0xfe370e314e6bbe3,0xa7f02fe329f0b0b0,0x6bae349f219f25e3,0xe51fce72e0b8e72f,0xf51f08fe7de0b0bf,0x1fe1de3ee21e0bf8,0x8e21e309f110fe31,0xe4b0e4c7e24e4b44,0xc9f4b3e25e3660b7,0x2ae4b2e28d8d2e0b,0xd4fd4f01fe240efe,0xfe237e2d31df2ecb,0x9f2ecb02fe2a9f00,0x4e13b7e160e71e29,0x5e06a3fa3f7e1ae2,0x9e18d8d2e7f9f0e1,0xfe23bde780e76ae7,0x8e15e70e10e7db10,0xdf12c0df15e7d9f,0x6b0efe11e7e9f12c,0x4e1dbdb0efe10afe,0x6fe86b5e1d4fd4f,0x387f399f6e311e8f,0xdb3e1d7f1e9f4e13,0xd1e52f1e0b0e6db1,0x74ea3f2e761f61f6,0xf2e0b1ea3fbbbb1e,0x6e723f11f11f4ea3,0xb0bfe35e0b0af11f,0xb1e110fe012fe4b8,0x364e381e6bbe35e6,0x59f8d8d2ce3a9fbe,0x81e6b03fe312e322,0x40f04fe10e0b64e3,0xd8d29e164e13b0e1,0x32e1141df12219f8,0xafe1d9f7e1e31df1,0x30e764e180e169f0,0xfe107fe0a2e38b2e,0xb9f10cfe002fe303,0xe2b3e06e2bde01e3,0xe65e7ebf2b4e703f,0xb4e60ec80dfae615,0x1bf41df08fe1b0e4,0x80df77ebf2b3e77e,0xd41df8d8d7c80dfc,0xe666f07fe600fe1b,0x5e1b051dfee1b3b9,0x1be41df7151df2e7,0x60e96f9e6889e65e,0x2e26e92e60e80f4e,0xb8d8d26b6b226b6b,0x6fab96f96f5e16b6,0xe07abab7ababd6fd,0xfabab4a0df4a0df5,0x64a0df8d8d196f96,0xe91e63b8e68807fe,0xb74e06b6b26b1e26,0xa0dfab4a0df3e07a,0xe0ee0b00fe3b1e64,0xe2de5b500fe3b06f,0xfe205fe90cfe106f,0x1b00fee3f0ffe012,0xfe5b05fe35e26e9,0x9e79e0bbe5b2e0b0,0xe3b9e0bee800fe3b,0xead1b00fe3b1e0b5,0xad1b02fe3b9e30cf,0xfe19e38e3bbe4d8e,0xcfe118fe016fe908,0x6e4dee2b76f1e90,0xe010fe208fe133fe,0xfe0ee0b00fe5b22f,0xffe015fe90afe106,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_1 : List (List Nat) := [[w15,w2,w3,w0,w21,w4],[w15,w2,w18,w0,w1,w4],[w15,w3,w144,w0,w1,w4],[w28,w25,w3,w0,w1,w4,w5,w6],[w28,w25,w3,w0,w1,w4,w6],[w28,w3,w0,w1,w4,w67,w5],[w28,w18,w0,w1,w4,w5],[w47,w2,w145,w0,w1,w4,w5],[w47,w34,w3,w0,w1,w4,w5],[w38,w2,w3,w0,w36,w4,w5],[w29,w14,w2,w3,w0,w4,w5],[w29,w2,w3,w39,w0,w4,w5],[w29,w2,w3,w0,w1,w7,w6],[w31,w16,w2,w3,w0,w1,w4,w5],[w31,w16,w2,w3,w0,w1,w4,w6],[w31,w2,w3,w0,w1,w4,w5,w26],[w31,w2,w3,w0,w1,w4,w22,w6],[w31,w2,w3,w0,w1,w4,w6,w26],[w31,w2,w3,w0,w1,w7,w5,w6],[w31,w2,w3,w0,w1,w7,w6],[w20,w14,w240,w0,w1,w4,w5],[w20,w96,w2,w0,w1,w4,w5],[w20,w146,w2,w0,w1,w4,w5],[w20,w102,w0,w1,w4,w7,w5],[w20,w2,w0,w36,w1,w4,w5],[w20,w2,w0,w1,w4,w139,w5],[w141,w3,w0,w1,w4,w5,w6],[w141,w3,w0,w1,w4,w6],[w142,w2,w3,w1,w4,w5,w6],[w142,w2,w3,w1,w4,w6],[w14,w241,w2,w0,w1,w4,w5],[w14,w106,w2,w0,w1,w4,w5],[w14,w2,w18,w0,w1,w4,w5],[w40,w2,w3,w0,w1,w4,w5,w6],[w40,w2,w3,w0,w1,w4,w6],[w40,w2,w0,w1,w4,w7,w5],[w40,w2,w0,w1,w4,w5,w22],[w40,w2,w0,w1,w4,w5,w6],[w40,w2,w0,w1,w4,w6],[w96,w9,w2,w0,w1,w4,w5],[w106,w2,w3,w0,w1,w4,w6],[w106,w2,w0,w1,w4,w7,w5],[w146,w9,w2,w0,w1,w4,w5],[w146,w2,w3,w0,w1,w4,w6],[w16,w25,w2,w3,w0,w1,w4,w5],[w16,w25,w2,w3,w0,w1,w4,w6],[w16,w2,w3,w0,w1,w11,w4,w5],[w16,w2,w3,w0,w1,w11,w4,w5,w6],[w16,w2,w3,w0,w1,w11,w4,w6],[w16,w2,w3,w0,w1,w4,w5,w50],[w16,w2,w3,w0,w1,w4,w5,w52],[w16,w2,w3,w0,w1,w4,w51,w6],[w16,w2,w3,w0,w1,w4,w32,w6],[w16,w2,w3,w0,w1,w4,w6,w50],[w16,w2,w3,w0,w1,w4,w6,w52],[w16,w2,w3,w0,w1,w7,w6],[w16,w2,w0,w1,w4,w22,w6],[w16,w2,w0,w1,w7,w5,w6],[w16,w2,w0,w1,w7,w6],[0x33cc33cc33cc33cc,w2,w0,w1,w4,w5],[w23,w3,w0,w1,w21,w4,w5],[w23,w3,w0,w21,w4,w5],[w102,w2,w3,w0,w1,w7,w6],[w25,w9,w3,w0,w1,w4,w5,w6],[w25,w9,w3,w0,w1,w4,w6],[w25,w2,w3,w0,w1,w4,w5,w26],[w25,w2,w3,w0,w1,w4,w22,w6],[w25,w2,w3,w0,w1,w4,w6,w26],[w25,w2,w3,w0,w1,w7,w5,w6],[w25,w2,w3,w0,w1,w7,w6],[0x55aa55aa55aa55aa,w3,w0,w1,w4,w5],[w72,w2,w3,w1,w4,w12,w5],[w72,w2,w3,w1,w4,w5,w32],[w72,w2,w3,w1,w4,w5,w6],[w72,w2,w3,w1,w4,w6],[w114,w2,w3,w0,w4,w5,w6],[w114,w2,w3,w0,w4,w6],[w9,w2,w3,w0,w27,w1,w4,w5],[w9,w2,w3,w0,w27,w1,w4,w5,w6],[w9,w2,w3,w0,w27,w1,w4,w6],[w9,w2,w3,w0,w1,w4,w76,w5],[w9,w2,w0,w36,w1,w4,w5],[w9,w2,w0,w1,w4,w139,w5],[w73,w2,w0,w1,w4,w12,w5],[w73,w2,w0,w1,w4,w5,w32],[w73,w2,w0,w1,w4,w5,w6],[w73,w2,w0,w1,w4,w6],[w77,w3,w56,w0,w1,w4,w5],[w77,w3,w0,w1,w4,w6],[w35,w2,w3,w0,w27,w1,w4,w5],[w35,w2,w3,w0,w27,w1,w4,w6],[w35,w3,w0,w1,w11,w4,w5,w6],[w35,w3,w0,w1,w11,w4,w6],[w35,w3,w0,w1,w4,w5,w50],[w35,w3,w0,w1,w4,w51,w6],[w35,w3,w0,w1,w4,w6,w50],[w2,w34,w3,w56,w0,w1,w4,w5],[w2,w112,w0,w1,w4,w5,w6],[w2,w112,w0,w1,w4,w6],[w2,w19,w3,w39,w0,w1,w4,w5,w6],[w2,w19,w3,w39,w0,w1,w4,w6],[w2,w19,w3,w64,w0,w1,w4,w5],[w2,w19,w3,w64,w0,w1,w4,w6],[w2,w19,w3,w0,w27,w1,w4,w5],[w2,w19,w3,w0,w27,w1,w4,w6],[w2,w19,w0,w1,w4,w5,w26],[w2,w19,w0,w1,w4,w22,w6],[w2,w19,w0,w1,w4,w6,w26],[w2,w19,w0,w1,w7,w5,w6],[w2,w19,w0,w1,w7,w6],[w2,w3,w145,w0,w1,w4,w6],[w2,w3,w56,w0,w1,w11,w4,w5],[w2,w3,w56,w0,w1,w4,w6],[w2,w3,w184,w0,w1,w5,w6],[w2,w3,w184,w0,w1,w6],[w2,w3,w143,w0,w1,w4,w5,w6],[w2,w3,w143,w0,w1,w4,w6],[w2,w3,w18,w0,w1,w4,w5,w6],[w2,w3,w18,w0,w1,w4,w6],[w2,w3,w89,w0,w1,w4,w5,w6],[w2,w3,w89,w0,w1,w4,w6],[w2,w3,w113,w1,w4,w5,w6],[w2,w3,w113,w1,w4,w6],[w2,w3,w242,w0,w1,w7,w6],[w2,w3,w64,w0,w1,w7,w6],[w2,w3,w0,w75,w1,w4,w5,w6],[w2,w3,w0,w75,w1,w4,w6],[w2,w3,w0,w36,w1,w7,w6],[w2,w3,w0,w36,w1,w6],[w2,w3,w0,w36,w13,w4,w5],[w2,w3,w0,w36,w4,w44,w5],[w2,w3,w0,w27,w1,w7,w6],[w2,w3,w0,w27,w4,w5,w52],[w2,w3,w0,w27,w4,w32,w6],[w2,w3,w0,w27,w4,w6,w52],[w2,w3,w0,w1,w11,w4,w5,w6,w26],[w2,w3,w0,w1,w11,w4,w6,w26],[w2,w3,w0,w1,w4,w12,w5,w185],[w2,w3,w0,w1,w4,w12,w5,w186],[w2,w3,w0,w1,w4,w12,w5,w187],[w2,w3,w0,w1,w4,w12,w5,w140],[w2,w3,w0,w1,w4,w12,w5,w105],[w2,w3,w0,w1,w4,w12,w5,w188],[w2,w3,w0,w1,w4,w243,w6],[w2,w3,w0,w1,w4,w244,w6],[w2,w3,w0,w1,w4,w182,w6],[w2,w3,w0,w1,w4,w185,w6],[w2,w3,w0,w1,w4,w186,w6],[w2,w3,w0,w1,w4,w181,w6],[w2,w3,w0,w1,w4,w187,w6],[w2,w3,w0,w1,w4,w140,w6],[w2,w3,w0,w1,w4,w245,w6],[w2,w3,w0,w1,w4,w105,w6],[w2,w3,w0,w1,w4,w246,w6],[w2,w3,w0,w1,w4,w188,w6],[w2,w3,w0,w1,w4,w247,w6],[w2,w3,w0,w1,w4,w183,w6],[w2,w3,w0,w1,w133,w5,w6],[w2,w3,w0,w1,w133,w6],[w2,w3,w0,w1,w189,w5,w6],[w2,w3,w0,w1,w189,w6],[w2,w3,w0,w1,w117,w5,w6],[w2,w3,w0,w1,w117,w6],[w2,w3,w0,w1,w190,w5,w6],[w2,w3,w0,w1,w190,w6],[w2,w3,w0,w1,w67,w5,w6],[w2,w3,w0,w1,w67,w6],[w2,w3,w0,w1,w71,w5,w6],[w2,w3,w0,w1,w71,w6],[w2,w3,w0,w1,w147,w5,w6],[w2,w3,w0,w1,w147,w6],[w2,w3,w0,w1,w191,w5,w6],[w2,w3,w0,w1,w191,w6],[w2,w3,w0,w1,w7,w248,w6],[w2,w3,w0,w1,w7,w44,w6],[w2,w3,w0,w1,w7,w5,w6,w50],[w2,w3,w0,w1,w7,w5,w6,w52],[w2,w3,w0,w1,w7,w6,w50],[w2,w3,w0,w1,w7,w6,w52],[w2,w3,w0,w21,w4,w5,w6],[w2,w3,w0,w21,w4,w6],[w2,w145,w0,w1,w13,w4,w5],[w2,w56,w0,w1,w4,w7,w5],[w2,w18,w0,w1,w13,w4,w5],[w2,w18,w0,w1,w4,w7,w5],[w2,w18,w0,w1,w4,w12,w5],[w2,w18,w0,w1,w4,w5,w22],[w2,w18,w0,w1,w4,w5,w32],[w2,w18,w0,w1,w4,w5,w6],[w2,w18,w0,w1,w4,w6],[w2,w89,w0,w1,w4,w7,w5],[w2,w0,w75,w1,w4,w7,w5],[w2,w0,w36,w13,w4,w7,w5],[w2,w0,w21,w4,w7,w5],[w34,w249,w3,w0,w1,w4,w5],[w34,w3,w56,w0,w1,w4,w5],[w34,w3,w0,w1,w13,w4,w5],[w34,w3,w0,w1,w4,w7,w5],[w34,w3,w0,w1,w4,w6],[w3,w144,w0,w1,w4,w5,w6],[w3,w144,w0,w1,w4,w6],[w3,w0,w1,w11,w4,w250,w5],[w166,w2,w3,w0,w1,w4,w6],[w118,w2,w3,w0,w1,w4,w6],[w225,w40,w2,w0,w1,w4,w5],[0xccccfcfc,w2,w3,w0,w1,w4,w5],[0xccccffcc,w2,w3,w0,w1,w4,w5],[0xccfcccfc,w2,w3,w0,w1,w4,w5],[w167,w2,w3,w0,w1,w4,w5],[w167,w2,w18,w0,w1,w4,w5],[0xddccddcc,w2,w3,w0,w1,w4,w5],[0xfcccfccc,w2,w3,w0,w1,w4,w5],[w10,w251,w77,w3,w1,w4,w5],[w10,w251,w2,w3,w1,w4,w5],[w10,w219,w34,w3,w0,w1,w4,w5],[w10,w69,w2,w3,w0,w1,w4,w5],[w10,w77,w3,0xfafafafaf0faf0fa,w1,w4,w5],[0xff00ffaa,w2,w3,w0,w1,w4,w5],[0xff00ffcc,w2,w3,w0,w1,w4,w5],[0xff00fff0,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 253) (nx := stop_x_7) (decHints stop_P 4926 [0xb1e3b0e0b00fe3b,0xfe66e3b5e0b8af2e,0xd76f2b1b00fe5b01,0xb02fe06e4d7af9e4,0x9e30efe7b1b02fe3,0x32e0b4e35e4b0e6b,0x4fe3ce59e32e50e,0x61dfbe35e6b32e4b,0x1fe502fe35e55e36,0xfe019fe34b06fe30,0xf2ea16e3dafbaf20,0x15e09ea8b5eacc1d,0xfaaf1e12e34e8b6e,0x6bee1ee2b7af13ca,0xb03fe2b0cfe00efe,0x4c2bfe011fe2b9e6,0x7fe31b01fe10ffe,0xaeab11fe21e3eaf1,0xab1ffe6b1e718fe4,0x668e21eabbe109fe,0x7110e78be10e81e1,0xe16e71e60bfe2117,0xb1e711e70e17706f,0x77113e20e41e73b3,0xe24e02e12e71e13b,0x1e1ae78811776e10,0xe91e7551e70e03e7,0xe71e0577abab3e20,0x6e00e23e092f92f2,0xf2e79b001e780077,0x8c0e7d8f2e72e0ac,0xe02e12e70e16e20e,0x6b13e2381dfebeb3,0x2e70e06e2aeebae0,0xc0f2e01e70e13b3b,0xebb004e2113bc0f,0xf9afbec0f39f5e0,0xf2e70e06e22e71ec,0x81dfebeb2e140f40,0x69f8e02e76b03e24,0xe13b3e2779af9eeb,0x1e70c1df77112e76,0x77e1ee25e820f20f,0xeb1e79b8eeb78f17,0xf1e7661e7668e20e,0x40f5e79d9d0e3b0d,0x16fe20e81c1df2e7,0x3b0dfebeb6e9dacf,0x10fe29b2e768f9e7,0xeab10fe32ea05fe3,0x1eab2cfe315fe261,0xfe208fe4b05fe26,0x4fe02afe200fe01,0xe38b13fe25e7faf1,0xb33e4b15fe38b04f,0x8e345fecb1e30bf4,0x3b33ecec7e32cfe5,0xe81e4c332b2b333b,0x6e314fe534e3b09f,0xfe5b3b8e8dbdb3ec,0x4e3b0bfe824fe50e,0xb9e80cfe502fe1c3,0xd04fe217fe34e3d3,0x7fe34e3d13fe33d3,0xd14fe302fe1de4b0,0xe36e3d7eab0ea6e3,0xe9c0e3dae9c4e4bb,0xe14e68e912fe003f,0x10e70eab0e72eab0,0xe701fe2b0e10e70e,0xb0e70eab1e71e613,0x6fe00e70e10e70ea,0xf779e604fe932e10,0xafe2abab772eab66,0xb0e73e6fbf00fe00,0x10fe2107fe077aba,0xe1fbf1ee723fe90b,0xfe05ea01fe61f1cf,0x70eab14e66e97722,0xe2b11771177abab7,0xee3f0bfe61efe1b3,0xbabb31df4e66e934,0xf9e609fe1b22ab7a,0x69e6c03fe38e9ce3,0xae004fe91afe3be7,0xe91e20e51eabfbfb,0x555eab6cf6e009f,0x90b02fe09e9106fe,0x9c7e16cf1ce01ffe,0x3b68e6c7e79e4b8e,0x4fe91e716fe4bbe,0x20ebb1eab1e9b9e6,0x51e2bae51de022fe,0xb333e8c33224e40e,0x772e2b0e5114e2,0x92e2b1e41e92b9e9,0x24e90e51e13fae59,0xab1e13f3e2b1e532,0xe900772e13f0e50e,0xe913f13f1e913f4,0x24449f8c8c2e9bcf,0xdf712e7be11e2b1e,0x2e2b3e21e9be25b1,0x71e12e73e14e01e5,0x20e2b6b1df330e17,0xab7170113b2b212e,0xbb8c8cbbbb1d41df,0xe01e13f1e22b2bbb,0x2b1e77b1df702e7b,0xe05e513f3e24e93e,0x772e04e972e00cf1,0x177bbbb8c8ce41df,0x5e50e32e933228e4,0xe972b2b16e42e92b,0x712e7de01e20e2b0,0x7c2f7ae14e2d71df,0xbb8e7b3228e9007e,0x7b6e90e4bb7e7b3e,0xe90e4bbbb111e97b,0x2fae11e21ebb4e40,0x5e29b112e72e01e9,0xe11e00e78e176e01,0xe7b1e53228e91e04,0xe9ccf998c8c0ebb7,0x7bbbb159f2e92e52,0x79b00779e01e24e4,0xdcf3e2e71df700e,0x72e0c2f73e02e72e,0xe55e104fe43e11e,0x10e59e10efe45e3b,0xab112e506fe1550e,0xfe015fe92e508fe,0x19e43ebb2e3b36f0,0x7fe120fe45502fe,0x16163e10b0e455ab,0x50cf1e42e50e10b1,0xdf6e1bcf5ccf2e41,0x1dcf2e10b0df10b0,0x551e51dff51dfacf,0x6e3cea2e19e01e21,0x1a1df1efc1e6ae9b,0xed5eb2f67f1bfefc,0xf0ebc4e62f4efc4e,0x1efc1ebc4eed3e62,0xdfa10dffcfc7eed,0xf0e62fceedfcfca1,0xb2f06febc2a1dfb2,0xeb2f3bf5d5d67f3e,0xc1e62f2ebc2e62f4,0x44f1eed62f62fbcb,0xbf1bfbdbd931dfed,0xe20f5e28af44f0b2,0x40e58e78e5c1e0b0,0xe72e5c05fe4faf6e,0xe01f1b4bbe7be4b,0x31f1e01f0e0b4e1b,0x1f761df1e0b961df,0xe0bbbbb3e0bbb2ec,0xc1f7bf0b01f1edb1,0xf314f34b4b4e1b8e,0xe0b14f14f314f3c1,0xe01f1b1b0b2ec1f0,0x1f7e01f0e0bde1b4,0xb861df5e0ba61df3,0x1f1e1b2e01fbb3e0,0x9bf0b01f01f332e0,0x29f1e0b9e1b5e01f,0x2b0ec1f14f314f33,0xe92b2e57e900778e,0x24432e42e2b6e7b1,0xe7b00778e2b221e9,0x1e52e92b4e53ebb3,0xb4b4b3e96e7b2e7c,0xbb3e2b1e90e2bbbb,0x9007714e90ea8f1e,0x50ebb1e9a8f2e52e,0x9f5e93e5a8fa8f3e,0xe5119e2b2bbbb31,0xe0b0e54e41772e2b,0x5c5c3e40e2b7bf56,0x4e50e6b442b2b1e5,0x34e2b4e4320e32e4,0xe5c3e5791df14e5c,0xf555e7b1e5130e28,0x4e54e5c4e5ae5c9b,0xe5cbcf2e51e30e6b,0xb0e5223232322339,0xea1e4bae6b1e22b2,0xb0cfe12fbe69e8bc,0xfecc04fea1f06fe0,0xfe5bcccca1fa1f06,0xf1ea1f4e51f9e70d,0x7e51f04fea1f2e51,0xb10fe5b72f72fae7,0xf1e0b08fe3c0afe0,0x5b5bcccc770ecc51,0xe0b1e7cccc77cccc,0xe0b04fe1c0b4e5b2,0xccccf8f1e0bbe3cd,0xe0b10fe80e5b7cc7,0xecf3ecc08fe3c0af,0xfcccc3b3bccccecf,0xbecfecfccccecfec,0xb04fe80b4e3b4e0,0xfccecf2eccbe3cde,0x3e23f0ea5f0e3bec,0xe31e73c1df373e3,0x4e77e34e14e36677,0xfccccdb1e36e79e3,0xb8c8cebeb6374c1d,0xa5f8cbbbb8c8cbbb,0xf65f7374b2e70e13,0x373e33edb0ea5f65,0x66770ecc1e75c1df,0x71ecd281df771ecd,0x2e30ea5f338cbbbb,0x77e3bbf4e71e3a5f,0xcd77e8f4e70e25f7,0xe34edba0fa0f4b0e,0xe78cf377ecd66771,0xe377331ec4fcccc1,0x6e7e6fc4fce30e7a,0xe1d02fe766e71efc,0x73e65f15fe38b0cf,0x66e71eab1e7abf4b,0x15f0e1dabab02fe7,0x1d9c1d9c1d9e715f,0xfab23fabd1f5e73e,0xe32dfe209fe70e23,0xfe12cfe27337713f,0xfe1b2efe533ae70a,0x733770e311e06f06,0xb2e06f1e73377337,0x6f9e1b16fe534e3,0xe40e3b7373309f1e,0xe15e001fe1ce018f,0xbb6e316fe51e80bf,0xdb5e29b8e8dbdbbb,0xe23e6b68c8c3e30e,0xb6e21b31e2be3660,0x21e36e2be30e21e4,0x6b68c8c3e30edb5e,0x1b31e26e3660e23e,0x3227e32e21e8c6e2,0xe21e8c2299f4e243,0x3e52e39e2461df32,0x1bf41df06fecb8e2,0xe2bbbb3e1bbbbb2e,0x2561df3ae232efb2,0xcb05fe2be52e1bee,0xcbb2e1b051df06fe,0xb61df1b08fe0b1e7,0xe1b7eebde1b04fe5,0x5fefb1ebb4e0b220,0xbde1b02fe52e1b0,0xebb20e1b0e3c9f1e,0xb1b1b07fe0b6efb7,0xe1b06fe5c61df1b0,0xe1b4eeba9f1e0bd,0x2e10e7b4e2b7efb2,0xe39e7b1e15e7bce3,0x333e11e38e2b8e19,0x4e1b5e501fe1b8e5,0xbfe606fe1b0bfe3b,0x1e57e1b8e534e3b0,0x3b9e69e1bee53e1b,0xdf1eab1e17eb1df1,0xbbbbab1ee0f17771,0x22b2b18cbbbb8c8c,0x78e01e7fb1dfabde,0xe7871df5eab5b5b7,0xbb4e01e71eabdbf3,0xbe2b1e1ec2e08cbb,0xb2b2b0e11e2b1b1b,0xb971df6eabce11b1,0x773e8c6e12eab4e2,0xec5e92e8c0eab1e1,0xcec0e31eec1b1b3e,0x5b5b8c8c5e01b1be,0xfab4eeca71df5eab,0x2b7e00e8c1eabfc,0xc3e18e20e11e8c2e,0xe166770e11e768c8,0x77e16e7b71df6e08,0x68c8c3e08e21e0be,0xb771e066770e31e7,0xdf3e7c71df5e09b9,0xf774e00e8c1e0521,0x1e8c77e9f4e70e25,0xfbb04fe3bbb09fe5,0x5faeeb5e16e0261d,0xbe01bfe7b1ebb3e4,0xec0ff9f1e45f0ebb,0xe52ebb5e3b3e45f7,0xbb5bbbbde3cbb09f,0xe45f4ebb6e0361df,0x2fe56e3b7eebd9f1,0x7e17e3cf0f2e3c61,0xd13b3b38f1ec3b3b,0xf173b3b2eeb2b8d8,0xb7753b3b2eeb77e7,0xf0f2e560afe577e3,0xfec7ec77dbf71f55,0x7ecf7fecfcf7a31d,0xb557728f7521df1e,0xb2d2d0ffe01bfe93,0xe02dceab1ebb72ea,0xc7e16e31e24e2b19,0xfb19e2b5e03b79c9,0xe7338e4b4e03e3fb,0xaf6e014fe9331e12,0xba4f04fe0bb5eab6,0x108fe0bbbb0e73ea,0xe19b9b0cfe112fe4,0xb1e2ae9710fe13b4,0x172e62e9d0e86b26,0xdf15e63b3e63e9d7,0x1fe41e60c0df10c0,0xeab1e71e6104fe00,0xe70e10e70eab0e70,0x19fe932e106fe00,0xbab0e73e647f0ffe,0x2b37f55107fe077a,0xd2f14e0ce91b1b7e,0xeab0e50eab1e51e,0x2f1ae00e50eab0e5,0xbbbbb1eab0e5b1ed,0xe2b0eab0e2b1ea,0xe927f0e532e106fe,0x4bf9e004fe96e1be,0xe055abab0e53ed2f,0x1dfab3ed2f17f04f,0xe2108fe0bb0eab9b,0xb3b3b05fe04e100f,0x10e2b1eabbbbb1ea,0x232e106fe00e2b0e,0xf0ffe05bfbe013fe,0x108fe0bb0eabab1d,0xbfe606fe5b2cfe5,0xe69e1c14fe534e5b,0xe1500fe128fe25b9,0x411e708fe1aa1df0,0xf07fe1fcf3e11efe,0xe164f64fae164f64,0xab2e102fe41e15bb,0xc771df3eab5b5b0e,0x3b4e01ec5f03fe12,0x8c1eabbbbb1eab3b,0x1ee0bbbb1e1cb1df,0xabcbf6e018fe932e,0xec5f09fe0871df2e,0xbb0eabdb1dfae02,0x250e20a1dfce21be,0x7cf1e13e620f09fe,0x51df0e164f3e19e7,0x19a1df0e150bfe16,0x70e1775e8721df0e,0x60f60fabf7177117,0x1f2325e84e81f0bf,0x820f820f2e9d81f8,0x80e9d7172e81cf3e,0xdbdb1dbcccceaf5e,0xe8181df88b3f4e8,0x110fe01efe2bc9e2,0x128fe21e11cf171e,0x721df17e7951dfde,0x7e1225c8e1bbf8e1,0x1b91df5e133ebeb2,0xcfe1521df9e150e,0x1df4e12e7881e188,0x8e32e21e19b2e182,0xbb6e35ebb9e05ebb,0x337e6751df69e86e,0xe617e05ebb8e32e2,0x8e9b4ebb6e31ebb4,0x8e32e22e84e9b6e6,0xb0e6821df7e05ebb,0x8665e86ebb6e35eb,0xb2b2117e9b851df6,0xbbbb8d8d00713b30,0x9c1df7bbbb981df7,0x8f3e24e9770e2b11,0x5e5a8fa8f2e2a8fa,0x1df776e0be9772e0,0xf077bbbbb81df715,0xe23e2b1e73e0ac1d,0x1e6c3e109fe002f,0xe114fe08e31e6c0e,0x2fe21e10e31e6b3,0x70e31e73e4b09fe3,0x30e11f16fe08e31e,0xe0b1e10e31e6c1e1,0x1f72f61f776d7e77,0xec4f00fe723f11f1,0xfe22e7bbbb1e74,0xe10e31e73e10bfe3,0xe58e35efb08fe0b1,0xe53e0b6efb20fe3d,0xb3e66e3b20fe026f,0xbb5b5b1edb116fed,0x5b22fedb1ebbab1e,0xbb7ecb28fe53e66e,0xe011e0b1ebb1b2e,0xefb5e0b2ebb72ebb,0xb7ecb5b6eec3e0b7,0xbb1cfeec1ebb32eb,0x2ebb0ecc11ed5f3e,0xbb7e5b5ed5f2ebb7,0x1b1e79b9b2ffe23e,0x3e87e9b0cfe81ebb,0x4b1efe92e1b0dfe5,0xb6e92ebb72ebb0e3,0x3e010fe1b3ebb6e3,0xab1ebb0e5b0eb4f1,0x11eb4f04fe1b1ebb,0x4f2ebb3372ebb0e3,0x2ffe23ebb7e5b5eb,0xe0b3e86e9b17fecb,0x7710f0afe3cbb0df,0xbb0e3b0e0bc0fc0f,0xf0af1e0b1ebb3b1e,0xb3b1ebb3b3bc0fc0,0x53e0b7e3b5e0b2eb,0xb6e9b20fe6b26fe,0x55f04fe5b26fe53e,0xf2ebb72ebb0e311e,0x6fe53ebb7e3b5e55,0xe81ebb1b2ebb7e32,0xdf3e93e87e3b0bf,0xb32ebb7ecb5b0ecb,0xbb0e5b0e817e01eb,0xbb05fe5b1ebbab1e,0xe0b3ebb7e5b0bfe8,0x20fe4bae5be4b0df,0x661df03fe0b39efb,0x6dbdb3db6e300fe5,0x3b20fe126fe53bbe,0xec1ec6e114fe579e,0xb5b1119fe4c3bce6,0xe08d8d7abab77ab5,0x26e939e5b18fe4c8,0x70e647f6e033235e,0x53bce60e1c7e07ab,0x1b06fe3b2e1b0ffe,0x770e31774b4b02fe,0x771b0e3b2eeb7733,0x52e1b05fe50bce3b,0x73733877879e1bbe,0xbaf9e1b3b3b0e1b7,0x11abab13e005fe1b,0xabab2af2afab5b5b,0x3119e1b8e08d8d2b,0x35b5b336b6b0e313,0x1b5b5b0e6b38d8d3,0x1bdaf9e1b3ce5b33,0x51dfabab17f3e0ae,0xe1b7e02afab2afd,0x1b6b6b36b3383383,0x61df0dfe0b5b5b0e,0xb5c7710f0afe3c7,0x3b10f10f5c0e3b1e,0x81e0b5c8d8d10f3b,0x7788f3b73b3bebeb,0xfe0bae3b5e0b2eeb,0x10f00fe3c861df04,0x10f5c10f1e0b5c77,0xf7281df0b81e0b5c,0x6fe53b1e0b77531d,0x70e31331104fe5b2,0x3350e3b2eeb77337,0x839e1c14fe53ce3b,0x3b3b0e5773733833,0xe300fe3b3e812fe5,0x8d8d33b3b33ecec7,0xe53ae3b09fe80e4c,0xb3ec6e35e53e80af,0x20b1cfe23bbe8dbd,0x12e5111e219fe12e,0xf06fe12e781cfe21,0x40f112e78be1721d,0xb0e2b6e51158f0e1,0xeb7e42e5444e51e6,0x103fe23e0bce7bde,0xb9b1164f7ce13b71,0x3b0e8d1e79beeeb9,0x25e5c06fe53e83e1,0xe5ccf2e51e30e6b2,0x3302fe5c061df5c7,0xe5222e5c13eeb322,0xefe24e7b5e52b2b0,0x161df4e750e7dcf1,0xf7111b0df8d8d6e1,0xe764f75c2e7081d,0x9e7821df4e7181df,0x3c0e19b4e750e79b,0xf08fe0b1bf2e0b3e,0xb3b0e66e3cbc961d,0xe3b5e602fe3c6bf0,0xf3b3b10f10fd1f0,0x10f10fd1fd1f10f1,0xb4e3b0bfe6d1fd1f,0xae0b2bf2e0b3e3c0,0xb3c0e66e3ca61df,0xd1f10f5e65e3c8bf,0xafe4c3b9e6d1f10f,0x41eab1e122fe0881,0x11afe03e8ae010fe,0xea0ebcae9c7e16af,0xfeab2ebc6e1ce9ca,0xab6e102fe06ebc09,0xbee16ea6e0be9c1e,0x4bf11ffe02eac6ea,0xfe006fe305fe09e1,0xea02fe01336c6c25,0xdfe00afe5b06fe1b,0xefe10afe6b00fe10,0x9e1b37f1b33ae6b1,0xd2f13e007fe1baaf,0xab731df1ab0e5b0e,0xe02b2babab2b2bab,0x6b0e311ed2fbe1b9,0x336b6b335b5b336b,0x1b34e5b2ed2f1e6b,0xe0ae1bcaf9e1b27f,0xbc1df0ed2f491df3,0x2f0e1b7e04a1dfab,0xe5b6b36b33b9f1ed,0xf118fe03e821fe20,0x811fe012fe45e15b,0xe27e1cbf108fe03e,0x16fe014fe23a1df5,0xb3bf2e0b5e17cf1,0xdf3b79c9c75e6de,0xb3b3bde63bd3f33,0x79c71e0b8bf6bf0b,0x5fe1be01afe2b3b,0x1271df1be802fe2b,0x5fe1ae32e195f2e,0xdfe15e001fe13e0,0x6b23fe011fe6b1e8,0xe010feac1e06e17e,0x6fe1b9e15af12cf,0xbbe91df0e85af3e8,0xe59b9e80e1b7e0bb,0x3b0bfe806fe1b30f,0xb9e89e1b18fe534e,0xe20e15d5d31efe23,0xbb0e2bb6e1b4b1ff,0x7c6e65e1b70ebbab,0xe73e1b2ebbee1b3e,0xe1b1ebb0e6631df3,0xb1e20e6b1ebbbe6b,0xebb1b0ebb771ea,0xe29e99cf6bb4e60e,0xbb0e658f7e00ebb5,0x2bbbbe60ebb7e02e,0x8fe0a2b2b1e61f5e,0x107fe4be022fe2b0,0xf7e124fe47e30f5e,0xe400fe607fe41e30,0xe4ee707fe4de620f,0xe1be5bae2bbe721f,0x2bde1bbbb11bbbb6,0xfe2b10ebb7e116fe,0x12b2b112b2b3e104,0x1df7e115fe2b02fe,0x2b3e109fe2b0e173,0x4fe2bde12b2b112b,0xbe5bae410ebb7e11,0xfe4bbbb11bbbb6e1,0xdf8e310ebb7e128,0xce009fe4b03fe03c,0xe7b3c0dfee30bfe1,0x102fe7b17fe17e3e,0x1e195f2b1e11e3ae,0x37e2b271df113e7b,0x12b1e1dbdb5e2b2e,0x3e10e3ae2b5e348f,0xe7d95f1d1d1e6c33,0xe3bee12e33b7efc1,0xb2e33b1e3ae11e34,0xafe4b03fe35e7b1,0xebb1e307fe4b5e7b,0xbb10ebb2efb1b1b1,0xe61e30edb0ebb70e,0xe733dbdb304fefbe,0x3edb1ebb6e30ebb5,0x10e2b0ebbde7b8e6,0x16e6b14fe7bee61e,0xe4b0dfe08e3ce61e,0x14fe00bf]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8_2 : List (List Nat) := [[0xff22ff22,w2,w3,w0,w1,w4,w5],[0xff30ff30,w2,w3,w0,w1,w4,w5],[0xff44ff44,w2,w3,w0,w1,w4,w5],[0xff50ff50,w2,w3,w0,w1,w4,w5],[w87,w2,w3,w0,w1,w4,w5],[w87,w2,w3,w0,w21,w4,w5],[0xffc0ffc0,w2,w3,w0,w1,w4,w5],[0xffff3030,w2,w3,w0,w1,w4,w5],[0xffff4444,w2,w3,w0,w1,w4,w5],[0xffff5050,w2,w3,w0,w1,w4,w5],[0xffffc0c0,w2,w3,w0,w1,w4,w5],[0xffffffcc,w2,w3,w0,w1,w4,w5],[w125,w40,w2,w0,w1,w4,w5],[0xaaaaff00ffaa,w2,w3,w0,w1,w4,w5],[0xcccc0000fcfc,w2,w3,w0,w1,w4,w5],[0xcccc0000ffcc,w2,w3,w0,w1,w4,w5],[0xccccff00ffcc,w2,w3,w0,w1,w4,w5],[0xccfc0000ccfc,w2,w3,w0,w1,w4,w5],[w252,w2,w3,w0,w1,w4,w5],[w252,w2,w18,w0,w1,w4,w5],[0xddcc0000ddcc,w2,w3,w0,w1,w4,w5],[0xfccc0000fccc,w2,w3,w0,w1,w4,w5],[w88,w2,w3,w0,w1,w6,w26],[0xdc00dc00dc00dc,w2,w18,w0,w1,w4,w5],[0xf000f0ccfcccfc,w2,w3,w0,w1,w4,w5],[w216,w2,w3,w1,w4,w7,w5],[0xf0ccfc00f0ccfc,w2,w3,w0,w1,w4,w5],[0xfff0ccc0fff0ccc,w2,w3,w0,w1,w4,w5],[w131,w2,w3,w0,w1,w4,w5],[w131,w2,w3,w0,w1,w4,w5,w6],[w131,w2,w3,w0,w1,w4,w6],[0x22222222ff22ff22,w2,w3,w0,w1,w4,w5],[0x2300230023002300,w2,w18,w0,w1,w4,w5],[w14,w2,0xbb88bb88bb88bb88,w0,w1,w4,w5],[0x3300330033303330,w2,w3,w0,w1,w4,w5],[0x3300333033003330,w2,w3,w0,w1,w4,w5],[0x3310331033103310,w2,w3,w0,w1,w4,w5],[w40,w2,w0,w1,w4,w253,w5],[w40,w2,w0,w1,w4,w5,w254],[w217,w2,w3,w0,w1,w4,w5],[w218,w2,w3,w0,w1,w4,w5],[w175,w2,w3,w0,w1,w4,w5,w6],[w175,w2,w3,w0,w1,w4,w6],[w132,w2,w3,w0,w1,w4,w5],[w132,w2,w3,w0,w1,w4,w5,w6],[w132,w2,w3,w0,w1,w4,w6],[w192,w2,w3,w0,w1,w4,w5],[w192,w2,w3,w0,w1,w4,w5,w6],[w192,w2,w3,w0,w1,w4,w6],[w128,w2,w3,w0,w1,w4,w5],[w128,w2,w3,w0,w1,w4,w5,w6],[w128,w2,w3,w0,w1,w4,w6],[0x44444444ff44ff44,w2,w3,w0,w1,w4,w5],[w107,w2,w3,w1,w4,w5,w6],[w107,w2,w3,w1,w4,w6],[0x50505050ff50ff50,w2,w3,w0,w1,w4,w5],[w74,w3,w0,w1,w4,w7,w5],[w74,w3,w0,w1,w4,w5,w22],[w74,w3,w0,w1,w4,w5,w6],[w74,w3,w0,w1,w4,w5,w26],[w74,w3,w0,w1,w4,w6],[w74,w3,w0,w1,w4,w6,w26],[w193,w2,w3,w0,w1,w4,w5],[w193,w2,w3,w0,w1,w4,w5,w6],[w193,w2,w3,w0,w1,w4,w6],[0x7350735073507350,w2,w3,w0,w1,w4,w5],[w42,w2,w3,w0,w1,w4,w5],[w42,w2,w3,w0,w1,w4,w5,w6],[w42,w2,w3,w0,w1,w4,w6],[w69,w2,w3,w0,w1,w4,w5],[w255,w3,w0,w1,w4,w5,w6],[w255,w3,w0,w1,w4,w6],[w108,w3,w0,w1,w4,w5,w6],[w108,w3,w0,w1,w4,w5,w26],[w108,w3,w0,w1,w4,w6],[w108,w3,w0,w1,w4,w6,w26],[w2,0xaaff88ccaaff88cc,w3,w0,w1,w4,w5],[w2,w194,w3,w0,w1,w4,w5],[w2,w194,w3,w0,w1,w4,w5,w6],[w2,w194,w3,w0,w1,w4,w6],[w2,0xaf8caf8caf8caf8c,w3,w0,w1,w4,w5],[w2,w220,w3,w0,w1,w4,w5],[w2,w43,w3,w0,w1,w4,w5],[w2,w43,w3,w0,w1,w4,w5,w6],[w2,w43,w3,w0,w1,w4,w6],[w2,w129,w3,w0,w1,w4,w5],[w2,w129,w3,w0,w1,w4,w5,w6],[w2,w129,w3,w0,w1,w4,w6],[w2,0xc0c0c0c0ffc0ffc0,w3,w0,w1,w4,w5],[w2,w3,w178,w0,w1,w4,w5,w6],[w2,w3,w178,w0,w1,w4,w6],[w2,w3,w136,w0,w1,w4,w5],[w2,w3,w136,w0,w1,w4,w5,w6],[w2,w3,w136,w0,w1,w4,w6],[w2,w3,0xccccccccffffffcc,w0,w1,w4,w5],[w2,w3,0xccffcceeccffccee,w0,w1,w4,w5],[w2,w3,w195,w0,w1,w4,w5],[w2,w3,w195,w0,w1,w4,w5,w6],[w2,w3,w195,w0,w1,w4,w6],[w2,w3,w196,w0,w1,w4,w5],[w2,w3,w196,w0,w1,w4,w5,w6],[w2,w3,w196,w0,w1,w4,w6],[w2,w3,w169,w0,w1,w4,w5,w6],[w2,w3,w169,w0,w1,w4,w6],[w2,w3,w61,w0,w1,w4,w5],[w2,w3,w61,w0,w1,w4,w5,w6],[w2,w3,w61,w0,w1,w4,w6],[w2,w3,w179,w0,w1,w4,w5,w6],[w2,w3,w179,w0,w1,w4,w6],[w2,w3,0xefccefccefccefcc,w0,w1,w4,w5],[w2,w3,w221,w0,w1,w4,w5],[w2,w3,0xf000fcccf000fccc,w0,w1,w4,w5],[w2,w3,w170,w1,w4,w5,w6],[w2,w3,w170,w1,w4,w6],[w2,w3,w123,w1,w4,w5,w6],[w2,w3,w123,w1,w4,w6],[w2,w3,w0,w134,w1,w4,w5,w6],[w2,w3,w0,w134,w1,w4,w6],[w2,w3,w0,w1,w222,w4,w5],[w2,w3,w0,w1,w135,w4,w5],[w2,w3,w0,w1,w135,w4,w5,w6],[w2,w3,w0,w1,w135,w4,w6],[w2,w3,w0,w1,w137,w4,w5],[w2,w3,w0,w1,w137,w4,w5,w6],[w2,w3,w0,w1,w137,w4,w6],[w2,w3,w0,w1,w197,w4,w5],[w2,w3,w0,w1,w197,w4,w5,w6],[w2,w3,w0,w1,w197,w4,w6],[w2,w3,w0,w1,w81,w4,w5],[w2,w3,w0,w1,w65,w4,w5],[w2,w3,w0,w1,w65,w4,w5,w6],[w2,w3,w0,w1,w65,w4,w6],[w2,w3,w0,w1,0xffcccfccffcccfcc,w4,w5],[w2,w3,w0,w1,0xffcceeccffcceecc,w4,w5],[w2,w3,w0,w1,0xffccffcccfcccfcc,w4,w5],[w2,w3,w0,w1,w91,w4,w5],[w2,w3,w0,w1,w91,w4,w5,w6],[w2,w3,w0,w1,w91,w4,w6],[w2,w3,w0,w1,w90,w4,w5],[w2,w3,w0,w1,w90,w4,w5,w6],[w2,w3,w0,w1,w90,w4,w6],[w2,w3,w0,w1,w4,w127,w26],[w2,w3,w0,w1,w4,w214,w5],[w2,w3,w0,w1,w4,w253,w5],[w2,w3,w0,w1,w4,0xffff3333ffff2222,w5],[w2,w3,w0,w1,w4,0xffff3333ffff3300,w5],[w2,w3,w0,w1,w4,w67,w5,w109],[w2,w3,w0,w1,w4,w147,w5,w130],[w2,w3,w0,w1,w4,0xffffcccc00ff00cc,w5],[w2,w3,w0,w1,w4,w5,0xffffffff00ff00aa],[w2,w3,w0,w1,w4,w5,0xffffffff00ff00cc],[w2,w3,w0,w1,w4,w5,w254],[w2,w3,w0,w1,w4,w5,0xffffffff33332222],[w2,w3,w0,w1,w4,w5,0xffffffff33333300],[w2,w3,w0,w1,w4,w6,w229],[w2,w3,w0,w1,w4,w6,w230],[w2,w3,w0,w1,w4,w6,w176],[w2,w3,w0,w1,w4,w6,w171],[w2,w3,w0,w1,w4,w6,w215],[w2,w3,w0,w1,w4,w6,w231],[w2,w3,w0,w1,w4,w6,w172],[w2,w3,w0,w1,w4,w6,w109],[w2,w3,w0,w1,w4,w6,w232],[w2,w3,w0,w1,w4,w6,w173],[w2,w3,w0,w1,w4,w6,w233],[w2,w3,w0,w1,w4,w6,w130],[w2,w3,w0,w1,w4,w6,w234],[w2,w3,w0,w1,w4,w6,w177],[w2,w3,w0,w1,w174,w7,w6],[w2,0xdc00dc00dc00dc00,w18,w0,w1,w4,w5],[w2,w18,w0,w1,0xffdcffdcffdcffdc,w4,w5],[w2,w18,w0,w1,w4,w104,w5],[w2,w18,w0,w1,w4,w5,w228],[w99,w3,w0,w1,w4,w5,w6],[w99,w3,w0,w1,w4,w6],[0xaaaaaaaabbaabbaa,w3,w0,w1,w4,w5,w22],[w3,w0,w1,w121,w4,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 253) (nx := stop_x_7) (decHints stop_P 3304 [0xefc2e7d8b8b1ea0f,0x6fe102fe7d5e609f,0xb00fe607fe2b1e61,0x5e3b0b08fe31efe2,0x35e3b0bfe4b08fe3,0xbfe4b10fe00b14fe,0x7d8b8b1ebb12fe00,0xebb8b0ebb5e70f2e,0x2fe7d8e68e3b5b0,0xe34f1e3b5e6de70f,0xa1df0e7d5e62ebb2,0xdf5e3b3e7dbcbc5,0x20df1ee5fc20dfc2,0xe3b8e60e3bc20dfc,0x3b9e7d931df2e7d3,0x1e3b5e61e3b4e66e,0xe3de7b7e63b3b2e6,0xe90afe313fe7b08f,0x2be323fe2bce309f,0xfe23e9c05fe301fe,0xbce309fe900fe315,0xe309fe99e322fe91,0x7fe408fe313fe7bc,0xe9de620fe400fe60,0xe01cfe27e18e004f,0x228e81e7b31df1c,0x8fe3eefb09fe31e,0xe007fe908fe31efb,0x914fe00efe94e2d8,0x4fe94e96f8e007fe,0xfe7bde007fe97e82,0xbae707fe908fe019,0x10fe011fedb77aba,0x3fe2b07fe08bae2b,0x4fe2b16fe000fe90,0xfe905fe2b6e00,0xe2b6e209fe2b15fe,0x7fe97e21afe901f,0x1cfe9bb0eab18e0,0xe7b0ed0f3ebb1efe,0xabbe3b251dfab08f,0x6c3b3b0bfe036f1e,0xe107fe08b2e6ca0e,0xe413fe000fe2b05f,0xbe723fe400fe707f,0x651df114fe728fe4,0xe4c00fe707fe99e1,0xfe707fe412fe013f,0x41e344be725fe400,0xe85e5b7eb1e178c4,0x5e84e45ecb6e409f,0x2330b00fe800fe5b,0xf5b05fe82ee0f112,0x113ebeb8c8ce0fe0,0xebeb8c8ce0fe0f5b,0x1e5bceeb4e5babab,0xb1eab78c991e3993,0xcb6e901fe85e1c7e,0xa51df6e033ebeb5e,0x1e1c8e0ebeb8c0e8,0x4fe2b8b2e2b5bbe8,0x1fe2b03fe100fe00,0xfe0a336e3d13fe00,0x9c0e3dae9c4e4b07,0xecdce9c11fe003fe,0x1dde74edc0bfe1db,0xe4bde304fe43e79e,0xde304fe410fe013f,0x4fe910fe013fe4b,0xe210fe015fe4bde3,0xe739fe2b15fe02df,0xe2dee304fe4110df,0x1c51df14e326fe94,0x901fe1de304fe91e,0x1e3d51df14e318fe,0xe53ebb5e7b3e18e4,0xebb2e54eab4e107f,0x4fe932e105fe02,0xe00efe53e7b0e55e,0x6fe0555eab061dfb,0x11fe4de004fe410,0x4e68e41e706fe19e,0xe11e72ebb2eab0e1,0x2e74eab1ee22ebb0,0xfe972e105fe02ebb,0xebb2eab9b779e604,0x75eab161df14fe20,0x31e2b33de51de07e,0xb6e314fe507fe81e,0xeb1b1b35e51e8ee9,0xf01fe7b9e86e3b4e,0xe4cebeb8c8cc0fc0,0xc33de531e3baeeb0,0xfe5ae7bae81e31ee,0xae8dbdbebeb6e311,0xe31e7335e5bde53b,0x5b1bfe7b0e56e3b1,0xe50e3b52e3b2e3be,0x3be0fe0f7731e5b5,0x5b02fe7b7e20e57e,0xf8c8ce0fe0f3114e,0xe531e3b3e8ce0fe0,0xecc1e7cccc5e1cd,0x1c13fe5ae7b3e79f,0xccccc31df1e79fbe,0xe35b5b8c8ce0fe0f,0x98e3b00fe3ee90b7,0x5e510fe5b7e320fe,0x311e0b1ffe5461df,0xe21122112233220e,0x4fe1c34e5b2e0b1,0xe0b07fe5561df5e5,0x30e5b23233d31df1,0x5fe31e5b8e10b7e,0xe109fe0aedb05fe1,0xf128fe014fe41e3b,0x10dfe034fe49e14a,0x1abab13e012fe1b1,0xebb55ab1ebb7c7c1,0xe313311be1b8e02,0xe6b2ebb116b2ebb,0x5505fe435e7c1ebb,0x3e006fe1b1130fe0,0xbbbb50edc0df4af,0x1df1edc0df0e1b7e,0xe90e7c6bbbbb33e3,0xfe03ebbceab5505f,0x5251dfababbbbb18,0x6bee0b0afe6b01fe,0x5e507fe6b6e108fe,0xfe6b00fe5ae8de6b,0x8fe6bde532e9b04,0xe6b5e506fe6b8e0b,0x333d3d00fe29b08f,0xfe010fe4c08fe30b,0x10f10f5e3b5e0b1b,0xe738c10f10f1e13f,0xe3b17fe0b3ea1df1,0x3f7710f3e3b1e0b7,0x3e3b1e71e3b1e0b1,0x335c5cab1e3b5e0b,0xb3b02fe0b8e3b377,0x10f13f8e3bd61df0,0xdf8c8c10f13f8c8c,0x78c8c831df73bf31,0xb71e3b3e8c331df,0xe13f10f10f5e3c5e,0x1df1e738c10f10f1,0x3fe0b6e3b4e0b3fa,0x7e3ce61df0b8e3c0,0xf10f1e0b13f7710f,0x1df0e0b8c8c10f13,0x8c8c431df78c8c04,0xd8b8b95f0e7d3b3b,0x1e23f1d1d5e3b2e7,0xf3b1df776e3b1e1d,0xb3e77a1df6a1df8c,0xb8e7dfcfc2e7d7e3,0xf7333e3b0e23f3b3,0x31e4b6e34e3b471d,0x50e3b371df4e3b1e,0xb119b2ebb7e32efe,0x4e9b09fe80e4c2eb,0xbdbbbbb6e316fe53,0xb7ecb2efe59b8e8d,0xf2ebb10f10ffb2eb,0x2ebb0e011e0b9c0d,0xfb2e0b0e22ebb112,0x31fe01b07fe40b4e,0xfbbbb6ecb16fe511,0xb00141df1e0bcc0d,0x51b07fe90efb2bbb,0xfe25e7b1afe002fe,0x1e71bfe106fecb15,0xe24e807fecb19fe2,0xcb01fe204fecb06f,0x9b04fecb7e28e8ce,0xe005fecb19fe232e,0xfe6c9b00fecbde28,0x5fe10cfe01ebc10,0xbce112feac0efe0,0x110fe000fe101fe7,0x61df6e1b1e7571df,0x2b8e1b351df9e1bf,0xe5b5e1b2b2b1e12b,0x1b6e5b1e31e6b330,0xb5e05b0e1b4eab0e,0x133117e5b2e1b6e5,0xe5b1b0e5b3110e3,0x1df1b1b071df1e1b,0x4ee0fabab75e1b45,0xc7e5be0fe0f7735b,0xf80f5b1b6ecc0e1,0xe0f8c8ce0fe0f5b8,0x1b1e5b1b1b5b1e0f,0x1f0e5b0e1b2e1c1b,0xf8c8ce0fe0f351f5,0x1b31e5b3e8ce0fe0,0x551df9e1b171df6e,0xb7e0f1eab78c8e1b,0xc1e6bcccc0e1c5e1,0x1e1b6e5b3e77f0ec,0xc0e77f671df3e01c,0xb1e1cababe0fe0f8,0xf1c1c0e1b2e1c2e1,0xe0f0ecc241df1e77,0xffe95b5b8c8c3e0f,0x3b0b0b7e91e30e71,0x7fe93e3bde905fe,0xe96e70e1b8e3b377,0x8c378c8c3734b01f,0x30e71ffe971e3b3e,0xf11fe97e3b2e1b0e,0x3b3b8c8c3733341d,0x1dfe109fe312fe7b,0xb4eab1e103fe41e3,0xd2d9e0bbbb3e1bbb,0xe2b1eab3ebb72e12,0xc2fc2f2e18ec2f2,0xdf3e01bfe932e1be,0x2d04fe0bb5eab291,0xbaec2f1eec0b2eab,0x14fe419e0c2f1ea,0xbfe15eab01fe1ce,0xbb4eab2e1de41eab,0x1e819e0bbbb3e1bb,0xbb2e71eab0ebb3e7,0x14fe932e107fe00e,0xe0bb5eab391df6e0,0xbbbb1e73e8a4f04f,0xe1de028fe4108fe0,0x4fe326fe21eab0bf,0xdb29fe21e30bfe10,0x9bde802fe9b1e30e,0x1b1b09fe21e700fe,0xfc0f39e85e9b5eeb,0xeb0e4cebeb8c8cc0,0xedb29fe231e9bae,0xbeb3ee890f8e71e3,0x24fe29bae7dbdbe,0xcfe21e70bfe104fe,0xeab772e13b3bae00,0xe70e10e70eab0e70,0x24fe272e106fe00,0xbab0e73e640f04fe,0x70dfe2b107fe077a,0x5b7e30e1c3e5b337,0xf8c8ce0fe0f3114e,0xec31e5b3e8ce0fe0,0xf10fbe310f10f34e,0xb14feec8c8ce0fe0,0xee1c3e89f1ecc0e6,0xfcccc441df1e89f,0xfe2b5b5b8c8ce0fe,0x2ee2b2e0b0dfe504,0x2e09e2bee0b1e00e,0xbbe54e2b1e0b2e2b,0xb3377ce2b591df0,0xc8c020115e2b00fe,0xfe50b1e2b3e8c128,0xdf0b0efe5f91df02,0x2b1b2babab7e5691,0x6e0b1e01e21e01b,0xdf0e0b8c8cab2b6e,0x42b2b8c8c0200541,0xb5e52e1ae41b1b7e,0xb3e22e5ce02e50ea,0xfe932e103fe0ae7,0x1df6e002fe96e1b0,0xfe04e508fe06e579,0xe11dfe00ffe6c106,0x35e12ffe41eab0bf,0x1df10fe18a1df0e1,0xab1de02ffe90e1f7,0x5b2cfe50cfe0bb0e,0x2ebb0e31331106fe,0x3b1ebb0e72ebb117,0xc0df9e1c14fe535e,0xbbbbcccc641df1ee,0x32ebb6e26e40e5b7,0xb0e616e0332ebb22,0x2ebb77ab1ebb0e5,0x34e5b0bfe6be5b8e,0xf6e033bbbb5e26e9,0xc7e0bbbb70e6081d,0x1e40b1e45b9e60e1,0xe0971df8c01fe41b,0x6e74f7112e74f08f,0xbae932e1be03e2b,0xa71df0efe91b4e9,0x9e01eec0e74f17fe,0x15fedb82e12ffe21,0xedb1e1581df174e1,0x3eab7714edb5b11f,0xbae614fedb04fe4c,0x70e1e0fe0f75baed,0xe0fe0f8c8ce0fe0f,0x5bde66e5b0efedb1,0xb4edb1c11fedb32e,0x70e6681df1eab77a,0x1efedbababe0fe0f,0xafe01cfe58e5b1e6,0x3b14fe011ee5ae62,0xf61dfe572e1de66e,0x8e3b1e623fe0891d,0xe0b20fe3ae519fe3,0xefb0bfe4bae5ce3a,0xe51afe32e4bde0b5,0xe28efb1e0b19fe3c,0x1be201feacb51df4,0x72eac8e7be66e74e,0xe7bb09fe77eac5b,0xe7881df781df7711,0x3e77e1b6606fe1b1,0x2b2e718c7716c1df,0xe1b19fe604fe1b0e,0x1df17174e1b8c8c2,0x8c8c7a81df8c8cc8,0xe68e1b8c8c7981df,0xb32e7cde64e7c00f,0xdf3e77e1b6606fe1,0x1df77ab8c77ab7c1,0x1b8c7b81df70e6d8,0xe6b8e7c09fe604fe,0x21eab6e129fe019f,0x1e0b6e114fe02efe,0xab6e127fe017fe6b,0x6b226b6b2e26e41e,0x1eab77113e75e43e,0x3e10ec7fab112e61,0xabb8fb8f11b8fb8f,0xc0b30b17fe62e12e,0xc8c26b8c8c26b8c8,0xe8c991df61ebeb18,0x1babab718c8c7ab0,0x8f8c8cabb8f8c8c3,0xe61e80fee68c8c1b,0xb2e26e972ec7f01f,0xb6b26b23e6b226b6,0x1eab77abab774e06,0xb71e6a91df6e81df,0xbabb8fb8f5e07aba,0xabb8f2eabb8fb8fa,0xe60ec7f08fe68c8c,0x8fe1ce00ffe4c7f4,0x19e41eab6e15eab1,0x8c3eab9b9b0eab4e,0xe25f880ffe0b71df,0x6612e71eab3b0e10,0xe932e10eab3e71e1,0xf2eabb91df9e00ff,0xabab1e81bfe0c71d,0xe10e70eab60eab3b,0xfe43e3bae733fe90,0x69cf160e102fe638,0x2b22fe01b28fe2ce,0x2e2b03fe03ffe92e,0xe32e9b17fe031fe2,0xe35e5b1b1b10fe0c,0x58eeb0ffe932e5b0,0xdfe232e3b0e35e3b,0x30efe0bae112fe02,0x22fe3992e33e2bae,0x132e10b13e4de077,0xb28fe2b113dfe01b,0xafe2b11ae714fe11,0x838fe4ce0b00fe13,0xe0b1e305fe0b11fe,0x5efb18fe3de58e34,0xe3b34fe01b00cfe5,0xb0e6f81df16fedb5,0xfedb8e02ebb72eb,0xebb6e028fe55e5b1,0x41df1e0b1b2ebb31,0xc7efb72ebb33eeb7,0xb0b1ebb6ecb1c6ee,0xc4ebb13feec332eb,0xb841df1ed5fbb6e1,0xe27e5b6b2ebb33ee,0x1b2e71c732ebb2ef,0x5fe55e9b04fe71b7,0xefe92e1b5e90e1b0,0x72ebb33eeb941df1,0x1df3e010fe1b7e3b,0x2ebb72ebb0eb4f09,0x41df1eb4f9e1b8e0,0x5b72ebb32ebb0e3a,0xe9b10fecb2efe27e,0xb6e0bbbbb05fe0b5,0xfc0f7710f0afe3cb,0xc2ebb32ebb0e0bc0,0xb33eebb41df1e0b5,0xe6b26fe57e3b72eb,0xfe1c26fe55e9b18f,0x3eebc41df1e55f04,0x326fe57e3b72ebb3,0x8dbdb2ebb31ebb6e,0xdb0df3e95e3b03fe,0xbb0b1ebb6ecb1c0e,0xb0e8191df6e0332e,0xc4ebb8e02ebb72eb,0xe25e5b04fe8bb6e1,0x51df7e70b72e51df,0x2e7115c4e7e51dff,0xb0df8d8d1775b1ec,0x2e40f06fe72b0df2,0xe2ba0e38b2e33e3b,0x5b2e38b3e19e300f,0xcae9c1e31cfe1be3,0xe002febca3e6c0eb,0xe102fe0debc5b09f,0x9c9c6e0be9c1eab6,0x491df12cfe0deaca,0x61fa4e2b02fe09e1,0xe1b11aeab26fe19e,0xbb0e9b0e813e812f,0x1b8e02ebb2b2b01e,0xfe1b34e9b0bfe8be,0x1df0e8d91df3e806,0x9e80e1b7e0bbbbc9,0xf7e10dfe034fe49b,0xe210fe015fe23a1d,0x9e10a1df1e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
theorem stop_n_8 : 617 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9_0 : List (List Nat) := [[w10,w2,w3,w0,w1,w4,w32],[w8,w2,w3,w0,w1,w12,w5],[w14,w2,w3,w0,w1,w13,w4,w5],[w14,w2,w0,w1,w13,w4,w5],[w33,w2,w3,w0,w1,w4,w5],[w256,w2,w3,w0,w1,w4,w5],[w70,w2,w3,w0,w1,w4,w5],[w2,w3,w0,w1,w4,w44,w5],[w2,w3,w0,w1,w4,w5,w257],[w2,w3,w0,w1,w4,w5,w26],[w2,w3,w0,w1,w4,w5,w52],[w83,w8,w2,w3,w0,w1,w4,w5],[w83,w2,w3,w0,w1,w4,w12,w5],[w83,w2,w3,w0,w1,w4,w6],[w49,w30,w2,w3,w0,w1,w4,w5],[w49,w8,w2,w3,w0,w1,w4,w5],[w49,w38,w2,w3,w0,w1,w4,w5],[w49,w2,w3,w39,w0,w1,w4,w5],[w49,w2,w3,w0,w1,w4,w12,w5],[w49,w2,w3,w0,w1,w4,w6],[w46,w45,w2,w3,w0,w1,w4,w5],[w46,w8,w2,w3,w0,w1,w4,w5],[w46,w47,w2,w3,w0,w1,w4,w5],[w46,w14,w2,w3,w0,w1,w4,w5],[w46,w2,w78,w3,w0,w1,w4,w5],[w46,w2,w3,w0,w1,w13,w4,w5],[w46,w2,w3,w0,w1,w4,w7,w5],[w46,w2,w3,w0,w1,w4,w12,w5],[w46,w2,w3,w0,w1,w4,w6],[w10,w148,w2,w3,w0,w1,w4,w5],[w10,w45,w2,w3,w0,w1,w4,w5],[w10,w30,w2,w3,w0,w1,w4,w5],[w10,w28,w2,w3,w0,w1,w4,w5],[w10,w47,w2,w3,w0,w1,w4,w5],[w10,w38,w2,w3,w0,w1,w4,w5],[w10,w20,w2,w3,w0,w1,w4,w5],[w10,w37,w2,w3,w0,w1,w4,w5],[w10,w57,w2,w3,w0,w1,w4,w5],[w10,w23,w2,w3,w0,w1,w4,w5],[w10,w9,w2,w3,w0,w1,w4,w5],[w10,w58,w2,w3,w0,w1,w4,w5],[w10,w2,w59,w3,w0,w1,w4,w5],[w10,w2,w3,w53,w0,w1,w4,w5],[w10,w2,w3,w0,w1,w11,w4,w5],[w10,w2,w3,w0,w1,w13,w4,w5],[w10,w2,w3,w0,w1,w4,w68,w5],[w10,w2,w3,w0,w1,w4,w7,w5],[w10,w2,w3,w0,w1,w4,w6],[w148,w2,w3,w0,w1,w4,w5,w32],[w148,w3,w0,w1,w11,w4,w5],[w45,w38,w2,w3,w0,w1,w4,w5],[w45,w2,w3,w39,w0,w1,w4,w5],[w45,w2,w3,w0,w1,w4,w5,w32],[w45,w2,w0,w1,w13,w4,w5],[w30,w47,w2,w3,w0,w1,w4,w5],[w30,w14,w2,w3,w0,w1,w4,w5],[w30,w2,w78,w3,w0,w1,w4,w5],[w30,w2,w3,w0,w1,w13,w4,w5],[w30,w2,w3,w0,w1,w4,w5,w22],[w30,w2,w3,w0,w1,w4,w5,w32],[w8,w20,w2,w3,w0,w1,w4,w5],[w8,w37,w2,w3,w0,w1,w4,w5],[w8,w57,w2,w3,w0,w1,w4,w5],[w8,w23,w2,w3,w0,w1,w4,w5],[w8,w9,w2,w3,w0,w1,w4,w5],[w8,w58,w2,w3,w0,w1,w4,w5],[w8,w2,w59,w3,w0,w1,w4,w5],[w8,w2,w3,w53,w0,w1,w4,w5],[w8,w2,w3,w0,w1,w4,w5,w51],[w8,w2,w3,w0,w1,w4,w5,w22],[w8,w2,w3,w0,w1,w5,w6],[w8,w2,w3,w0,w1,w6],[w15,w28,w2,w3,w0,w1,w4],[w15,w47,w2,w3,w0,w1,w4],[w15,w38,w2,w3,w0,w1,w4],[w15,w20,w2,w3,w0,w1,w4],[w15,w37,w2,w3,w0,w1,w4],[w15,w14,w2,w3,w0,w1,w4],[w15,w57,w2,w3,w0,w1,w4],[w15,w23,w2,w3,w0,w1,w4],[w15,w41,w2,w3,w0,w1,w4],[w15,w9,w2,w3,w0,w1,w4],[w15,w58,w2,w3,w0,w1,w4],[w15,w85,w2,w3,w0,w1,w4],[w15,w2,w59,w3,w0,w1,w4],[w15,w2,w78,w3,w0,w1,w4],[w15,w2,w3,w53,w0,w1,w4],[w15,w2,w3,w39,w0,w1,w4],[w15,w2,w3,w0,w1,w11,w4],[w15,w2,w3,w0,w1,w13,w4],[w28,w23,w3,w0,w1,w4,w5],[w28,w41,w3,w0,w1,w4,w5],[w28,w2,w3,w0,w1,w4,w5,w6],[w28,w2,w3,w0,w1,w4,w6],[w28,w3,w0,w1,w4,w68,w5],[w47,w14,w2,w0,w1,w4,w5],[w47,w2,w3,w39,w0,w1,w4,w5],[w47,w2,w3,w0,w1,w4,w5,w6],[w47,w2,w3,w0,w1,w4,w6],[w47,w2,w0,w1,w4,w7,w5],[w38,w14,w2,w3,w0,w1,w4,w5],[w38,w2,w78,w3,w0,w1,w4,w5],[w38,w2,w3,w0,w1,w4,w7,w5],[w38,w2,w3,w0,w1,w4,w5,w22],[w38,w2,w3,w0,w1,w4,w5,w6],[w38,w2,w3,w0,w1,w4,w6],[w20,w14,w2,w0,w1,w4,w5],[w20,w2,w3,w0,w1,w4,w12,w5],[w20,w2,w3,w0,w1,w4,w5,w32],[w20,w2,w3,w0,w1,w4,w5,w6],[w20,w2,w3,w0,w1,w4,w6],[w20,w2,w0,w1,w4,w7,w5],[w20,w3,w0,w1,w11,w4,w5],[w37,w14,w2,w3,w0,w1,w4,w5],[w37,w2,w3,w0,w1,w13,w4,w5],[w37,w2,w3,w0,w1,w4,w7,w5],[w37,w2,w3,w0,w1,w4,w12,w5],[w37,w2,w3,w0,w1,w4,w5,w22],[w37,w2,w3,w0,w1,w4,w5,w32],[w37,w2,w3,w0,w1,w4,w5,w6],[w37,w2,w3,w0,w1,w4,w6],[w14,w23,w2,w3,w0,w1,w4,w5],[w14,w41,w2,w3,w0,w4,w5],[w14,w9,w2,w0,w1,w4,w5],[w14,w2,w3,w0,w1,w11,w4,w5],[w14,w2,w3,w0,w1,w4,w68,w5],[w14,w2,w3,w0,w1,w4,w7,w5],[w14,w2,w3,w0,w1,w4,w5],[w14,w2,w3,w0,w1,w4,w5,w51],[w14,w2,w3,w0,w1,w4,w5,w22],[w14,w2,w3,w0,w1,w4,w5,w6],[w14,w2,w3,w0,w1,w4,w6],[w14,w2,w3,w0,w11,w4,w5],[w57,w2,w3,w0,w1,w4,w12,w5],[w57,w2,w3,w0,w1,w4,w5,w32],[w57,w2,w3,w0,w1,w4,w5,w6],[w57,w2,w3,w0,w1,w4,w6],[w23,w9,w3,w0,w1,w4,w5],[w23,w2,w3,w0,w1,w13,w4,w5],[w23,w2,w3,w0,w1,w4,w7,w5],[w23,w2,w3,w0,w1,w4,w12,w5],[w23,w2,w3,w0,w1,w4,w5,w22],[w23,w2,w3,w0,w1,w4,w5,w32],[w23,w2,w3,w0,w1,w4,w5,w6],[w23,w2,w3,w0,w1,w4,w6],[w41,w2,w3,w0,w1,w13,w4,w5],[w41,w2,w3,w0,w1,w4,w7,w5],[w41,w2,w3,w0,w1,w4,w5,w22],[w41,w2,w3,w0,w1,w4,w5,w6],[w41,w2,w3,w0,w1,w4,w6],[w41,w2,w3,w0,w13,w4,w5],[w9,w2,w3,w0,w1,w4,w12,w5],[w9,w2,w3,w0,w1,w4,w5,w32],[w9,w2,w3,w0,w1,w4,w5,w6],[w9,w2,w3,w0,w1,w4,w6],[w9,w2,w0,w1,w4,w7,w5],[w58,w2,w3,w0,w1,w4,w12,w5],[w58,w2,w3,w0,w1,w4,w5,w32],[w58,w2,w3,w0,w1,w4,w5,w6],[w58,w2,w3,w0,w1,w4,w6],[w85,w2,w3,w0,w1,w4,w5,w6],[w85,w2,w3,w0,w1,w4,w6],[w85,w3,w0,w1,w11,w4,w5],[w2,w59,w3,w0,w1,w4,w12,w5],[w2,w59,w3,w0,w1,w4,w5,w32],[w2,w59,w3,w0,w1,w4,w5,w6],[w2,w59,w3,w0,w1,w4,w6],[w2,w78,w3,w0,w1,w4,w5,w6],[w2,w78,w3,w0,w1,w4,w6],[w2,w78,w0,w1,w13,w4,w5],[w2,w3,w53,w0,w1,w4,w12,w5],[w2,w3,w53,w0,w1,w4,w5,w32],[w2,w3,w53,w0,w1,w4,w5,w6],[w2,w3,w53,w0,w1,w4,w6],[w2,w3,w39,w0,w1,w13,w4,w5],[w2,w3,w39,w0,w1,w4,w7,w5],[w2,w3,w39,w0,w1,w4,w5,w22],[w2,w3,w39,w0,w1,w4,w5,w6],[w2,w3,w39,w0,w1,w4,w6],[w2,w3,w0,w1,w11,w4,w7,w5],[w2,w3,w0,w1,w11,w4,w5,w22],[w2,w3,w0,w1,w11,w4,w5,w6],[w2,w3,w0,w1,w11,w4,w6],[w2,w3,w0,w1,w13,w4,w68,w5],[w2,w3,w0,w1,w13,w4,w7,w5],[w2,w3,w0,w1,w13,w4,w5],[w2,w3,w0,w1,w13,w4,w5,w51],[w2,w3,w0,w1,w13,w4,w5,w22],[w2,w3,w0,w1,w13,w4,w5,w6],[w2,w3,w0,w1,w13,w4,w6],[w2,w3,w0,w1,w4,w68,w5,w22],[w2,w3,w0,w1,w4,w68,w5,w32],[w2,w3,w0,w1,w4,w7,w5,w51],[w2,w3,w0,w1,w4,w7,w5,w22],[w2,w3,w0,w1,w4,w7,w5,w32],[w2,w3,w0,w1,w4,w12,w5,w51],[w2,w3,w0,w1,w4,w12,w5,w22],[w2,w3,w0,w1,w4,w51,w6],[w2,w3,w0,w1,w4,w22,w6],[w2,w3,w0,w1,w4,w32,w6],[w2,w3,w0,w1,w7,w5,w6],[w2,w3,w0,w1,w7,w6],[w2,w3,w0,w11,w13,w4,w5],[w2,w0,w1,w13,w4,w7,w5],[w62,w2,w3,w0,w1,w4,w5,w6],[w62,w2,w3,w0,w1,w4,w6],[w48,w2,w3,w0,w1,w4,w5,w6],[w48,w2,w3,w0,w1,w4,w6],[w82,w2,w3,w0,w1,w4,w5,w6],[w82,w2,w3,w0,w1,w4,w6],[w33,w2,w3,w0,w1,w4,w5,w6],[w33,w2,w3,w0,w1,w4,w6],[0x30303030,w2,w3,w0,w1,w4,w5,w22],[w256,w2,w3,w0,w1,w4,w5,w22],[w10,w77,w2,w3,w0,w1,w4,w5],[w10,w77,w3,w0,w1,w4,w5],[w10,w2,w34,w3,w0,w1,w4,w5],[w10,w2,w249,w3,w0,w1,w4,w5],[w10,w2,w3,w56,w0,w1,w4,w5],[w10,w2,w3,0xf0f0f0f000f000f0,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 617) (nx := stop_x_8) (decHints stop_P 8503 [0x6b2e290f90f07fe8,0xe21e1a1dfe68e0de,0x36e18e01e4b9e6c2,0xfe4886e62e9b1e,0x6ea1ffe48eab3b3b,0x6e1ee73b0afe15e7,0xe63e37e8aaae81e7,0xb5eab6e4b5e6aa80,0x88b8b1e805fe62e9,0xb0e83e2df0e8aa1e,0xf65e85b0e81b0e83,0xe18e02e4bae31185,0x88b8b5e8ce9b1e36,0xe81b0e850f88aa1e,0xe44e36e49bae85b0,0xe8ae9b1e36e15e05,0x1b0e80e60b0e81b4,0x66f72e9b6e85b0e8,0xe17e85e4ae326f11,0xe856f9b8ae9b1e36,0xe41b2e60b5e26e41,0x65b1eab6e1886e75,0xe63b02fe62e11b2e,0x7b5e26e466392df0,0xe9b2e19e01b2e62e,0xe61b2e65b1e15e00,0x546f6e9650f08f,0x1b1a1d2df2e7b1e9,0xf9e08b3c2df1b455,0x6f71fa0fa0f51e40,0xb11b15b1e80f6e07,0x1816181e12e01b15,0x5f40f40f3b5ed0f6,0xb6b0e32f9ecb2e29,0xb0dfbb0df71b2e60,0xe63b70e32f6e76bb,0x60e32f6e6b3b2df2,0xfe68b61b2e60c65b,0x9b3e0b663e0b8807,0x29e4b05fecb8e22e,0xbde214fe4bbecb3e,0xe21e0bf6f4b00fec,0xe0b660e0b06fecbb,0xe29b0cfe0b0e3883,0xbb0e23b11fecb0ff,0xe0b1c0b0e1bbe522,0xc31df2e0b80e0b60,0x20f20f1e0b1b6e0b,0xfe5261df05fe0b,0x6f1e0b1bbbbb6ecb,0xefb2bbbb361df0bf,0xb3e2c30f30f3e2c0,0x4ef0f5e102fe45b5,0xffe40e2b4e107fe4,0x1ef0f7e12e2c7e11,0xe2883e52f663e52f,0x9e1be21e16e7be1b,0x1fe108fe201fe177,0x13e2c1e1e6f15e70,0x8bde4663e2c0a2df,0xe704fe400fe73e5b,0x41e7be14e722fe49,0x3e2c6f2df10e2cbe,0xc2c112c2c6e17e5b,0xe1761df1e130fe42,0xbe20e137f0ffe170,0xe03fee70e00e7db,0x4fe20e0883e03f66,0xe12b2e715e79b9b2,0xe511bb0e7104fe73,0x80e560e51c0e51bb,0x5ef0fd31dff0f1e5,0xf17fe53ef0fd0f55,0x1ef0fec7737f461d,0x1ef0fecbbbb561df,0x3b7bbbb661df7e6f,0x7b5b0eab2dabab5e,0x5fe2b00fe005fe,0x3b0bfe013fe2b6e,0xe9b60e16112e9bbe,0xfe09e4b08fe08e31,0x5e30bfe111fe4b04,0x12d112e3b1e127f1,0xb3b1df11ce7b5b0e,0xb04fe2b00fe6b6e3,0xe107fe013fe2b9e6,0xe32d332e9b1e6b8,0xe4ce304fe41e9b5b,0x10fe117fe49e304f,0xf2d72f72fae7b1e3,0xfeccce3b5b0e72,0xfe2b6d0e1d8b3e4b,0x1becc5b2e72f8b10,0x162dfae41ecc1ffe,0xe160e15bbe1a2e1,0x15fe47eab2d0e16,0xab6e15eabae116fe,0xd0e15bde004fe41e,0x19fe42d0e15b0e12,0xf12eab00fe114fe0,0x12f09fe08e39e147,0x30edb883e12f660e,0xfe30e9b0dfe01bfe,0xe1b0e1c1336b6b06,0xe1ca12df0e1c0b30,0x1e1c80e1c63e1c50,0xf4e93fe31df93f,0x6ecb1c0e00f3e96e,0xe93f47f6e033bbbb,0xe1c7e0bbbb861df0,0xbb3327f1e93f00f3,0x92df33e80e5b6bbb,0x3efb8b332efb3e85,0xefb03fe320e390e3,0xb4e8571dfce30e04,0x1efb09fe3defb1e4,0xb3e81e30efb04fe3,0x2b82e7b3e8892dfa,0x681df006e7b881df,0xee0ce7b03fe03e3b,0x80e3b13fe011fe7b,0x35b5b3e830f30f7e,0xef3fae16d2e38b2e,0xfae19e4b7e33e5b1,0x11fe4b2e34e8671d,0x31e7c1e30e111fe0,0xe39c0e33e7d8b2e,0x4e30e14efb03fe37,0x4bbe6271df2e3f3f,0x2e7ae4bce34e7d6e,0x150f0e11e30cfe4b,0xfe0be7b4b1df6b1e,0x13fe7bee0ce7b03,0x8b2e31e2d4e611fe,0xe09e4b0bfe06d2e3,0xe616fe00cfe4c04f,0x80e17a2df112e7d4,0xfe03e7d8b8b14e7d,0x8efb0afe03efb0b,0xe10afe002fe1ce,0x5b80e32c332e5b1e,0x3fae1a2e38b2e31e,0xe08e4b7e33e5b1ef,0xe317fe10efe4b05f,0x80e3cb2df332e3b1,0x3b0d2e38b2e31e3b,0x31e3b3e4b03fe35e,0xafe30e18e4b06fe,0xf332e5b1e30bfe4b,0xb2e31e5b80e3fb2d,0xf3f1e5b8e10d2e38,0x1a71df15e4bae32e,0x3771df5e3e61df2e,0xb2e1471df19e382e,0x109fe003fedb8e19,0xb382df2e70f1e3ee,0xd83ba0fa0fdc2df3,0x3e7d8b8bd61df4e7,0xdc20dfc20df5e70f,0x20dfc20df8b1d8b1,0xf1dcf1df3770e3bc,0x3f2e70f2e7d2e785,0xc61df1d1e70ff3ff,0x1e70f871df61e70f,0xe70f371df0e70f88,0xe7d2e70f1d6e3b60,0xf70f70f8e7dfcfc2,0x7f7cdcd3e70f0e23,0xecd1e4b6e34e70fa,0x7f0e3b0ea1f3b3b1,0xe38b332e5b0e3b1,0xe03e7d8b334e7d8b,0x39e109fe04e4b0bf,0xb8b6e30bfe4b0efe,0x3b80e30e2df338e7,0x3e310fe7b03fe39e,0xffe18e382e3971df,0x8ea0f0d2e38b6e31,0x3a0e38b0e38b0e38,0xfe33ea0f0e4b03fe,0xefe4b5e311fefc03,0x2df0e3a2e31b6e30,0xe38e6fbbe370e3b1,0x330e68e4b06fe311,0x1df312e3071df33b,0xe64e30dfe4b2e7b6,0x2df6b1e11e36e4b7,0xe63b04fe1aa1e107,0xe32e1fb110e67e18,0xe17e617fe004fe12,0x90e30b336e7c1e66,0x4e7c0e804fe320e3,0xb07fe301fe4b0b33,0x4b6e31afe4b12e33,0xa1e1172dfac1e14e,0xfe0a2e1262df2e1a,0xf13e8521df10e804,0x1fbee0a7f1e1c13d,0xf14e815fe0de132e,0xe187f12e05e1961d,0xb1e8272df1b1e89,0xe8c12df0e8402df,0xdf5e81c0e81b0e85,0x20f20f1e866e8f31,0xbbbf61dfae30017f,0x71df0e887f6e033b,0xdbdbbbbb7e0bbbb1,0xbbe20e9ba61df9e8,0xefb3e29b221e67e6,0xe6b2ffe29b224e68,0xea3303fe2fbfb00f,0x2e0d0e1b884e68b8,0x6ee8b1ea2e6cea9b,0x2c2a2df73e2c08fe,0x75b2eab8bde9663e,0x9e704fe977ababbe,0xffe22b2b0e7481df,0xfab0e2cbe908fe01,0xc02fe0883e2c7f2d,0x14fe92c2cabab2c2,0xdf0efe09e2c781df,0x9fe00e2b0eab581,0x3b9e70e10e72dbe2,0xe131fe29b774e68e,0x73b3b3e72b2e7ab2,0xa6aa1e8aea8803fe,0x61e3bab2cae00afe,0xe65b0e130f110bfe,0xe6b3e104fe08e6b1,0x7fe6bae103fe06,0xb0e330f332e819fe,0x3fe48e304fe41e85,0xfe4be35b331e24f0,0x72f888e1d16fe017,0xe2c5b0e72f30f72f,0xd0e1d8b7e4bdecca,0x72f8b3efc0afe1d6,0xecc12fe1becc5b2e,0x6e65b5e104fe401f,0xe019fe43eab30f11,0x4fe41eab6e12df,0x3b3e5b30f18e5b8e,0x4b1124fe024fe43b,0x3e6b9b111e6ae18e,0x8fe6b9b114e68e5b,0x67e101fe6b06fe11,0xb80e16112e0b11ae,0xdc0e13e0b8b224e0,0xe24e101fe026f2e1,0xe004fe27e106fe04,0x5b0e31e0b68f11cf,0x18e360e380e360e3,0x4b6e35b331ee4f7e,0xfe00efe4b05fe0ce,0x772e52f1e318f118,0xde3ee21e52f80e76,0x8e4b06fe31e77e4b,0xe704fe4b07fe33e2,0xe38b0e31e728f4b5,0x8b2e38b0e380e360,0x35ee4f5b8e10d2e3,0xf2e1991df19e4b6e,0xf2e382e365e3e81d,0xdb01fe13ef1f691d,0x15e37e109fe003fe,0xe76772e0b1e358f,0x766f774e52f9e0b8,0xe73b6e78b0e76d0e,0x2e52f0e0b1e785f0,0x81df1d1e0be4fe4f,0x1df8e0b82e762e7d,0xb2e52f0e4b0e0b59,0x2f52f8e0bfcfc2e0,0x72e4b07fe70e23f5,0x8b336e0b78f38fae,0xe0b8b334e0b8b0e3,0x109fe08e4b07fe03,0x7f4b0cfe00efe39e,0xe363352f52fce3e,0x111fe4bee39e52f8,0x318fe18e382e366e,0xd8b2e1d1e388f15e,0xea0f88ea0f0d2e1,0xe360ea0f8b0ea0f6,0xb04fe31efe24e4be,0xe4b48f4b5e307fe4,0x9bde6b336b6b8e31,0x4bfbfb3e9b1b1bae,0x12e371e4b2e210fe,0xbae398f4b13fe33e,0x7fe0a0e12b0e10b0,0x3b3b3e9b618e9b0,0xe14b4b2e10b2e1de,0xb11ae0d8f1de01df,0xb90fae9bd12df3e9,0x7e4b1138ffdfdbe9,0x9b9bf6f4b98f9b9b,0x4b4b641df4bf81df,0x9be6f1d8f9b9b5e1,0x3e1c41df1191df9b,0x19b9b27f1d4f9b9b,0x981dfbe9b4c4c14c,0xf8e12df6868680e6,0xf20f66d4fd4f8656,0x8f78ffd68690f820,0xd4fd4fe7f28f68f4,0x91df091df866858f,0x4f88fc81df741df7,0x291df866818fd4fd,0x8b81dfd41df891df,0x551dfd4f391df866,0x81df686491df8d4f,0xf6ead4e0b0afefba,0xaa1df5b1e0be2fe2,0xe63e0b69f8ead8e6,0xe60afe3b9e39ead4,0x8e65b0e3b4d8e7b1,0x8fe5b01fe608fe7b,0xdf0e60b30e4d1e60,0x46e62e5b3b0e67a1,0xfae65b1ee2f5e36e,0xe0b08fefb3e63ee2,0xe0b5b0b0e4d1ead3,0xf4eadbe0b80e0b60,0x9f3ead0e4d6ead59,0x1c08fe5b9e03e0b4,0xee2f7b7b0e4d0e5b,0x5e02f80e5b62e5b1,0x5b6e35b0ee2f3e2b,0x2fe2f7e0e2fe2f1e,0xe808fe9b1e33e5be,0x4d0e80e60b0e84d1,0x9f1129f78e85b0e8,0x1e82e14e819f4e34,0xead1b08fe3bee83b,0x5e20f80e3b65e4d6,0x5b9e35e7ae4d9ead,0xf8a1df4e4d1b0afe,0xb5a1df3b1e5bda1d,0xb5ef1f80e5b63e5,0x5b7e4d69fce4df8f,0x3ef1f2e4d1e5b6e0,0x1df1e4d0e80afe9b,0x4d6e87e4d3b0e89a,0x1fe8e8f3e12e8be,0x2f2e3b3e0b08fe3b,0xb3a1df5b1e0be2fe,0xdf81e0bca1df61e0,0xf2e0b2e3b7e0b4a1,0x3b0e4d3b3b5e0bf8,0x77470df3e0b29f3e,0x4e0b08fe5b5e0b4d,0xb0b4d4d1e5b4ead,0xfead9e4d9e0b4d4d,0xd4e0b08fe9b9e300,0xe0b8e85b30e4d5ea,0x508fe3b06fe06e87,0x80e3b61e5b0bfe7b,0xe36e3b3ee2f5e33f,0xdf7b7b1e80afe3b9,0xfe7bf91df0e7bea1,0xdf5b1e3be2fe2f09,0xf03fe83e3b8e80a1,0x4d4ddead1b08fe90,0x4dadad3e4d06fead,0x34e63f4d4dadad4d,0x4d882e4808fe5b9e,0xe85b0ee2f1e5b0b3,0x7e83e5b3b1ba1df8,0x8e80ee2f6e81ee2f,0xd59f1e4d1b0cfe7c,0x2e2b663e4d3e66e4,0x6a1df6adad19f1e6,0xe62a1df61a1df2e6,0x608fe50fbe69e4d6,0x2e67b7be8f1e66e4,0x60e83e63b3b5e94d,0x6d01fe64d2e65b7e,0xd8b0e0d2e8b1ea5e,0x3389e8b2b1dfa8e6,0xfea9b5e8b1b1df,0x8b8b1e6d2e8b2e6d,0xe9fa9f1e12e36d6d,0xe62f1df8b6669f13,0xa9b9e85e8b3ea03f,0xf00fce5be69e8bde,0x5e6522df5b1e0b00,0x3e0b20f2e0b942df,0xf90f3e0bb32dfbb,0xdf3e0bcbfbb3e0b9,0xba9f8e5503df603,0xba6fa6f7e0b4e63e,0x30cfe58bfa1df7e0,0x1b331b1b331b1b7e,0xefb09fe61e4c331b,0xc1e0b00f00fce534,0xba42df5e6622df1,0xb223df0e0b20f2e,0xe0be9f8e5703df0e,0xfe50b1df2e0b4e63,0xb8e6dbdb31b6e300,0xb04fea2e0b03fe6f,0xaa8b9e0bde600fe8,0x3fe86e69ea7e1df8,0x6b1e6ae9b6e3dea0,0xe104fe6b43f1e17e,0x7fe119fe008fe6b9,0x65b0e3b1bbe58e60,0x3e620f2e6b42df5e,0x90f90f3e6c32df3b,0x3df3e3b7cfbb3e3b,0x10e618fe5203df30,0xec7e6b02fe3bf9f6,0x2b2b113b3b6b6bec,0x74e3b0bfe62b2b11,0x2df5e61c0e61bbe5,0x323df0e620f2e6c4,0xe60cfe5403df0e6,0x6bec6e6b5e5d9f65,0xea86e69ea3b9e6ec,0x3b3bce61e1ae006f,0x2c1e11e6d9ff9f66,0x801fe49e303fe41e,0xe017fe4be34e24f8,0xb07fe024f8e1d16f,0xfeb0f6d0e1d8b7e4,0xecc5b2e72f8b8b0d,0x3fe406fecc11fe1b,0xf2df13e61cf1ce60,0xe84f10fe01efe4e,0xe7be65b1dfae15b1,0x9e003fe49e10af11,0x3b3b3e5b9cf18e5b,0xb0e61120fe028fe4,0xe6f12df0e60b30e1,0x6d42df3e62e5b3b0,0x6d32df5b3e620f2e,0x6bfbb3e690f90f3e,0x6e4ff2df003df3e6,0x32233223322336e2,0xe613e75b1e00f0e,0x1177abab77ab0e5b,0xde5b4e62e5b0e177,0xe1b0e634e5b0bfe6,0x50e6022df0e60b30,0xf2e6e42df3e62e1c,0x3df0e6423df0e620,0xe00f33235e26e910,0x7ab70e60af3e71c1,0x61e1c4e62e1cabab,0x6bea8ba4f0ea5b9e,0xe3d332ea0c1dfbea,0xf35c1df33dcdc330,0xa8af7afa6e4b3326,0x1e4b1e31e4b6e39e,0x6e249f4b3ebfb9f,0x883e0b660e0b06fe,0x29b0e0b532df0e0b,0xdf4e2dc01fe011fe,0x3b006c6c20fe01c1,0xb668efb06fecb6e2,0xdecb11fe29b9b3ef,0xfe12c1df4e1dc4e1,0xb0e1b6e511ae212,0xbe0b80e0b60e0b5b,0xf90f3e0be32dfbb,0xdf3e0b8bfbb3e0b9,0xe5dafae50f2df1f2,0xe5b9f3e50e1b07f,0xb1b7e002fe59af0b,0xb1babab1b1babab1,0xe011e0b1b1babab1,0x1e21122112200220,0xe1b6e50b4efb2e0b,0xb80e0b60e0b1c0b0,0xf2df0e0b523df8e0,0xe50e1bae5aafae52,0x5e5baf0b0e5ebf3,0x68f1e0b1bab1b6e,0xe0b66e0b0efb2020,0xcaf7e0b63f63f00f,0x7e01e0b3c1dfbe0b,0xdf1e22e18babab8b,0xedc2e126fabab4c1,0x11e0bbaf9af0e0b0,0xb0d0d84e0d6e8b1e,0x9b5e0d572df0b0b8,0x5ea8af7af4ea3e8b,0xbee8b4eacaf778b,0xaf0b5e8b0e11e00e,0xc5b0e359f10baafd,0xe2cee92e2c663e2,0xc03fe47e32c2c1e3,0x1afe4be35b331e2,0x1e10e2c00fe913fe,0x2e2c663e2c880e2c,0x5b09fe01cfe47eab,0x1eab6e1ee001fe2c,0xc6e02f2c2c7e0ee9,0xfe021fe43e02f3e2,0xaf104fe09e2c5b0b,0xe12f05fe07e39e1e,0x2df0e3883e12f660,0x4fe011fe39b0e363,0x2cee0ee91336b6b3,0x7b1e5b2e2c7e3b0e,0xb3b4e5b15fe111fe,0xbce17e4b110dfe03,0xb9b3e5b668e5b5e6,0xae6b2afe111fe4b9,0xe00f550e1b0e5b33,0x5e02f80e5b62e5b1,0xf3e1cf32df5b3e1c,0xe5b2cbb3e5b90f90,0xe00f3e2b2cee2df3,0x3553355337ecb5b0,0xf00f1e5b0e3553,0x5ab0e5b0e02f13e0,0x13b3b113b3babab5,0xf06fe5b00f00f1e,0xb6b0e311e02f00f0,0xb336b6b335b5b336,0xe1c34e5b2e02f1e6,0x2e1c1e00f550e1b0,0xf0e1c5e02f80e1c6,0x3e9fe2df0e1c623d,0xc33536ecb1c0e00f,0xfeaf3e000f00f1e1,0xf00f0e05ab50e02,0x18f1e02f00f8e1c0,0xe3d0e5b6b36bcccc,0xae3d80e39c2df332,0xbbe35e3d5b2e11ea,0x1fe36eacc1df19e4,0x900fe3dacf14e4b0,0xa1e3be105fe005fe,0x5e3dbe8a8aa1e89e,0x85e3d5ea10fe3d3b,0xd1d4ee1f9a2df73e,0x1df773b3b770e3d1,0x1f0e4bcdcd66f7ef,0xfacfeee1fbcf69ee,0xb1ecd1e4b6e3bee1,0xa29f3b7faf5cf1e4,0xe359e32e6b2e3d4e,0x82ea7e37af78e4b8,0xa4f36ea4e6ae4b8e,0xb5e33e4b13fe36e7,0x9e91ea6e3d1e36e4,0x4fe4b0b334e3dce8,0xdf34ea11fe23d3d0,0x2e4b8e217fe4bac1,0xf2e7041dfde068e2,0xe420f20f3e85e620,0xb1df14e818fe020f,0x666ea9e10bf17e76,0xe9bbe85b30e2c0e8,0x9b6e37ea660dfea2,0x2fe30e6b7e31e8ae,0xe4bfb334e3d8e9b0,0xe3bc1df302fea15f,0xdf1ae003fe42221f,0x7b3e9b6118e3bb31,0xe3b4e9b1ffe117fe,0xb0e81b0e811aeab1,0x9b5b0e81b0e80e60,0xdfbb4e89b9b1e85e,0xb3e890f90f3e8042,0xe2df9e2df3e85afb,0xfbf4e3b9f115cf78,0x3322332230e9b4e8,0xe83b1e81e10e322,0xabab77ab0e9b0e81,0xb33dbdb9e0771177,0x81e4c33dbdb339b9,0xe81b0e834e9b09fe,0x1c0e81b0e80e60b0,0xf2e856f2e820f3e8,0xfaf7ae2df0e8723d,0x4e86cf4e3ebfabab,0xf0e851e81e033232,0xb3db7e07ab70e80b,0x60e3d2ea9b8e8dbd,0xea0e4b2e3552e30e,0xa3e3d4eabe3d8af4,0xf4b02fe3d5ea3d4e,0xe36e219f4b36cffb,0x83e03f660e03f06f,0xe29b0e7732df0e78,0x13fe300fe712fe39,0x3b06fe6b6e273377,0xb9e29b9b3e3b668e,0xafe4b02fe70ffe6,0xe3b65e1b6e533ae7,0xff42df20f1e3b80,0x1b142df3b3e1b3e2,0xdfbb3e3b90f90f3e,0xd2dfed2df3e3b331,0xe1b5e501fe1b9e5d,0x20f06fe1b08fe3b3,0x7337733770e34b1e,0x74e3b2e20f1e7337,0xe1b80e1b65e1b6e5,0x1b3e20f052df20f1,0xfd2df0e1b823df0e,0xe52e1b1e57e1b9e5,0x73328f1e20f9e1bb,0xabfb2f3e6d0e3b73,0xf8e1df1e0d0cfe8b,0xb2f2e6dceb2f9e1d,0x2fccfb2fb2facf2e,0xb1e6d2e8b2e6d4eb,0xc0bfc6c0b6d6d8b8,0xcf0cf41f41ffc6cf,0x62df5e9f8f41f0b2,0xebc660ebc8e16ea3,0xbcde18eab8d2df13,0x5b0cfe0cebcaea5e,0x6e15eab02fe19ebc,0x6ea462df5e91eab,0xac721df10eac01fe,0xccfaa6e19d2df13e,0x14fe08eacdeadeac,0x2eab07fe15b10eac,0x562df04e39e1dcf1,0x82e365e3ff1df2e0,0x83e12f660e12f8e3,0xe09b0e3832df0e38,0xe12f12fe00bfedb8,0x36c6c0afe33e35f4,0xe06ea662df5e2b13,0xb3e5b6af18e5b01f,0xe61f02feaee2b3b3,0x61f6e13eab09fe14,0xe4b110dfe01e5b0e,0x1002df2e1762df14,0x8e5b8e6b9b2e165e,0xe4c8e19b9b3e5b66,0xbe5b3e6b0bfe10bf,0xb33ae6bde116f16f,0xe1b862df122df4e1,0xe1b63e1b102df3b1,0x1f152dff1f1e1b80,0x1b242df5b3e1b3ef,0xdfbb3e1b90f90f3e,0xd2dfbd2df3e1b431,0xe1ba9fce1b0cf0ba,0x5b0ef1f13e05b08f,0x551155abab55ab0e,0xb4e5b2e1b1e5b0e1,0xf1e5b1e1b5e1c0e1,0x5b336b6b0e311ef1,0x1f1e6b336b6b335b,0x22df4e1b34e5b2ef,0x202df51e1c962df2,0x1f1e1c80e1c63e1c,0xf0e1c3ef1f252dff,0xf0bcd2df0e1c923d,0x1cbe1be9fce1b2c,0xab5ab50ef1fdcf3e,0x1b1e1c2e1b1e1cab,0xcc58f1ef1f1c1c1b,0xe19e20e5b6b36bcc,0x9fe24e6de18e05a,0xe15e23e118fe07e8,0x4fe03eaa62df9e26,0xdf13e8821df10e80,0xe07bf16fe26e14d2,0x3fe2b9e11bf12af,0xb3e9b4bf18e9b9e0,0x5fe013feabe2b3b3,0xe1b322df3e1b112,0x342dfbbce87e1b3b,0xbb3e1b90f90f3e1b,0xdf6d2df3e1b531df,0x2fe1b2e8be1b5d2,0xe9b0e812e82bf11,0x1b9e022112200220,0x3e1b34e9b0bfe8be,0xe87e1b50e1b422df,0xb7d2df0e1ba23df9,0x83bf225e1b2e8be1,0x1b7e02020e81bf2e,0xebc3b5ebc9b9e80e,0xa7bf11e810febc53,0xf2bf2e11e29ebc4e,0x2e03f2e0be8f123b,0xf3f1df2e6c35f35f,0xfbe0b82ea1f62ea1,0xf0e0b883e0b34f34,0x3f0b0b9b0e0b932d,0xe03f6e714fe6c2e0,0xe7ae6cae73d1df74,0xf081df0ea1f3b04f,0xf16f2e72e6ca1fa1,0x762e74f1df2e6c16,0xe3b668e3b8e79b2e,0xfe6c2e74b4b9b9b3,0xc6d1df74e3bae714,0x3b03fe73b3b08fe6,0xb00f00f2e3c2e0b7,0xf61e0b5f1df5b1e0,0xb7f1df81e0bf52d,0xb20f2e0b352df2e,0xdfd3e0b442df3b3e,0x3e0b631dfbb3e0bf,0x3c0b0bac2dfbc2df,0xf08fe0b0cf2e0b2e,0x3c0e1b3c3c8bbe1d,0x3c9bf0b0e3c5cf3e,0xb1e0b1b7710f02fe,0xf3b3b10f10f1b0e3,0xb10f10f1b1b10f10,0x70e3b738f1e0b1b1,0xf1dfaf1df7717f3b,0xb1e785fb51df779,0xf2e3c2e0b74e3b2e,0x6f1df1c1e0b00f00,0xf81e0b062df61e0b,0xe0b452df2e0b8f1d,0xe0bb23df0e0b20f2,0xb2e3c0b0bcc2df0,0x3cce1dfae0b2cf2e,0xe3cfaf3e3c0e1b3c,0xb7710f5e3c4af0b0,0xb1b10f1b10f1e0b1,0x1df7bf1df778f1e0,0x62df69e0b0e3b7c5,0xbccf6e0b20f9e0bd,0x1e0bac77d3f00fe0,0xfac3bacac9cacac7,0x6f77df1df2e73bd3,0xb0b2e3ba7f73b76,0x3b79c71e0b4af9bf,0xb660e0b02fe3ae2,0xbdb33dbdb0e3883e,0x2225fe018fe34e2d,0xe5b02fe6bae24b33,0x6b5e29b9b3e5b668,0xe533ae21efe115fe,0xb1b0b0b1b1b1e5ba,0xe1b1e0b1e1bae0b1,0xe1b1e0b1e1b1e0b1,0xe1b22fe56e1b4e50,0x33220e34b1e0b06f,0xb2e0b1e233223322,0xb1b1b1e1cae534e5,0xb1b1b7e0b1b1b0b0,0xe56e1b4e51b1b0b0,0x33e7f1e0b9e1b0af,0xb30e1bbe50e5b232,0xf3e0b542dfbbee85,0x731dfbb3e0b90f90,0xb6c2df7c2df3e0b,0xb1b7e31cfe56e87e,0xc331b1b331b1b331,0xbe534e9b09fe81e4,0xbc23dfbe81c30e1b,0x56e87e0b8c2df0e0,0xe8dbdb31b6e304fe,0xdf8b0d2e8b8ea9b8,0xe12e6cea9b8e82f1,0x317fe206fe69e8b6,0x60e03f8e382e363e,0xa32df0e3883e03f6,0x21337737fe09b0e3,0x8e79b2e163e117fe,0xe19b9b3e3b668e3b,0xe5b1bfe533ae72df,0xdf33f1e3b80e3b61,0x2df3b3e53e33f552,0xb3e3b90f90f3e564,0xfab2df3e3b831dfb,0xb09fe3b3e00f9b2d,0x770e311e33f06fe5,0x33f1e73377337733,0x1e1c0ffe534e3b2e,0x2df33f1e3c80e3c6,0xd23df0e3c3e33f65,0x3c3e00fbb2df0e3c,0xcc88f1e33f9e1cce,0x72df2e50e5b737cc,0xf19fe56c1df0e53,0x88c1df5b1e3b00f0,0x3e520f2e8752df5e,0x90f90f3e5742df3b,0xf3e3b931dfbb3e3b,0x4e83e3b6b2df7b2d,0xb33ecec7e302fe3b,0x81e4c332b2b333b3,0x72df2e534e3b09fe,0xf0dfe57c1df0e54,0xe89c1df1c1e500f0,0xf0e520f2e8852df5,0x83e58b2df0e5e23d,0x8dbdb3ec6e35e54e,0x1df60e812fea3b8e,0x5fe62e9b6e0be87e,0xe3806fe330feb0f0,0xeb0f8b0e360e360,0xb0f1dfe3b0fb0f33,0xfe6b30fe23b33b0f,0xe4b60e4b9b7e4b04,0xe212fe4b8b0e4b60,0xb28fe51b1bde533a,0xf1b1b551b1b553e1,0x1b1e51e1b3e54e63,0xfe1b1e51e1b1e51e,0x33220e34b1e63f08,0x4b4b224b4b90f90f,0x50b4e90f2e63f1e2,0x53e1b10fe51b1bde,0x4e63f1b1b551b1b5,0x63fae1b551b1b0e5,0x40e90f2323348f1e,0x18eab2c09fe024fe,0x91eab6e15eab16fe,0xa0ea0fb62df1bfe,0xf13e88cf10e819fe,0x1df14e814fe13a2d,0xe49e80fbbf17e07b,0x5b5bf18e5b9e037f,0x2e41124fe03b3b3e,0xe00f1e1b0b31b88,0x33443399337ecb5b,0xb3b1922df880e344,0xab0e5b0e813e83e5,0x12cf02dfabab37f1,0xbce81e5b0e12ceb1,0x890f90f3e8842df5,0xa2df3e8a31dfbb3e,0x7fe5b1e00f4a2df5,0x4e5b0bfe800f00f0,0xf1e1b0b31b882e93,0x8833936ecb1c0e00,0xf3e83e1c5aba22df,0x51dfab012df0e8bb,0x23df9e81e1cabab0,0x1c1e00f6a2df0e8f,0xcaf4e25b9e800f9e,0x6ea0eac01fe26eac,0x7fc1df78ea3e64e1,0xf0bfe706feac01fe,0x712e6f7f73e6803d,0xdbf4cf5e7b71df0e,0xabe2b4b0e746f4e7,0x4ea1e2b4ea5e2b1e,0xb0d1df2bdea3e61f,0x73e2b1e00e919fe2,0x1df0e2bab0e74b4b,0xf2b3e61f3bae2ba9,0x2b3cf2b2b1e61f07,0xf1e1b2e2b7746f3e,0xf663e1b3e66e1bda,0x1ba702df6e1b2e73,0x2df1b55fbf2e69e,0xd1df1bdc1df2e1bd,0xcf0e73f0e64cf771,0x332df7773f73f773,0xbad1dfbd1df7746f,0x2e620f09fe60ffe1,0xb73f73f2e7cb91df,0xdf3e1bc71dfbb2e1,0x7fbb3e1b903dfa03,0xaf1e1b34e73f8e65,0xb663e1b3e66e1ba,0x56cf2e65e1b802df,0xc1df2e1be02df1b5,0xe6dbf772d1df1be,0xfe1bcd1df7432df7,0xc91df2e620fce603,0x2df0e1bb03df0e1b,0xcfe2bebc73f1e667,0x1e66ebc0b23fe6b2,0xb6bbe2d71df0e24b,0xa5e75e622fe41226,0xfce6d22df20fe1a,0x3e620f2e139f2e72,0x9e1fcf12e76e13e8,0x3f6e12e62e816fea,0x1e66e50f02fe6ce4,0x6b2e32ea6e10efea,0xe6b3b26fe6b9ea2e,0xb6b6ebcfb2e6bbb0,0xeab1efea22ce6b66,0xb3b3e13b3b20fe19,0xe50fb7f112e3b7ea,0xe66e411beab6e9b7,0x6b3e21b2e6552bf1,0x226b6b226b6b226b,0x10e83e63b1e10e6b,0xb0e50f1e6441df61,0x4e1771177abab77a,0x5fc5f3eab1b2e65b,0xc5f1150f50fababc,0xafe6c5fc5f11c5f,0xf1e6d91df2e620f,0x3e6e71dfbb2e60e5,0xfbb3e6f03df013df,0xe66e974e50f8e667,0x6b2e21b2e6553bf1,0x70e83e651e06b6b2,0x7ab71e6541df6fcf,0x5f2eab1b2e61c3e0,0xf2e620fde6c5fabc,0xf0e6113df0e6e91d,0xe99e2b50f1e6772d,0x1e2b4e912fe2b1cf,0xb01fe9221e94e2b9,0x3e7c0b13e7c0b5e2,0x1fe216fe4b3efe2,0xe432e7c6e60b5e4b,0xdfac4ea8e45ea1af,0xb2e43e30afeac5d1,0x1f0e3b221eac4e46,0x49e21f141df421f2,0xe0bfb446eacfb8e,0xeab2bfe1be01cfe4,0xb3eab6e3b241df12,0xe17e40fd7f115e3,0x6fe13ffe24e3b0b,0x41df12e76e17e69b,0x9b116e69b5e1ce73,0xb04fe39b08fe30e1,0x3224b11f11f231e6,0x6b336b6b34fe302e,0xe31b0e31b0e381e,0x992b01fe00e0b6,0xe02c4fc4f11f11f1,0xbb3bfe09b04fe032,0xe03b00c4fc4f0e0,0xe1b0e73b0e080e06,0xb6b36e1ba02df03f,0xe21f141df21f336,0xbbbb54d1df2e1b55,0x1e21f02fe1bfd1df,0xbbbb362e1b83398f,0xfb09f1b5e21f6b6b,0xcf6e92e0b1e21f2e,0xb551bab0b1e90053,0x7e0ee1dfbbbb51b3,0xb0e90f0ed0f241df,0xab3bbbbb612df3b3,0xf7b0df1c6e04e1df,0xdf7b0df1cab7b0d,0xd0f7b0dfbbbbab7b,0x3b8ab6ab800d8f1e,0x6ed0fcb1dfbbbb06,0xe51ed0f2e3b99f3b,0xb9e6b2e2d0fd0f0,0xdf6b6bbbbb21b2e6,0x1df3e76bcb0dfcb0,0xb77d1df2e651e634,0x2e61c6e60e1dfbbb,0x8e6cb0dfbbbb6b1b,0x9f4e620f5e6132df,0xe81e620f20f2e9bc,0xcf3e49af119bf3b0,0x41df40f40f2e4154,0x5b52df540f40f551,0x9f1441df3e10f1df,0xdf0e40f20f20f11f,0xf3b3b40f40f55241,0x15e1df13b3b1812d,0xf47f164f40f40f6e,0x9b164f164f140f40,0x41df40f40f119b11,0x52df140f40f87f13,0x105f1e40feb1df1c,0xf1e3b6e40ff71df,0x4f55baf554af50e2,0x51bf5dbf5dcf64f6,0x52df5ae1df5952df,0xaf64f64f51f1df5d,0xbfd9f5541dffcf5e,0x505f912df50e20f0,0x64fbbf6e1df3e1df,0xdf64f722df64f0af,0xdf64f822df64f181,0xc22dfb22df64f851,0x1df56f381dfa52df,0x61dfe52dff22df8b,0x5ffd033dffb1df1,0xe63ebc8ea40f40f5,0xe6a663ea3ebc2ea9,0x4fe64eabebc5e2b4,0x5e6aa7bf0e63e6b0,0x62df5e61e1de06e4,0xe6a8e6dddd01fe6c,0xf1e6541df441df0,0xb5b0b0e1bbe51e8,0xebb1e7c80e0b60e,0xfbb0efe0b1e1b21f,0xebb7ecb0cfe5841d,0xf1e0b1b2ebb441b2,0x1ebbfbfbebeb641d,0xb0e22ebba41dfbb2,0xe1bbe50b4efb2e0,0xb80e0b60e0b1c0b,0x4fe0b0e1bc31df0e,0xb6ecb00fe5941df0,0xb741df1e0b1bbbb,0xe50efb2bbbbb41df,0x2df5b1e3b00f00fc,0x3b3b80e3b60e3b8f,0xebbd0f0e3b40f40f,0xe41dfbb2cfe540f0,0xb0ef0fc0fc0f77eb,0x151dfbb3b1ebb0e3,0xc41df1ef0f2b2ebb,0xfbb71ebb3b3bebeb,0x2ef0f0e72ebb351d,0xe500f00fce574e3b,0x80e560e59f2df1c1,0x5d0f55d31dff0f55,0x77051dff41df16fe,0xbbbb251df1ef0fec,0x1df7d41df1ef0fec,0xb0e5b0e3b7bbbb45,0xb1e2df0e5b0b30e1,0xd80e5b63e5b3b0e5,0xe00f3e45e30f1e2,0xebb4432ebb7ecb5b,0xe5b0e93f16e0332,0xebb651dfbbab1ebb,0x3f00f00fbe5b8e02,0xb115b2ebb0e311e9,0x4e5b2e93f0e6b2eb,0xe1c0b30e1b0e1c3,0xc63e1c50e1c2e2df,0xe31df93f1c1c80e1,0xcb1c0e00f3e90e1b,0x851df6e033bbbb6e,0xe0bbbb751df0e93f,0x1df1e93f00f2e1c7,0xe80e5b6bbbbb3355,0x2df0b1e8533df1b1,0x83b0e84e2df0e8ec,0x632f3e85b0e81b0e,0xe9bae311b51df5e,0x2ebbd51dfbb31ebb,0xebb0e9b0e816e033,0x8e02ebbf51dfbb01,0xe4c2ebb119b2ebb,0xb4e8951dfbb02fe8,0xe8633df1b1e834e9,0x5e2df0e8fc2df0b1,0xe81c0e81b0e850e8,0xc51df0e6f31df3,0xe033bbbbe51dfae3,0xbb061df0e8161df6,0x8e8dbdbbbbb7e0bb,0xe02d8e40e9ba51df,0x2e5b30fe44e2c03f,0xdf2e4110dfe03b3b,0x3fe050f114e7b733,0x34fe460e1b31df10,0x7c11aeab1e3bde9b,0x2e7b4e886f33e81e,0x3f3ff3fde7b03fe3,0xfe7bee3182df2e,0x7fe4b05fe7b04fe3,0xdf0e88b86f881e30,0xe4c0df0e8a0e8302,0xdf32e7b9bae86d80,0xe4b5e3082df33482,0xe8de9b1e36e18e02,0x3c02df33e7b86f3b,0x1df2e4b03fe32b0e,0x3b5e4b09fe31e1d6,0xb1e3ce4b09fe31e1,0x2df2b1e11e30bfe4,0x84e3b50f114e7be6,0xfe011fe7b00fe03e,0x7fe15e3b05fe104,0xf62dfc02df1e11e8,0x2e3b6e8302df41e1,0xae32e1fb3e103fe0,0x5e001fe13e005fe1,0x3c0df2e31e80efe1,0x5bf3ff3f8e16d2e3,0x1bfe00efe4bde83e,0x1e303fe1ce4c]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9_1 : List (List Nat) := [[w10,w34,w3,w0,w1,w4,w5],[w126,w2,w3,w0,w1,w4,w5],[w111,w2,w3,w0,w1,w13,w4,w5],[w111,w2,w3,w0,w1,w4,w5],[0xffffaaaa,w2,w3,w0,w1,w4,w5],[w110,w2,w3,w0,w1,w4,w7,w5],[w110,w2,w3,w0,w1,w4,w5],[w239,w2,w3,w0,w1,w4,w5],[w168,w2,w3,w0,w1,w4,w7,w5],[w70,w2,w3,w0,w1,w4,w7,w5],[w63,w2,w3,w0,w1,w4,w5],[w138,w2,w3,w0,w1,w4,w5],[w226,w2,w3,w0,w1,w4,w5],[w88,w2,w3,w0,w1,w4,w5],[w227,w2,w3,w0,w1,w4,w5],[0xff00aa00ff00aa,w2,w3,w0,w1,w4,w5],[w29,w2,w3,w0,w1,w4,w7,w5],[w29,w2,w3,w0,w1,w4,w5],[0xff00ff00aa00aa,w2,w3,w0,w1,w4,w5],[0xff00ff00cc00cc,w2,w3,w0,w1,w4,w5],[w31,w2,w3,w0,w1,w4,w5],[w31,w2,w3,w0,w1,w4,w5,w6],[w31,w2,w3,w0,w1,w4,w6],[w141,w3,w0,w1,w4,w5],[w142,w2,w3,w1,w4,w5],[w14,w2,w240,w3,w0,w1,w4,w5],[w14,w2,0xc0f0c0f0c0f0c0f0,w3,w0,w1,w4,w5],[w40,w2,w3,w0,w1,w4,w5],[w40,w2,w0,w1,w4,w5],[w241,w2,w3,w0,w1,w4,w5],[w96,w2,w3,w0,w1,w4,w5],[w106,w2,w3,w0,w1,w4,w5],[w146,w2,w3,w0,w1,w4,w5],[w16,w2,w3,w0,w1,w4,w5],[w16,w2,w3,w0,w1,w4,w5,w6],[w16,w2,w3,w0,w1,w4,w6],[0x3f003f003f003f00,w2,w3,w0,w1,w4,w5],[0x5544554455445544,w2,w3,w0,w1,w13,w4,w5],[w102,w2,w3,w0,w1,w4,w7,w5],[w25,w2,w3,w0,w1,w4,w5,w6],[w25,w2,w3,w0,w1,w4,w6],[w72,w2,w3,w1,w4,w5],[w114,w2,w3,w0,w1,w4,w5],[w114,w2,w3,w0,w4,w5],[w73,w2,w0,w1,w4,w5],[w77,w3,w0,w1,w4,w5],[w35,w2,w3,w0,w1,w4,w5,w6],[w35,w2,w3,w0,w1,w4,w6],[w2,w208,w3,w0,w1,w4,w5],[w2,0xbb00bb00bb00bb00,w3,w0,w1,w4,w5],[w2,w112,w0,w1,w4,w5],[w2,w19,w3,w0,w1,w4,w5,w6],[w2,w19,w3,w0,w1,w4,w6],[w2,w3,w145,w0,w1,w4,w5],[w2,w3,w56,w0,w1,w4,w5],[w2,w3,0xccccfcfcccccfcfc,w0,w1,w4,w5],[w2,w3,w184,w0,w1,w4,w5],[w2,w3,w143,w0,w1,w4,w5],[w2,w3,0xcf00cf00cf00cf00,w0,w1,w4,w5],[w2,w3,w18,w0,w1,w4,w5],[w2,w3,0xdd00dd00dd00dd00,w0,w1,w4,w5],[w2,w3,w89,w0,w1,w4,w5],[w2,w3,w113,w1,w4,w5],[w2,w3,0xf0c0f0c0f0c0f0c0,w0,w1,w13,w4,w5],[w2,w3,w242,w0,w1,w4,w7,w5],[w2,w3,w64,w0,w1,w4,w5,w6],[w2,w3,w64,w0,w1,w4,w6],[w2,w3,w0,w75,w1,w4,w5],[w2,w3,w0,0xff000f00ff000f00,w1,w4,w5],[w2,w3,w0,0xff003300ff003300,w1,w4,w5],[w2,w3,w0,0xff005500ff005500,w1,w4,w5],[w2,w3,w0,0xff00aa00ff00aa00,w1,w4,w5],[w2,w3,w0,w36,w1,w4,w7,w5],[w2,w3,w0,w36,w1,w4,w5],[w2,w3,w0,0xff00ff000f000f00,w1,w4,w5],[w2,w3,w0,0xff00ff0033003300,w1,w4,w5],[w2,w3,w0,0xff00ff0055005500,w1,w4,w5],[w2,w3,w0,0xff00ff00aa00aa00,w1,w4,w5],[w2,w3,w0,0xff00ff00cc00cc00,w1,w4,w5],[w2,w3,w0,w27,w1,w4,w5],[w2,w3,w0,w27,w1,w4,w5,w6],[w2,w3,w0,w27,w1,w4,w6],[w2,w3,w0,w1,0xff00ff00ffaaffaa,w4,w5],[w2,w3,w0,w1,0xff00ff00ffccffcc,w4,w5],[w2,w3,w0,w1,0xff00ff00fff0fff0,w4,w5],[w2,w3,w0,w1,w237,w4,w5],[w2,w3,w0,w1,0xff00ffccff00ffcc,w4,w5],[w2,w3,w0,w1,w93,w4,w5],[w2,w3,w0,w1,0xff22ff22ff22ff22,w4,w5],[w2,w3,w0,w1,w157,w4,w5],[w2,w3,w0,w1,0xff44ff44ff44ff44,w4,w5],[w2,w3,w0,w1,w159,w4,w5],[w2,w3,w0,w1,w21,w4,w5],[w2,w3,w0,w1,w238,w4,w5],[w2,w3,w0,w1,w4,w235,w5],[w2,w3,w0,w1,w4,w127,w5],[w2,w3,w0,w1,w4,w236,w5],[w2,w3,w0,w1,w4,w76,w5],[w2,w3,w0,w1,w4,w133,w5],[w2,w3,w0,w1,w4,w189,w5],[w2,w3,w0,w1,w4,w117,w5],[w2,w3,w0,w1,w4,w250,w5],[w2,w3,w0,w1,w4,0xffff3030ffff3030,w5],[w2,w3,w0,w1,w4,w139,w5],[w2,w3,w0,w1,w4,w190,w5],[w2,w3,w0,w1,w4,w67,w5],[w2,w3,w0,w1,w4,0xffff5500ffff5500,w5],[w2,w3,w0,w1,w4,w71,w5],[w2,w3,w0,w1,w4,0xffffaa00ffffaa00,w5],[w2,w3,w0,w1,w4,w147,w5],[w2,w3,w0,w1,w4,w191,w5],[w2,w3,w0,w1,w4,w7,w248,w5],[w2,w3,w0,w1,w4,w7,w44,w5],[w2,w3,w0,w1,w4,w7,w5,w26],[w2,w3,w0,w1,w4,w158,w5],[w2,w3,w0,w1,w4,w5,0xffffffff0000aaaa],[w2,w3,w0,w1,w4,w5,0xffffffff0000cccc],[w2,w3,w0,w1,w4,w5,0xffffffff0000f0f0],[w2,w3,w0,w1,w4,w5,0xffffffff0000ff00],[w2,w3,w0,w1,w4,w5,w243],[w2,w3,w0,w1,w4,w5,w244],[w2,w3,w0,w1,w4,w5,w182],[w2,w3,w0,w1,w4,w5,w185],[w2,w3,w0,w1,w4,w5,w186],[w2,w3,w0,w1,w4,w5,w181],[w2,w3,w0,w1,w4,w5,w187],[w2,w3,w0,w1,w4,w5,w140],[w2,w3,w0,w1,w4,w5,w245],[w2,w3,w0,w1,w4,w5,w105],[w2,w3,w0,w1,w4,w5,w246],[w2,w3,w0,w1,w4,w5,w188],[w2,w3,w0,w1,w4,w5,w247],[w2,w3,w0,w1,w4,w5,w22,w257],[w2,w3,w0,w1,w4,w5,w22,w26],[w2,w3,w0,w1,w4,w5,w183],[w2,w3,w0,w1,w4,w5,w6,w50],[w2,w3,w0,w1,w4,w5,w6,w26],[w2,w3,w0,w1,w4,w5,w6,w52],[w2,w3,w0,w1,w4,w6,w50],[w2,w3,w0,w1,w4,w6,w26],[w2,w3,w0,w1,w4,w6,w52],[w2,w3,w0,w21,w4,w5],[w2,w18,w0,w1,w4,w5],[w34,w3,w0,w1,w4,w5],[w3,w144,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 617) (nx := stop_x_8) (decHints stop_P 5521 [0xe8f62df0e8a86f88,0xdf0e81b0e8e62df0,0x311282df9bae83c0,0xb1e36e18e02e4bae,0x3b0e7c6e8b1e8de9,0xf4e8b0e7c07f0e7c,0x7f0e7c661efb1e73,0x64b662e2b0bfe7c5,0xbe8b1e2b62bb71df,0x71df2e7c64b4b1e6,0x63b7e107fe40e7cc,0x6fe1669e112fe48e,0xb17b7b8e61e15e61,0xb50f50f1e7b1bbb1,0x5b11e5a0df5b11e9,0x13df1661e3b1e50f,0x61666e42e667fbb6,0x3b1e15e467bd71df,0xe10e50fb7f0e13b1,0x110e62e1615a0df2,0xe50fe71df2e50f6,0x7c7c0b0b7c7c8e0b,0xb0b7c7c0e0b4e8b,0xe209fe8b6e0b7c7c,0xe7c1e0b9e8b0e2b6,0xf0f7e707fe41e0b3,0xbfe717fe46e3b1e,0xe1f71df12e708fe1,0x1b17b7b1e40f95f6,0x3b3b1ef0f1e7b1b7,0x61815b11b11b15b1,0x40f95f15ef0f8161,0xd7f16e74e45e26e4,0x2e10ef0f2e10e40f,0xe81ef0f3e40f0e7,0x86e2df0e80b0e81b,0xe85b0e81b0e83b0e,0x2fae300081df600f,0x2f6e31e32f9e01e3,0xe030f8e400fe80e3,0xb0bfe01efe42e2cb,0x81df104fe07e84f5,0x41dfbe068e29e11,0x2e819fe01cfe41e6,0x1381df17e7281df1,0x6f7f0e63b75e8b9e,0x7f0e63b9e64e8b0e,0x91df6e708fe8b665,0xdfae6be8bc80df7a,0xe60b21e6c91dfb91,0xab0e80e63b0e61b0,0xe63bbe61e2a0df5b,0xb26b5e26e96667f0,0x7ab70e639f6e06b6,0xae696fab2a0df7e0,0xe7b1e6e91dfd91df,0xefb60efb2e8b01f,0x1bfe7b2e21f1e7c8,0xfb21f2efb2e39e8b,0xb1b01fe7b1efb09f,0xb80e3b60e3b5b0e3,0xe01bfe7b4ed0f3b3,0xbd0f2e3b2e00e3b6,0x9b660e9b1e3b99f3,0x669b9b669b9b669b,0x20fbe69b9b669b9b,0x4b9ecb2e24e9b20f,0xb1e6b5e12e74e11e,0x8e0b1e6c9f9b6ee9,0xb8e8b3b0e0b7e2df,0x8b3b0e0bd13df8e0,0xe8b3e4b796e708fe,0xe81e1668e2de64,0x1e613fe26e1804fe,0xe1281df10e61efe0,0xe69e18b1df12e74,0x1e820f0e60b0e61b,0x3dfbe65b0e61b0e6,0x6b9ecb2e23b0e6e1,0x12e76b1df0e64e12,0x6e62e15e67b1df1e,0x8b01fe7b4e6961df,0x69e8b1bfe7b8e65e,0xb01fe7b1e61efb5e,0x19fe7bbe65b0e3b1,0xe61e3b4e61e16e6b,0xbe2df0e60b0e61b4,0x5b60ef4f0e63b0e6,0xf20f4e60eb3f5e6,0xeb3f9ecb2e22e82,0xb3f6e76bf4ff4f6b,0x3fbe60eb3f6e6b0e,0xe60b0e61b4e61eb,0xf4f0e63b0e6ce2df,0xe9b0eb3f5e65b60e,0xcb2e29e8dddd2e62,0x6b226b6b226b6bae,0x6bf4ff4f0e6b226b,0xeb3f0e6eb1df3e7,0xb77b3fb3f77cb1df,0xb9b1df8c77bb1dfb,0xb3f6b6bf4ff4f7e6,0xb6bf4ff4f6b6bb3f,0x6981df4e6f4ff4f6,0xdfbb7e6a61dfbb6e,0xb0e674eb3f4e6951,0xe6de2df0e60b0e61,0x5e61c60ef4f0e650,0xcb2e20e820f2e6fd,0xbf4ff4f6b6b26b9e,0x1df70e6fb1df3e76,0xbf4f6e6bab1df7db,0xf4e6a81df4e6f4f6,0xc812fea0eb3fa51d,0xd2c3b0b6d2c886d2,0xc1df1e9b1e89b9b6,0xcf91df3b0b7c1df6,0xe9b2e80afea02fe0,0xdf3b89c1df8c1df1,0x49e39e43ea6e80a1,0x6e44e8ce30c1dfce,0xe94eace3a4f771ea,0xe11b0bfe3ee7ce48,0x21fe4be32e24f883,0xe8b04fe310fe1de3,0xf7713df7665ea01f,0xf13df7e3fe3f66f7,0xefe8be3fe3f07f1,0x1df0eaa4f70e60ea,0xea0d1df0ea60eafc,0xdf1e12e09e8be3f0,0xb1a1df17ec1dfdc1,0xfda2df6a66a4f5e8,0x2dfea2dfe3f6492d,0x3f1e60afe8be3f87,0xdf1d1df66b61df6e,0xfe8b2a1dfe3f62d1,0x8e0b80e0b60e0b01,0xabe8b3b0e0b023df,0xbac1df2ea1e8b9e,0xb1e12e04e8b6e13e,0xe60b0e81b0e82e0,0xf01fe85b0e81b0e8,0x13d1df73b0e8123d,0x19e85e4ae31c1df1,0x1fe8bae81e11e36e,0xf0efb80efb60efb0,0xb0efea0b0efb813d,0xfababbc1df2ea1e8,0x9e8b1efb2ea5d1d,0xb0efb4d1df2efb2e,0x9b0e60b0e9b1b0e9,0xdf8e9b5b0e9b1b0e,0xdf75e9b0b0e9b913,0xe26e4b2c1df116d1,0xb6e9b2e73e9b4e42,0xe9b7d1dfae9b2ea,0xf76f1551b11b455,0x61815b11ec2f5b14,0xf1e45e5de71f8161,0x3e04e41e9005ad1d,0x2f92f52e92f1e71f,0xf2e92f1e01e16e09,0xbb551b11b4551e71,0x1815b11ec2f5b10e,0x5be71f7e92f81616,0x2e9005bd1df1e4ae,0x5592f92f55fd1df4,0x8d1df8c55dd1dfbb,0xe71f5e1df71f17e0,0x54e1dfbbab0e92f1,0x3b3babab461dfbb5,0x1dfbb3b3b76fbb11,0xfababc2fc2f7e0e4,0xf11c2fc2f1192f92,0xf10e011e71fc2fc2,0xbb1192f92f000e1d,0x1f9b1df8c11ed1df,0xb1b955ab4e92f4e7,0xcabd0f36fab551ba,0xb608ab1cab1ec2f1,0xe50e92f4e71f806a,0xf1e9005cd1df1e97,0x1df7e09d1df51e1d,0x51e71f6e1df71f3e,0x6e0f41df5536fab5,0x1df1e71fc2fabc2f,0xfab1df02e1df00b8,0x9b8e88e0cdea0e92,0x9b5e8be0c16fea2e,0xe6bbea03fe41e83e,0xfea6ebc2e602fe48,0x26e401fe211fe902,0x78eac1e0b0e20f9e,0xe93c1dfae40e7bde,0xfe76e44ea0eac04f,0xe4ae1df4ee7be909,0x3b0e1b3f2df3e1b9,0x2fea2f80e1b68e1b,0xdf9e1bbe1df6e0b0,0xe1ba2fa2f2e1bfa1,0xdfbb7e1b261dfbb5,0xa2f336b6b2e2b841,0xdf0e7c0ea2f0f1df,0x1dfbb557c7c55ee1,0x6fe1b8d1df8c55de,0x36b6b0e34b1ea2f0,0xe6b336b6b336b6b3,0xf3e1b34e7c2ea2f1,0x1b68e1b50e1b4f2d,0xe1df1e0b5ea2f80e,0x2f2e1b0b1df9e1bc,0xe1b941df3e1ba2fa,0x1f1dfa2f336b6b31,0xd1df5fe1df50ea2f,0x3c81df1ea2f9e1b9,0x4fe0c0e7c6b36b3,0xf3f1df0b9edcde0d,0x1df4f1df5b0bd81d,0x6f1df5f1df5b5bc6,0xedc5e0d3a1df5b0b,0xb8e82e6d0e3d0e85,0x802fedc06fe0d2e9,0x84e9b3e86d6d3d0e,0xedc1e0d1e84e9b5e,0xe9b2e86d3d3d6d1,0xb6d3d0b9edcde0d,0xf7f1df3b3b6d3d3b,0xfea4a1df3b0b8f1d,0xdfff1df06f9e8b14,0x1df002df3b06fe81,0x202df102df3b3be6,0x814fea5a1df3b06f,0x6d4c0df886d4c0df,0xf2ea6f2e81ea6f0b,0xf00fce50ea6f402d,0xe0bdb2df5b1e0b00,0xf20fbe0b80e0b60,0x2df9e53e1b3e0b2,0x5e0ba02dfbbae0b7,0x7ecb12fe5902dfbb,0x1b1b441b1b991b1b,0xcf81df1e0b1b1b44,0x2f61dfbb2fbfb8c8,0x51dfbb22502df8c2,0xe50b4efb2e0b1e2d,0x2df1c1e0b00f00fc,0x7e0b80e0b60e0beb,0xdf8e0b802df9e51b,0xb91b6ecb04fe5b02,0x2df0b091df1e0b1,0x5e8b0efb2e51df26,0xdf4e9b4e8ae8b0e8,0xb8e88e8b3b0e85f2,0xe87e8b5e9b9e02e9,0xe8b16fea1e83e9b5,0x8b00fedc2e9b8e88,0xea00fe8b8eabe89e,0x71df63b1e69e8bc,0xb6e02dfd02df3b3b,0xe3b1b1cfe56a1df3,0xe3b80e3b60e3b5b0,0x3b00fef2f90f90f1,0xb71f71f3b3b90f0e,0xf6e3b812dff2f8e3,0x3b512dfbb5e5612d,0x1ef2f2b77f02df3e,0xb3b861df3bec0e3b,0xdfbb2b2b112df8c3,0x91df1ef2f2b2b651,0x71df3b73b3b8c8c1,0xdfbb77312df8c771,0x74e3b2ef2f1e7f51,0x60e51c0e51b10fe5,0x3ef2ffdfd1e580e5,0x912dff2f8e571f55,0x12df1e5712df3e5,0xec212df1ef2fec77,0x91df1ef2fec751df,0x3b7061df7412df72,0x2d0e7b6d116d6d0e,0xe91e4c0c2e2d1b2e,0x1162df115e0c1e42,0x2d8ce2d2eab3b1df,0x2df0e2d0b0e2d60e,0xf2e2d2e004fe2d69,0xb1b13e7b0e2da12d,0x84b12df2e41b47b7,0x5c0df11881e41e98,0x262df1880e18110e,0x11e50f0e1681dfab,0xe50f5b11e5c0df5b,0xfab521df1881e3b1,0xe16e05e50f88792d,0xfc12df2e50f1e81,0xf0b446d116d6d0e5,0xedb0c2e30f1b2e30,0x1e30f3e05e0c2e45,0xf60e30f85e30f2e1,0x972df0e30f3b8e30,0xf1e12e07e0c3e30f,0xb1b2e60b2e9c2e30,0xf8e62efc881e4aec,0x1fe61b0e65b2e80,0x2e17e6a72df0e63b,0x1e6e12dfd12df7e6,0x3d3d0b776d116d6d,0xc1e46e23e3d6d6d,0xe0c1e13e70e6115e,0x1cf1661e24f1e2c4,0x9cf15b5b66992df7,0xe08e0c0e5bb72df1,0x17022dff12df1e12,0x6d8b81b4e2c7a1df,0x9b6ecb0c4e2ca86d,0xb8e81e0c0ffe2c3e,0xabf0eabe88e0c7e9,0xea6e8b9ea7e8bdea,0xeacc1df0ea362df0,0xf0ead2f0ea462df0,0x13e8b0e5b0ea662d,0xbd2fd2f8ab616ab8,0xd2fa92dfab721dfa,0x2df16afab5b5bd2f,0x1e12e08e8b0e5bc7,0x1df1ab222df122df,0xea889e0d885e0d8a,0x81e6d0e88b0e813f,0x1e8ae9b2e36e9b8e,0x2ea4e8b9ea04fe8b,0xa5e8b4eaa62df188,0x92dfab821df1885e,0x72df14bf19b9b88c,0xf1e12e08e8b0e9be,0xa1df1ab422df322d,0x65b1e69e0c12fea9,0x22df522df66271df,0x26fe4aa1df5b0b6,0x3e6be18eab1b0efe,0x8fe21eab6e10bfe0,0xf4eabbe11b02fe03,0x2df10afe05b10e84,0xb31b5b5b2e49e172,0x43399337ecb3e1b0,0xf2df5b5b0e344334,0x5b0e00f1e5b3b1c,0x1ab5b5b11abab13e,0x112df8cabab561df,0x2e5b0e1151dfbb11,0xf2e2d1e00f80e5b6,0xf2e5b9e30f4e00,0xf3e1c0e00f4e5b2e,0xe3133111e5b1e00,0x6b6b115b5b336b6b,0x36e5b35b5b1e6b11,0x3e1c0b31b1c1c2e9,0xf2df1c1c33936ecb,0x1c0e00f1e1c5abd,0x12df0eb6f822df3e,0x2e1cabab251dfab2,0x1e00f5eb6f80e1c6,0xf1e1c2e00f1e1c,0x91df1eb6f0e1c00f,0x6d0e5b6b36bcccc3,0xc0e43f0e46d116d,0xbcbc6d6dbcbc6d6d,0x5e0c1e41e9884bc1,0xfabb62df1880e188,0xf0e5b0e15b11781d,0xe2c1e43f7e0c7e43,0x88d92dfab8cf1881,0x9bf72df15bf15b5b,0x2df922df1e11e80e,0xe3116cba1df1aba2,0x8b81b0e80c0e30f0,0x30f2e4b7e8a86d6d,0xe9b7e83b1c03df3e,0xc0e30f3e0c2e30f4,0xe9b3e84e9b8e8ae0,0x665ea8816fea1e83,0x9b7e85b11b0e88ea,0x89eabe84e9b5e87e,0x1b0e813fea665ea8,0x6e9b3e36d3e86d6d,0xe83e9b3e84e9b5e8,0x5e8b6e83e0bde8b1,0xb7e83b1d03df0e0b,0xe9b8e0b02fe8b4e9,0xa0e2833dfce2be84,0xdf1e13e620f0dfe2,0xdf0e184f05fe0c62,0xf4e77e1614fe01a2,0xdf12e72e15e8e22d,0xfa0fdf1df79e1b22,0x81b883e1d4c1dfa0,0xfc2e4b7e8a80b38b,0x772e620f820f881e,0xb81b4e9b6e8d22df,0xc5b1df3e80c85b18,0xe84e9b5e86e9b3ec,0x1e8c22df9b83e9b3,0xd1b0e80c0e2d3e2b,0x1e03df8e2d7e86d6,0x9b9e80afe2d7e83b,0x11b0e826fea1e8ee,0xee9b5e87e9b7e85b,0xd6d1b0e826fea1e8,0x8ee9b5e87e9b7e86,0xe802fe8b27fe7b1e,0x1b27fe7b1e8ee9b8,0xe9b5e87e9b7e85b1,0x883e3119f1df1e8e,0x81e12e4b7e80b31b,0x4e9b7e83b1213df8,0xf6e87e9b7e85b11b,0x84e9b4e84e620f20,0x1b883e311af1df1e,0x1df4b30e9b7e80b3,0xfbb33502df8c3336,0x13df881e10e3a41d,0xe9b0e815e83b13,0x1312df8c00661df1,0x11b880e1351dfbb1,0xb9b33db0e9b7e85b,0xe9b0edb11dbdb119,0xf20f4e89b9b1e84,0x132df4e9b3e8ae62,0xe9bae8032dfbb5e8,0x1b883e300bf1df34,0x41df3602df7e80b3,0x858413df881e033b,0x412df0e8f22df5e,0xe81c31b8800451df,0x820f2e8dbdb3db37,0x491df3e83e690f2e,0xe7c9b3e8232df0e6,0xe65b2e4b08fea0ef,0x7c7e61e4b2e6b1b2,0x6fea1e66e7c5e60e,0x12e6b1b2e65b2e12,0xf6e650f50f7e61e,0x60b2e35e2b1e66e5,0x3b1e15e2b2e21b2e,0x8fe2d2e7aa2df2e6,0x66e2d5e60e2d7e60,0x5b2e66d6d26fea1e,0x61efb3db2e31b2e6,0xf0e63b7e6571df7e,0xb2e626fea5e6582d,0x3bab2c2eab1b2e65,0x82df0e63b01fe61e,0xb2e60b5e32e25e66,0x2e63b5e11e4b2e21,0x6fe0c1e12e7ba2df,0xe63b7e6671df7e60,0x6617fea5e6782df0,0xe65b6e13e68b65ea,0xb01fe61e12e6b8b2,0x5e2b5e6882df0e63,0xe2b2e21b2e60b2e3,0xe63b01fe61afe2c5,0xfe8b8ea5e6982df0,0xe605fe8b04fedc09,0x8b5e6a82df0e63be,0xdf2e63b2e70c11fe,0xe8b3e0c1e12e7ca2,0xf7e64e8b4e65e0c0,0x82df0e63b7e6771d,0xe1df2e0d3edc5e6b,0xcf34faedc06fe0d8,0x6d6d1edc4e67edcb,0x2e34f6d6dbc2e34f,0x61e3b6dbc6d1e68b,0xe6871df0e34f3b6e,0x5e6c82df0e34f5b8,0xdf7e607fe0c28fea,0xe82df0e63b7e6971,0xb0b6ecb26fea5e6,0x7c3e0b2e4b0b1e7c,0xdf7c2e0b2e7c0b1e,0x126fea90fbe7cc31,0xb12c2c5b70ef0f2e,0x816181e72e12c2c5,0xff0ff0f1e3b1e161,0x13df4e40fd31df40,0xc0e2d3e2b4e40f5,0x6e2b1b2e2d0b6e3,0xe2dfa2df2e2d3b5e,0x2e2d62e2d82e30af,0x31df2d93f93f0e5b,0x300cf1df20fbe2de,0x1e32f880b31b88be,0xf883b8521df88ae0,0x2f885b31b8e81e32,0xf31df32f08fe81e3,0x8e624fea4e32f5e8,0xe62e4b0b0b6d6d1b,0xe0ba42df942df05f,0x624fea3b0e0bcbf4,0x5fe62e1665b11b8e,0xcf4e6c42dfb42df0,0xe66d4e66e93b0e67,0xae01e4c666d6d1b1,0xe07ab7663b71cf66,0xfd42df06fe6ee0c3,0xb3b0e66bf4e6e42d,0xecb1dfea572df7e0,0xb0b0b6d6d8b0b0b6,0xb0b80b64e0b1e2,0xb0e0b8bf8e0b2202,0x2e2c0b6e30c6e2c3,0xfe0c07fe2c6e2b1b,0xb36b362e2c82e302,0xe2c5b5b2e02f2e5,0xbef1df75b5bf82df,0x31b88be35c1dfaba,0xf3e82e033232880b,0x8803f03f63e8041d,0x885b31b887e07ab7,0x5af0afe80e9b3db3,0x2fe8b28fea3b0e8,0xe3b37367876782e7,0x52dff42df20f20f2,0x31df9c3b3b1e20f0,0xf9e8b3b3b092df73,0xb3b6e005fe8b1b1d,0x580df580df721dfa,0x580dfab5b0b2df3,0x691df1ef1fee8b3e,0xe5b36b3638363833,0x52df152dff1ff1f2,0xfa13df5b5b1ef1f2,0x8b5b5b192df3431d,0xdf8e802fe8b1e89e,0x8b7e0202883b2821,0xb0e8531df0cfe88e,0x76d08fedc0cfe0b3,0xb0b6d6dbc4e0bac7,0xb64e0b3b6dac3b0,0xe3b371df73b0b0b8,0xb452df352df0b0b2,0xb3b0e0b631df4e0,0xd1b8e814fea5e87e,0x80e9b3db30b0b6d6,0xa3b0e0b731df0afe,0x6382e304fe0c24fe,0x3f33f2e3b3736383,0x1e33f652df552df3,0xf3831dfb13df3b3b,0x5e812fea3b3b292d,0x2c3885b31b8e8bea,0xf752df04fe80e9b3,0xb0e8931df4e8852d,0xfe2aeac2ea05fe23,0xbab7b7b2cfe00b01,0xe10e7b4e1952df1a,0x22df15fe182bfe2b,0xdf10e739f1e7ce6e,0xa0ffe4de184e1a52,0x71f0bfe00c2df4e4,0xb3b4eab05f128fe0,0x5e40f95f111e40f3,0x1b8e80c0e35f3e91,0x5b5b6d35b886d6d,0xb5b883bab8cf889e,0xbe0c5e80e0761dfa,0xa3b0e8a31df0cfe8,0xd6d1b3efb6e324fe,0xb8363efb2e3fbfb6,0x6fea0e0d9e21f1ef,0x3b5bab1b3e3b6e02,0xe3b8ab63e3b2e03b,0x30f3e40e3b9ed0f1,0xe30f4e5b5edb5b0e,0xe5b1e30f1e12e5b1,0x2edb05fe5b1e30f4,0x30f0e5b1e30f3e5b,0xe9b9ecb2e25b5bae,0x3e9b2e75e11b1e63,0x63e9b2e6b2e9b1e6,0xefb88ae603fe9b1e,0x6e306fea9b4ea09f,0xe3fbfb6d6d1b3efb,0xefb9b9b1b3efb662,0xb0bcbf3efbb32df1,0xe3b6e024fea2efb0,0xb662e03b3b5b11b3,0x32df1e3b9b9b63e3,0xe42e3b667cf3e3bc,0xb1e5b6d1e5b4edb6,0xdf161e13e5b6d6d1,0x3b19cf5b5b3e1481,0x3e5b662edb06fe5b,0x5bd32df5b5b2ef3f,0x26fea2e5b666bf3e,0xbfbfb3e2b6d2b2e1,0x532df0bfbfb6d6d8,0xf1efb8bb64efb0b1,0xb0b0b8bf3efbe32d,0xb6d1e4b5b6e2c2ef,0xb1e2c5b5b3e4b6d4,0x1632df11afe2c2e5,0xf0e5b1e2c4e5bd5f,0x1e5b1e2c3e5bf32d,0x7b7b1b3e9b5e26e4,0xb31df12e75e19b9b,0x4c13e9b3b3b63e9b,0x9b5b11b9b9b3e4c1,0x5af3e9b042df04fe,0x2fe8b26fea2e9b88,0x64e3b94b732df4b0,0x3e3b142df1e3b83b,0xe8b2e3b0b3b331df,0x5b3e12b12b1e110f,0xf106fe5b3b16af5b,0x71df1e5bb4f1832d,0x42df1e5b8161e5b4,0xb4fb4f431df3e5b2,0xe9b6e210fe8b2e5b,0xbde8b3e9b3b14bf3,0xdf3e9b342df02fe9,0xc0cfe0d2e9b88531,0xb61f6d61f6d08fed,0x6dbc4e3b0b6d61f0,0x1df932df0b3b3b6d,0x1e3b83b64e3b0b59,0xb631df3e3b442df,0xb6e6b24fea2e3b0b,0xf04fe9b6d6d1b3e9,0xb0b731df3e9b542d,0x4fe5b24fea2e9b0,0x164e3b55f1a32df1,0xdf3e3b642df1e3b8,0xfea2e3b55f55f831,0x3b3b3e2b12b2e124,0x742df04fe9b5b11b,0x42e3b88931df3e3b,0xb3b14fe19b9b2bfe,0xe103feab3e3b1e13,0xf414fe7b1e9bb7f2,0xe092f07fe80f1c2d,0xebb55e3b2ed0f2bf,0xe16f3e41ed0fd7f0,0xb3e4b44b41e9b5b0,0xe9b3e5b6d6d1b5b5,0xb5b3e80f581df181,0xe9b06fe5b3b15bf5,0x31df3e5b842df02f,0xfbb08fe1b2e5b88a,0xd336b6b3ae1b902d,0xb0e7c0e21fb52df8,0xdd1df2ebb557c1eb,0xefe1b1b2df2e1b55,0xb2ebb0e34b1e21f0,0x2e1b86b6b2ebb336,0xb0efb3e7c4e21f6,0x2e9005332df6e48e,0x1df2ebb5540f2ebb,0xb2ebb0d2dfbb55de,0xed0f17e02c2dfbb1,0x3b3bab1ebb0e40f0,0x6fbb10ebb512dfbb,0xf2ebb7e0bb71f17,0xebb5b174f2ebb114,0x2ebb0e011ed0f1b2,0x81bb1df2ebb1140f,0xb2e40f4ed0f62ebb,0xe21e3bf0f3ebb1e3,0xebb226b2ebbaecb2,0xdf71b2e60b6b6b2,0x52df3e76bdb0dfdb,0x32f1ebb0e32f0e6c,0xe63b7ed1df2ebb77,0x2f2ebb7e6b4b2df2,0xb6bb0df2ebb6b6b3,0xf61b2e6af2df65,0x32fde6032dfbbde6,0xf00fe1b8e81e9b2e,0xf336b6b38e1bb02d,0xbbb50e21fd52df21,0xb2df2e1b551e1dfb,0x91df1e21f02fe1b2,0x2e1b86b6bbbbb337,0x9f1b21f21f0e7c6,0x9005432df6e90e0b,0x2df55fe1dfbbbb1e,0x1b9551bab2d2df3d,0x5f7e04c2df5c2df,0xab55712df550ed0f,0xbb6e036f71fab36f,0xb74f74f1cab74fbb,0xdf1ed0f74f74f1ca,0x80db1dfbbbb00891,0xd0f0e40f608ab6ab,0xe20e599fe92dfd0f,0x60b6b6bbbbb9ecb2,0xbdb0dfdb0df71b2e,0xbbb70e6e52df3e76,0x5b2df2e6572e1dfb,0x1c6db0dfbbbb6e6b,0x600f61b2e6bf2df6,0xe632f6e6232df5e,0xdf2e0d3edc0e8c9f,0xdcbcf6edc9e0d9e1,0xc666d4edcd62dfdc,0xb6dbc3b0b6dbc0bb,0xdf66d82df63b1e63,0xa1df3b0b062dff52,0xb2b1df9e8babf8bc,0x2df233df133dfae8,0xf333dfd2f8a2dff9,0xdf433df5bd2fb92d,0xdfd2f8e8b5b5bd72,0x2df5bd2f991df562,0x862df5b5ba71df76,0xbda1df5bd2f962df,0x4b1df072df806fe8,0x73f8881df172df88,0xdf2e73f2e89e8b1e,0xe8b16fea0e73f272,0x2df372df1e9b2e89,0xea1df3b847]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 365 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
def stop_d_10 : List (List Nat) := [[w83,w2,w3,w0,w1,w4,w5],[w49,w2,w3,w0,w1,w4,w5],[w46,w2,w3,w0,w1,w4,w5],[w10,w2,w3,w0,w1,w4,w5],[w148,w2,w3,w0,w1,w4,w5],[w45,w2,w3,w0,w1,w4,w5],[w30,w2,w3,w0,w1,w4,w5],[w8,w2,w3,w0,w1,w4,w5],[w15,w2,w3,w0,w1,w4],[w28,w2,w3,w0,w1,w4,w5],[w47,w2,w3,w0,w1,w4,w5],[w38,w2,w3,w0,w1,w4,w5],[w20,w2,w3,w0,w1,w4,w5],[w37,w2,w3,w0,w1,w4,w5],[w14,w2,w3,w0,w1,w4,w5],[w57,w2,w3,w0,w1,w4,w5],[w23,w2,w3,w0,w1,w4,w5],[w41,w2,w3,w0,w1,w4,w5],[w9,w2,w3,w0,w1,w4,w5],[w58,w2,w3,w0,w1,w4,w5],[w85,w2,w3,w0,w1,w4,w5],[w2,w59,w3,w0,w1,w4,w5],[w2,w78,w3,w0,w1,w4,w5],[w2,w3,w53,w0,w1,w4,w5],[w2,w3,w39,w0,w1,w4,w5],[w2,w3,w0,w1,w11,w4,w5],[w2,w3,w0,w1,w13,w4,w5],[w2,w3,w0,w1,w4,w68,w5],[w2,w3,w0,w1,w4,w7,w5],[w2,w3,w0,w1,w4,w12,w5],[w2,w3,w0,w1,w4,w5,w51],[w2,w3,w0,w1,w4,w5,w22],[w2,w3,w0,w1,w4,w5,w32],[w2,w3,w0,w1,w4,w5,w6],[w2,w3,w0,w1,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 365) (nx := stop_x_9) (decHints stop_P 2302 [0x1df0ea0ca0e8bbea,0x2df0ea8f1df0eaef,0x4fea0e8b20f0eaa0,0xb8b6d8b6ddea90f0,0x67f0b1efd0b6d8b0,0xefd07f3efd0b57f,0x1df0ea0c0ea8bbea,0x2df0ea7f1df0eaff,0x4feafdaa20f0eab0,0xf2c37f2c27f90f1,0xff0f1efd2cf6f2cf,0xd17f3efdf0fe6f47,0xca0c0e8b0e0c0ef,0x3e0ca0e0c1e1df0e,0xc6f1df0e0c002df,0x8b20f0e0cc02df0e,0xe22f0e8b6d8b6d0e,0xd8b6d8b6d8b6d0c0,0x8ff7f1e0c1efd8b6,0xa7f18f93fd7fb7f6,0x3f90fbe0c1efd93f,0x8f3efd93f87f28f9,0xa1df8a1dfa80efd5,0x6a1df8b8b32df8bc,0x1dfa89d1dfa7a1df,0x9a1df66f82e1dfaa,0xcba1df1ef3f0c8a,0x8d02df820f80e90f,0x9ffda4f9b20f826f,0xf3f29f69fd8ff8f5,0xf8888fe8f849ff3f,0xf3f19f1efd838f99,0xf8848f09f839ff3f,0x8ff3f81efd878fc9,0xe81efd8e7ff3f889,0xda9f2efda4ffdfd2,0xea0ca0e8bbea0ef,0xe8b2f1df0ea102df,0xa90f0eaf12df0ea0,0x2fea20f6eaf9f7e,0x8b6d1edd8b6d8b6d,0x38fe9ffb1edd8b6d,0xea8bbea2eddfbfb,0x1df0ea202df0ea0c,0xea022df0eaddaa1f,0xf6eaebf0afea90f0,0x2cd9f2c0af1e3b20,0xedd3ba7f2c3b1edd,0xedd3b3b78fb9f3b1,0xe0ca0c0e8b0e0c2,0xdf3e0ca0e0c3e1df,0xe8b0f1df0e0c302,0x90f0e0c122df0e0c,0xc0e22f0e8b6d8b6d,0xb5b1edd8b6d8b6d0,0xaf9af0e0c5b5b6d8,0xdaf5b1edd8af7afb,0x5e0c0e22f5b5bf6f,0x7faaf5b1edd2e22f,0xb88b6a82edd5b5be,0x656f84e1df6a8a68,0x1edd0c61ee4f0c8a,0x8222df690f8dd05f,0xcaf6cffaf90f626f,0x85cfe4fe4f0bfacf,0x57fbcf9b0edd8866,0x68eafe4fe4ffbf9b,0xbe6f0cf9b0edd886,0xe4f9b0edd88669b9,0xdd05fdddd9b9b87f,0xccf2cfdddd2e9b0e,0xf3cfdd00fefd1edd,0x2fe2f4cf4af3bf1c,0xfdcf821dfdbfabfe,0xfe2fe2ffcf1eddbb,0x9bf1bf8cf521df7b,0xf2bfe2f721df1edd,0xa22f22fcea5edde2,0xea0e8bae1df0c1e,0xdf0ea20f0eae02df,0xa9cf8ea90f0ea322,0xf5eacbf0b0b6af3e,0xd8b0b8b666ddeaa6,0xfb1e68b6d8b6d0b6,0xfb0b5bf4bf6688f6,0xfaa0c0ea8bbeadcf,0xf0eaf02df0ea981d,0x90f0ea422df0ea20,0xa331dfaa7cf0cfea,0x67af2c62c666bf4e,0xf63b1e63bb7f2c3b,0xf3b65af8bf3b3b48,0xe0ca6d0e8b0e0c1b,0xb2e0ca0e0c5e1df0,0xf0e0c012df0e0c8,0xf0e0c522df0e0c2,0xb666d2e8b6d8b6d9,0xb5b6d8b5b66d8b68,0xf66531df0c1e22f5,0x5b6d9f631df6431d,0x2e0c5b5b37f731df,0xf65b1e63e0c2e22f,0xb6931df831df6698,0xd0c0d0e8b6ea2bf5,0xe1df0e0d402df0e0,0x3f0e0d112df0e0d8,0xf0e0d622df0e0d6,0xe8baea041dfaea9,0xaf31dfaaa31df3ea,0x6d8b0b8b6d8b6d4e,0x31df0b8b6d8b6d0b,0xd8fc31dffb0bcafb,0xbe31dfd31dffbfb,0xfaa0e8b0e0c3bffb,0xe0c502df2e0c1e22,0xc212df0e0c6e1df0,0xc722df0e0c20f0e0,0xc1e22f2ea90f0e0,0xa8ba8ba8ba8ba8ba,0xfa22f22f1e0c5b5b,0x341dfa141dfa241d,0xf5b5ba541dfa02fa,0x441df02f7e0c0e22,0x39f641df5b02feaf,0x2f841df741df5b5b,0x88b5c1dfaa7bf5b0,0x8981df95f85faa8b,0xea0c6c1df1e24f0c,0x856f8312df820f80,0xf8822df9b90f820f,0xfaab41dfa90f9b66,0x41df24f24faaa31d,0xdf8a451dfc41dfa9,0x51dfa8ad41dfaa41,0x141df24f24fa9ba0,0xdfa7cfaa95f85faa,0x9b9ba151dfa8ae41,0x8af24f88431df24f,0x1e89b9bd7f24f9b8,0xb8351df251df1e9b,0x602df5e8b6ea9bf9,0x2df0e8bdd1df0e8b,0x2df0e8b63f0e8b41,0xee8b9ea90f0e8b92,0x551df20f9e8b9edc,0x69f651df3b20facf,0xf851df751df3b3b,0xf7e1df4e8b4af3b2,0xb8d1dfdc1e8ba32d,0xd1df0e8b702df3e8,0xf0e8b512df0e8bc,0xf0e8ba22df0e8b2,0xb9cfce8b951df8b9,0x41dfaa51dfa0cbe8,0x1df5bf1fab51dfa9,0xc2e8b1e0c5b5bad5,0xdff1f0c0c8b8b1e0,0xe51df5bf1f5cfc51,0x61dff51df5b5b49f,0x1df3e8babf5bf1f0,0xe8ba7e8ba0e8b9e,0xe8b20f0e8b612df,0xbe8b90f0e8bb22df,0x1df161dfa9e8b6af,0xa261dfaa41df8a66,0x8e8b9b9ba361dfa8,0x61df461df1e9b2e8,0xf2edc2e0dbbf9b85,0x5d1df0c1edc22f22,0xdc932df802df1edc,0xedc7d1df6d1df1e,0xf0edcdd0edc712df,0xdc0d0dfd0edcc22d,0xc9e0d951df2e0d2e,0xb41df3edc0e8bdcd,0xb6d4edcb61dfdcdc,0xb3b0b6d8b0b8b6d8,0xbfaf761df0b3b6d8,0xf3b3b59f861df3b0,0x3cf3b0ba61df961d,0xb0d0d8b8b1e0caea,0xb0d0d8b8b0d0d8b8,0xb0d0d8b8b0d0d8b8,0xb08fea6e8b4ea8b8,0xb0b0bfc61df0b9e8,0x1df5b5b29fd61df5,0xea4cf5b0bf61dfe6,0xe0d0e8b0c0d0e8bb,0xe0d20f0e0d812df0,0xe0d90f0e0dd22df0,0x6d8b80afea271df7,0x9b6d8b6d0b6d8b88,0xdf071df1e9b1e89b,0xc0ffeadbf9b0b171,0xd1df0ea902df1e0,0xea20f0ea912df0ea,0xe22f90f0eae22df0,0x371df33f9e0caea3,0x19f471df3b33ffbf,0x3f671df571df3b3b,0xeac32df2eafcf3b3,0x2f22f0dfea3c1df0,0x1dfaa4c1df0c1ea2,0x20f0eaa12df0eaf4,0xea90f0eaf22df0ea,0x31df2c89ea971df3,0xf7f2c3b89af2c885,0x771df1e9b1e89b9b,0xdea521df3b8871df,0xbaa3e8b0efea8b8b,0xa8b8baa8b8baa8b8,0xe8baa8b8baa8b8ba,0xf63f6cfa71df63fa,0x90f90ff8fb71df90,0x90f63fd71dfc71df,0xb0e0c8b6d8b6d1cf,0x80c0e22f1e8ba6d8,0x8b5b8b6d8b886d8b,0xcfe1df0c0c5b5b6d,0x86bfe71df83e0ca0,0x81df5b80aff71df8,0xc8b1e0c5b5b27f0,0xc20f0e0ce12df0e,0x2f90f0e0c232df0e,0xdf1e9b2e88e0c1e2,0x721df5b8281df181,0x1df6e8b041df1e8b,0x73f8b8bf9f8e8b27,0x41df6a91df6a5e8b,0xbed1df8baa451dfc,0x68c1df8b7c1df2e8,0x3fa481dfa6a381df,0x673f1e6aa03fe8b7,0xb1df0e8b20f66e8f,0xa1df0e8b90f0e8b6,0x681df581df0e73fd,0x3f43f2ea821df7c6,0xdfaa91df6aa51df4,0xfaa8b6aa661df161,0xfa6a781dfa8b1d1d,0xf43f43fa50faa81d,0x85faa971dfaa241d,0xfa95ff41df85f95f,0xfa6ebfab91df881d,0xf66e71df50fab81d,0x643f43f0cbe1df43,0x6baf43f643f43f0c,0x60ea50f68f43f50f,0xf620f6609f650f1e,0xf50f20f67b1df676,0xfa1dfea1df36f650,0x6d81dfc81df0e50f,0xe8bcbf9e8b8cf50f,0xa781dfabe8bdddd0,0xf2e8baa1eddd41df,0xe8b7cae81dfa9c1d,0x8b3f1df0b1edd02f,0x9ff81df7cbb1df2e,0xb90f0b3edd0ea7c9,0x1dfa8b8b0b1df0e8,0x4f84faaf31dfaab6,0x1dfa381dfab51df8,0xa8bb12dfaa1edd26,0xfa091dfa8b2d1dfa,0xfa341df84f84fa40,0xf331dfab91df881d,0xfa2e20fa1edde41d,0x84ff71df40fa191d,0xe1df1edd84f631df,0xc4b1df84f84f0cc,0xf18f84f40f84f84f,0x5f1df4f1df1edd40,0x56f5b1df76fc12df,0x1df40fdb1dfcb1df,0xf0edd0ea40fc9f29,0x40f1edd991df891d,0x1b1df86fd12df40f,0x761df40f40f2b1df,0xf551dfb31dfa71df,0x8c51df35f35fc61d,0x8a68b6a80edd8866,0x32f67f391df32f8b,0x441df35f35f371df,0x676f6a80edd88668,0xf491df32fac1df8a,0xc80edd8866832f47,0x35f35f0c635f35f0,0x1edd35f28f35f32f,0xfdd668682e20f05f,0x46f632f32f3edd05,0xfe8b32f32f3b1df8,0xa81dfa7e8bfdfd00,0x21fa091dfa051dfa,0x8bbc1df2e8ba2e7b,0xfbcf391df21f02fe,0xe8b9f1df8b1efd21,0xd591dffdfdeb1df2,0x1df2e8b21f21f0ef,0xd51dfc8fc8f5ea8b,0x1dfa361dfa481dfa,0xa8b7ba2e7bd0fae8,0x1dfc8fc8f3b8b3ba,0x151df3bb81df3b54,0x1efdd0f3b191df3b,0xdfc8f081df2e90fa,0xfdafc8fd0fc8f731,0xc8fc8f0c3b1efdd0,0xd0fc8fc8f0c4a1df,0xb1efdd0f0cf491df,0xdf36f032dfaf1df3,0xdfdfb1df3b66f5a1,0xd0fd0f0efd691dff,0x3bd0fd0f86f132df,0x1df861df0ea9b1df,0x61df651dfc31dfb7,0x669be51df16f16fd,0x1efd6e9ff81df69b,0x71df8b9ba68b6a9b,0x669b641df16f16f4,0x1efd6b9f291df69b,0xcc1df9ba636f6a9b,0xfd6aaf16f69b669b,0xf0c616f16f0c9b1e,0xda4f1efd1e616f16,0x20f60efd791df4ef,0xfdab1df620f646f6,0xfc71df961dfa4ffd,0xfe61df751dfd31d,0xdf071dff51df00f0,0xd1edd461df4bf581,0xdfd07ffd591df0ef,0xdf8b332dfaad1dff,0x571df8b3d1dfac91,0x771df741df00f00f,0xddd251df8bfc81df,0xdf0efd0edd891dfd,0xd1dffdfd17ffd691,0xae91df86f432dfaf,0xf181dfdc1dfec1df,0xfd1edd00f831df00,0xdffdfd58ffd00f0e,0xa1df00f00f0cde1,0xf2cf1edd00f00f0c,0xa9ffd791df0efd20,0xdfbf1dfcf1dffdfd,0xdf26f2a1df46f532,0x4efd4edd0c1df1c1,0x1dfd71dfa61df20f,0xf00ff61df851dfe3,0x81df171df061df00,0x1df1edd561df5bf6,0xd1dfd91df632dfbd,0x41df00f00f671df4,0xdf5afd81df871df8,0xedd991dfdddd351,0xff91df732df0e1df,0x31df00f281dffc1d,0xfee1df1edd00f9,0xfccf1edd00f1a1df,0xa1df832dfdf1df20,0xefd2c1df3]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
theorem stop_n_10 : 35 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
def stop_d_11 : List (List Nat) := [[w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 35) (nx := stop_x_10) (decHints stop_P 62 [0xf17fe6f67fd7f47f,0x6f68fa7f37f22f22,0xfddd26f28fdd27f8,0x2f22f87ffda4f78f,0xf6f46f18fb7f07f2,0xfe7ffddd66f58fdd,0x22f57f22ff7ffd05,0xf22ffddd56f22fdd,0xfddd76f38fddfd85,0x98f48ffdfd95f88f,0x36ffddd]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
def stop_x_11 := toC16 stop_d_11
set_option maxRecDepth 16384 in
theorem stop_n_11 : 1 = stop_d_11.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18435727899204518775
def wit : Circuit := ⟨[⟨.or, [5,4]⟩, ⟨.not, [0]⟩, ⟨.or, [3,0]⟩, ⟨.and, [2,7]⟩, ⟨.and, [8,1]⟩, ⟨.and, [3,2]⟩, ⟨.and, [4,3]⟩, ⟨.or, [10,11]⟩, ⟨.or, [13,6]⟩, ⟨.or, [10,9]⟩, ⟨.and, [15,6]⟩, ⟨.not, [14]⟩, ⟨.or, [16,12]⟩, ⟨.or, [17,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 12) (p2 := 44) (p3 := 45) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127919__k14_aux

theorem PEqualNP.Outside.V_meta_127919__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435727899204518775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435727899204518775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127919__k14_aux.upper, PEqualNP.Outside.V_meta_127919__k14_aux.lower⟩
