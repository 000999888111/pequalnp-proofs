import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129782__k11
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


namespace Bank127986
def s2_T : Nat := 2604246222170760228
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,5],[0,1,3,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,32]
def s2_QM : List Nat := [1,2,8,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[4,5,0,1,2,3,6,7,8,9,10,11,14,12,13,0]]
set_option maxRecDepth 16384 in
def s2_d_2_0 : List (List Nat) := [[12297829382473034410,14757395258967641292,17940362863843014904],[8102099357864587376,12297829382473034410,14757395258967641292],[12297829382473034410,14757395258967641292,16204198715729174752],[1012762419733073422,12297829382473034410,14757395258967641292],[2459565876494606882,4919131752989213764,17361641481138401520],[11574427654092267680,14757395258967641292,18085043209519168250],[12297829382473034410,14902075604643794638,17361641481138401520],[12297829382473034410,14178673876263027908,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2_0 : LevelN true s2_T 2 s2_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_2_1 : List (List Nat) := [[12297829382473034410,15914838024376868060,17361641481138401520],[10127624197330734220,12297829382473034410,17361641481138401520],[14757395258967641292,16927600444109941482,17361641481138401520],[3038287259199220266,14757395258967641292,17361641481138401520],[12153149036796881064,14757395258967641292,17361641481138401520],[6076574518398440532,14757395258967641292,17361641481138401520],[868082074056920076,3472328296227680304,12297829382473034410]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2_1 : LevelN true s2_T 2 s2_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_d_2 : List (List Nat) := (s2_d_2_0 ++ s2_d_2_1)
set_option maxRecDepth 16384 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := (LevelN_append s2_l_2_0 s2_l_2_1)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
theorem s2_n_2 : 15 = s2_d_2.length := rfl
set_option maxRecDepth 16384 in
def s2_d_3_0 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3_0 : LevelN true s2_T 3 s2_d_3_0 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 12 [167632858797106]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_3_1 : List (List Nat) := [[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3_1 : LevelN true s2_T 3 s2_d_3_1 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 6 [1862735671482]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3 : List (List Nat) := (s2_d_3_0 ++ s2_d_3_1)
set_option maxRecDepth 16384 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := (LevelN_append s2_l_3_0 s2_l_3_1)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
theorem s2_n_3 : 12 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
def s2_d_4 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [205163978576946]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s18_T : Nat := 1742919650635683888
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,11,12],[0,1,2,3,6,7,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,2048,4096]
def s18_QM : List Nat := [1,2,4,8,64,128,256,512,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
set_option maxRecDepth 16384 in
def s18_d_5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [49120]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)


end Bank127986

namespace Bank129435
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e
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
def s2_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s2_QM : List Nat := [0x1,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[0xcccccccccccccccc,0xf2f2f2f2f2f2f2f2],[0xcececececececece,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0],[0x2222222222222222,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa],[0xa0a0a0a0a0a0a0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x7c7c7c7c7c7c7c7c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s3_QM : List Nat := [0x1,0x2,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[0xb0b0b0b0b0b0b0b0,0xcccccccccccccccc],[0x8c8c8c8c8c8c8c8c,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[0x8888888888888888,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0x4444444444444444,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0x5050505050505050,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [0x10]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s8_T : Nat := 0x7272727272727272
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x10,0x20,0x40]
def s8_QM : List Nat := [0x1,0x4,0x8,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x6262626262626262
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x20,0x40]
def s9_QM : List Nat := [0x1,0x4,0x8,0x10,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xc8c8c8c8c8c8c8c8],[0xaeaeaeaeaeaeaeae,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa],[0x5050505050505050,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc],[0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s24_T : Nat := 0x3e2e3e2e3e2e3e2e
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12)]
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
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,9,10,11,12,13],[0,4,6,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x4,0x8,0x20,0x200,0x400,0x800,0x1000,0x2000]
def s24_QM : List Nat := [0x1,0x10,0x40,0x80,0x100,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x7c087c087c087c08
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,10,11,12,13,14],[0,1,2,4,5,6,7,8,9,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x8,0x400,0x800,0x1000,0x2000,0x4000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x100,0x200,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s25_d_3 : List (List Nat) := [[0x7700770077007700,0x8888888888888888,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xc0c0c0c0c0c0c0c,0x8888888888888888,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[0x8888888888888888,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 9 [0x324325411]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 12 [0x5e026231e05e151]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)


end Bank129435

namespace Bank126940
def s0_T : Nat := 10416984888683040912
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [16,128]
def s0_QM : List Nat := [1,8,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,2,1]]
def s0_d_1 : List (List Nat) := [[3472328296227680304,11574427654092267680]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[11574427654092267680,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6944656592455360608
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [32,64]
def s1_QM : List Nat := [2,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 2 4 16 17 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,3,2]]
def s1_d_1 : List (List Nat) := [[11574427654092267680,13889313184910721216],[3472328296227680304,5787213827046133840]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[11574427654092267680,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4896]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 6365935209750747224
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64]
def s2_QM : List Nat := [1,2,4,32,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[12297829382473034410,17506321826814554866],[12153149036796881064,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[9838263505978427528,12297829382473034410,17361641481138401520],[2459565876494606882,12297829382473034410,17361641481138401520],[12297829382473034410,17361641481138401520,18229723555195321596],[868082074056920076,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_1 : List (List Nat) := [[12297829382473034410,15914838024376868060]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[12297829382473034410,14757395258967641292,18085043209519168250],[3472328296227680304,12297829382473034410,14757395258967641292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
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
def s4_d_2 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 15625477333024561368
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [2,4,32]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 9034358705879022944
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,4,[1,2,0],true),(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false),(3689348814741910323,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(3,0,2)]),(1,[(0,0,2),(0,1,2)]),(2,[(1,1,2),(0,3,0)]),(3,[(1,0,2)]),(3,[(3,0,2),(1,3,1)]),(2,[(2,1,2)]),(1,[(3,0,2),(3,1,2)]),(0,[(3,1,2),(0,0,2)]),(4,[]),(5,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(2,[]),(3,[(3,0,2)]),(0,[(0,0,2)]),(1,[]),(3,[]),(2,[(1,1,2)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,0,2)]),(2,[(2,0,1)]),(2,[(0,0,1)]),(1,[(3,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,6,8,10,11,12,13,14],[0,1,2,3,4,7,9,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,256,1024,2048,4096,8192,16384]
def s6_QM : List Nat := [1,2,4,8,16,128,512,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 28 28 255 8 8 256 72340172838076673 18446744073709551615 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[13,9,17,16,21,8,22,12,10,0,11,18,2,27,5,3],[1,14,28,19,20,31,15,33,25,29,36,24,34,35,26,30],[32,37,4,39,23,82,40,42,43,44,48,49,50,67,120,51],[54,77,78,83,85,114,121,127,129,131,38,41,47,52,57,59],[62,64,65,75,76,81,87,89,90,91,95,118,125,259,45,46],[53,55,58,60,61,66,69,73,79,80,84,86,88,94,96,97],[106,108,109,112,115,116,117,119,122,123,124,126,128,204,205,218],[226,56,63,68,72,92,93,98,100,102,104,105,107,111,113,130],[132,133,134,149,150,151,152,153,156,157,159,161,162,163,164,174],[196,206,216,217,220,222,229,240,245,71,74,99,101,103,110,139],[140,141,142,143,144,146,147,148,154,155,158,168,171,172,173,175],[179,185,186,187,199,200,213,214,215,219,221,227,228,230,232,235],[236,237,238,239,241,243,246,247,248,249,252,256,257,261,264,405],[70,135,136,137,138,145,160,165,166,167,169,170,176,177,181,182],[184,188,190,192,193,195,197,198,201,202,203,209,210,211,212,224],[225,231,233,244,250,251,253,254,255,262,263,266,267,269,272,274],[301,302,340,349,369,384,395,402,403,404,406]]
def s6_d_2 : List (List Nat) := [[2459565876494606882,11574427654092267680,15979015298334383552],[11574427654092267680,14757395258967641292,15979015298334383552],[11574427654092267680,13889313184910721216,15979015298334383552],[11574427654092267680,15979015298334383552],[11574427654092267680,13889313184910721216,15961000624942800256],[2459565876494606882,11574427654092267680,16123132685467049920],[11574427654092267680,15979015298334383552,15982393049595305420],[11574427654092267680,14754017507706719424,15979015298334383552]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [153]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 8 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[2459565876494606882,11574427654092267680,13889313184910721216,18374966859414961920],[6845575888801652480,8102099357864587376,12297829382473034410,14757395258967641292],[9838263505978427528,11574427654092267680,12297829382473034410,18429010879589711808],[723401728380766730,9838263505978427528,12297829382473034410,18429010879589711808],[5642533481369980494,14757395258967641292,17361641481138401520,18420003542893920160],[3327647950551526958,11574427654092267680,14757395258967641292,18374966859414961920],[11574427654092267680,14757395258967641292,17216961135462248174,18429010879589711808],[11574427654092267680,14757395258967641292,16348879061405328098,18374966859414961920],[11574427654092267680,14754017507706719424,17216961135462248174,18374966859414961920],[11574427654092267680,14757395258967641292,17213020425657839328,18374966859414961920],[11574427654092267680,14757395258967641292,17153909778591706638,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,18429010879589711808],[4539697694678990592,12297829382473034410,14757395258967641292,16204198715729174752],[11719107999768421026,14757395258967641292,16204198715729174752,18374966859414961920],[12295014589755599520,14757395258967641292,16204198715729174752,18374966859414961920],[12297829382473034410,14754017507706719424,16204198715729174752,18374966859414961920],[2233819500556328704,12297829382473034410,14757395258967641292,18438018216285503456],[12295014589755599520,14757395258967641292,16204198715729174752,18438018216285503456],[12297829382473034410,14754017507706719424,16204198715729174752,18438018216285503456],[3684000708578784032,12297829382473034410,16204198715729174752,18438018216285503456]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 6 [7276697947]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[11719107999768421026,14757395258967641292,17361641481138401520,18384537154654240546],[11574427654092267680,14757395258967641292,15924971278159633664,17506321826814554866],[11719107999768421026,14757395258967641292,15924971278159633664,17361641481138401520],[11574427654092267680,14757395258967641292,15046755950319947984,15924971278159633664],[2459565876494606882,11574427654092267680,13889313184910721216,18384537154654240546],[8246779703540740722,14757395258967641292,17361641481138401520,18384537154654240546],[4549267989918269218,12297829382473034410,14757395258967641292,17361641481138401520],[2459565876494606882,11574427654092267680,13889313184910721216,15924971278159633664],[2459565876494606882,12297829382473034410,15979015298334383552,17361641481138401520],[11574427654092267680,12297829382473034410,13889313184910721216,15924971278159633664],[11574427654092267680,13889313184910721216,14757395258967641292,15924971278159633664],[11574427654092267680,13889313184910721216,15924971278159633664,17361641481138401520],[11574427654092267680,13889313184910721216,15924971278159633664],[868082074056920076,11574427654092267680,14757395258967641292,15924971278159633664],[3472328296227680304,11574427654092267680,15924971278159633664,17361641481138401520],[12297829382473034410,14178673876263027908,15924971278159633664,17361641481138401520],[723401728380766730,12297829382473034410,13889313184910721216,15924971278159633664],[5787213827046133840,13889313184910721216,15924971278159633664,17361641481138401520],[3472328296227680304,5787213827046133840,15924971278159633664,17361641481138401520],[12297829382473034410,14757395258967641292,15979015298334383552,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 21 [14893884143845314139,2187512149231121591,3944438555]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[12297829382473034410,13889313184910721216,15979015298334383552,17361641481138401520],[12297829382473034410,15979015298334383552,17361641481138401520],[12297829382473034410,14757395258967641292,15961000624942800256,17361641481138401520],[9161024378163592994,12297829382473034410,14757395258967641292,17361641481138401520],[2459565876494606882,11574427654092267680,12297829382473034410,18429010879589711808],[2459565876494606882,5497853135693827148,6845575888801652480,17361641481138401520],[11574427654092267680,14757395258967641292,15961000624942800256,17361641481138401520],[2459565876494606882,11574427654092267680,13889313184910721216,18420003542893920160],[2459565876494606882,6845575888801652480,11574427654092267680,13889313184910721216],[2459565876494606882,11574427654092267680,14757395258967641292,18429010879589711808],[2459565876494606882,11574427654092267680,17361641481138401520,18429010879589711808],[2459565876494606882,11574427654092267680,16348879061405328098,18374966859414961920],[11574427654092267680,13889313184910721216,16348879061405328098,18374966859414961920],[2459565876494606882,11574427654092267680,13889313184910721216,18429010879589711808],[2459565876494606882,11574427654092267680,18429010879589711808],[2459565876494606882,4539697694678990592,11574427654092267680,13889313184910721216],[2459565876494606882,6866968313454157644,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,17348130476094714048,18374966859414961920],[11574427654092267680,14757395258967641292,15983518966682279376,18374966859414961920],[2459565876494606882,11574427654092267680,14754017507706719424,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 29 [6655209861350693708,5502153787419964857,12819878125843872665,149]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[2518113565017252594,11574427654092267680,14757395258967641292,18374966859414961920],[723401728380766730,2459565876494606882,12297829382473034410,18429010879589711808],[2459565876494606882,5787213827046133840,17361641481138401520,18429010879589711808],[2459565876494606882,5787213827046133840,17307597460963651632,18374966859414961920],[7812738666512280684,12297829382473034410,17361641481138401520,18374966859414961920],[9160461419620106016,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,16105118012075466624,17361641481138401520],[12297829382473034410,13889313184910721216,17072280789786094828,18420003542893920160],[9982943851654580874,14757395258967641292,17361641481138401520,18420003542893920160],[6890612572280610720,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,15982393049595305420,17361641481138401520,18420003542893920160],[4548705031374782240,12297829382473034410,14757395258967641292,17361641481138401520],[6845575888801652480,11574427654092267680,12297829382473034410,14754017507706719424],[11574427654092267680,12297829382473034410,14757395258967641292,16123132685467049920],[6845575888801652480,12297829382473034410,12442509728149187756,14757395258967641292],[12297829382473034410,14757395258967641292,16123132685467049920,17361641481138401520],[11574427654092267680,14757395258967641292,16915778314696714944,18374966859414961920],[11574427654092267680,12541590431802895884,14757395258967641292,18374966859414961920],[11574427654092267680,13889313184910721216,15982393049595305420,18374966859414961920],[868082074056920076,11574427654092267680,15982393049595305420,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 11 [14635456344565592505,38329]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_4 : List (List Nat) := [[57421771435671756,11574427654092267680,15982393049595305420,17361641481138401520],[11574427654092267680,14757395258967641292,15982393049595305420,18442521884633399280],[11574427654092267680,15042252281972052160,15982393049595305420,18374966859414961920],[940140767623253260,11574427654092267680,15982393049595305420,18374966859414961920],[11574427654092267680,15982393049595305420,18442521884633399280],[11574427654092267680,14757395258967641292,15402545749803718080,18374966859414961920],[6704836252929907980,11574427654092267680,14757395258967641292,18374966859414961920],[6124988953138320640,11574427654092267680,14754017507706719424,14757395258967641292],[6124988953138320640,11574427654092267680,14754017507706719424],[11574427654092267680,14757395258967641292,16927600444109941482,18429010879589711808],[3038287259199220266,11574427654092267680,14757395258967641292,18429010879589711808],[12297829382473034410,13889313184910721216,17050888365133589664,18374966859414961920],[2497847057451721386,11574427654092267680,13889313184910721216,18374966859414961920],[3674993371882992384,11574427654092267680,12297829382473034410,14754017507706719424],[11574427654092267680,14754017507706719424,17215835218375274218,18374966859414961920],[2461817710668554794,11574427654092267680,14754017507706719424,18374966859414961920],[4539697694678990592,12297829382473034410,14612714913291487946,14757395258967641292],[723401728380766730,9847833801217706154,13889313184910721216,18374966859414961920],[12297829382473034410,15914838024376868060,17361641481138401520,18429010879589711808],[11719107999768421026,15982393049595305420,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_4 : LevelN true s6_T 3 s6_d_3_4 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 32 [12362883709860965273,3178216541844626329,1953255312364084139,1879963995]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_5 : List (List Nat) := [[12297829382473034410,15979015298334383552,15982393049595305420,17361641481138401520],[11596945995831746800,11719107999768421026,14757395258967641292,18374966859414961920],[12297829382473034410,14754017507706719424,15979015298334383552,17361641481138401520],[6701458501668986112,14757395258967641292,17361641481138401520,18420566501437407138],[6701458501668986112,11719107999768421026,15982393049595305420,17361641481138401520],[6701458501668986112,9280934547926319308,11719107999768421026,17361641481138401520],[6701458501668986112,11596945995831746800,11719107999768421026,14757395258967641292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3_5 : LevelN true s6_T 3 s6_d_3_5 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 3 [8137756]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ (s6_d_3_1 ++ s6_d_3_2)) ++ (s6_d_3_3 ++ (s6_d_3_4 ++ s6_d_3_5)))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 (LevelN_append s6_l_3_1 s6_l_3_2)) (LevelN_append s6_l_3_3 (LevelN_append s6_l_3_4 s6_l_3_5)))
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
theorem s6_n_3 : 107 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[9838263505978427528,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[2459565876494606882,8102099357864587376,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[3038287259199220266,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[8102099357864587376,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920],[9982943851654580874,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[8102099357864587376,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[8102099357864587376,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[723401728380766730,8102099357864587376,12297829382473034410,14757395258967641292,18374966859414961920],[8102099357864587376,12297829382473034410,14757395258967641292,17294086455919964160,18374966859414961920],[1080880403494997760,8102099357864587376,12297829382473034410,14757395258967641292,18374966859414961920],[7378697629483820646,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,17072280789786094828,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[6845575888801652480,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520],[9838263505978427528,11574427654092267680,12297829382473034410,13889313184910721216,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 22 [2211796796361638165,21392630460646673]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[9838263505978427528,12297829382473034410,14902075604643794638,17361641481138401520,18374966859414961920],[723401728380766730,9838263505978427528,12297829382473034410,13889313184910721216,18374966859414961920],[9838263505978427528,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14766965554206919918,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,17361641481138401520,18429010879589711808],[8391460049216894068,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13310591802206107832,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,13310591802206107832,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,13310591802206107832,17361641481138401520,18374966859414961920],[8594125124872206148,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[8594125124872206148,9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920],[1080880403494997760,9838263505978427528,12297829382473034410,17361641481138401520,18432388630850633676],[9838263505978427528,12297829382473034410,17348130476094714048,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,17307597460963651632,17361641481138401520,18374966859414961920],[12297829382473034410,13513256877861419912,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17908837185407744136,18374966859414961920],[768438411859724970,9838263505978427528,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,17361641481138401520,18216212550151634124,18374966859414961920],[8606510212828919664,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 18 [385819505041976064,8527921]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[3688504376926679856,9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920],[9869789184413698296,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[10342674360942759816,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14973571339666640844,17361641481138401520,18374966859414961920],[5642533481369980494,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,14757395258967641292,17216961135462248174,17361641481138401520,18420003542893920160],[6845575888801652480,11574427654092267680,14757395258967641292,17216961135462248174,17361641481138401520],[11574427654092267680,13889313184910721216,14757395258967641292,17216961135462248174,18374966859414961920],[868082074056920076,11574427654092267680,14757395258967641292,17216961135462248174,18374966859414961920],[11574427654092267680,14757395258967641292,17216961135462248174,18374966859414961920,18442521884633399280],[67555025218437360,11574427654092267680,14757395258967641292,17216961135462248174,18374966859414961920],[3327647950551526958,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18429010879589711808],[4539697694678990592,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520],[12297829382473034410,13889313184910721216,14757395258967641292,16204198715729174752,18374966859414961920],[11719107999768421026,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16348879061405328098,17361641481138401520,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[2516987647930278638,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,16204198715729174752,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 38 [8871189027699317761,2074754241285323564,70870987918850247,85584899558523154]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[1012762419733073422,12297829382473034410,14699973487531969536,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17159539364026576418,17361641481138401520,18374966859414961920],[57421771435671756,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[57421771435671756,1012762419733073422,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18438018216285503456],[2233819500556328704,12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520],[12297829382473034410,14757395258967641292,16204198715729174752,17294086455919964160,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[12297829382473034410,14757395258967641292,16141147358858633216,16204198715729174752,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18438018216285503456],[12297829382473034410,14757395258967641292,16204198715729174752,18438018216285503456],[63051356870541536,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[2233819500556328704,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[2233819500556328704,12297829382473034410,14757395258967641292,16204198715729174752],[1075813776603614958,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12295014589755599520,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14754017507706719424,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17213020425657839328,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 45 [14101900034405303348,2277801823773776908,13888753466089795763,14966248827977252558,275259726637]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[12297829382473034410,14757395258967641292,17153909778591706638,17361641481138401520,18374966859414961920],[11577242446809702570,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16208139425533583598,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17506321826814554866,18384537154654240546],[12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520,17506321826814554866],[2459565876494606882,11574427654092267680,14757395258967641292,17506321826814554866,18374966859414961920],[2459565876494606882,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18384537154654240546],[12297829382473034410,14757395258967641292,15046755950319947984,15924971278159633664,17361641481138401520],[2459565876494606882,11574427654092267680,14757395258967641292,15046755950319947984,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,15046755950319947984,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,15046755950319947984,18374966859414961920],[12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520,18384537154654240546],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18384537154654240546],[2459565876494606882,5787213827046133840,14757395258967641292,17361641481138401520,18384537154654240546],[2459565876494606882,12297829382473034410,13889313184910721216,17361641481138401520,18384537154654240546],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18384537154654240546],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 43 [872868565734138109,11876205384248120741,2243066376570254549,6184686141526659269,64731]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[57421771435671756,2459565876494606882,12297829382473034410,15924971278159633664,17361641481138401520],[2459565876494606882,11574427654092267680,14757395258967641292,15924971278159633664,17361641481138401520],[2459565876494606882,5787213827046133840,14757395258967641292,15924971278159633664,17361641481138401520],[2459565876494606882,12297829382473034410,13889313184910721216,15924971278159633664,17361641481138401520],[11574427654092267680,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[11574427654092267680,14757395258967641292,15924971278159633664,17361641481138401520],[723401728380766730,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[5787213827046133840,14757395258967641292,15924971278159633664,17361641481138401520],[12297829382473034410,13889313184910721216,14757395258967641292,15924971278159633664,17361641481138401520],[12297829382473034410,13889313184910721216,15924971278159633664,17361641481138401520],[868082074056920076,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[3472328296227680304,12297829382473034410,15924971278159633664,17361641481138401520],[2459565876494606882,12731870419501494448,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,5497853135693827148,12297829382473034410,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[2459565876494606882,6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[2459565876494606882,11574427654092267680,12297829382473034410,13889313184910721216,18374966859414961920],[2459565876494606882,11574427654092267680,17072280789786094828,17361641481138401520,18374966859414961920],[2459565876494606882,5497853135693827148,11574427654092267680,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18420003542893920160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 78 [7202979108778478877,9278479882582737739,5834729435241083384,13891419437786945672,1104276301186822384,9509086047370166515,11660886660373524986,1882312205323647263,17294683741156760052,580953308431057043]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[2459565876494606882,6845575888801652480,11574427654092267680,14757395258967641292,17361641481138401520],[2459565876494606882,11574427654092267680,13889313184910721216,14757395258967641292,18374966859414961920],[2459565876494606882,11574427654092267680,13889313184910721216,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,13889313184910721216,18374966859414961920],[868082074056920076,2459565876494606882,11574427654092267680,14757395258967641292,18374966859414961920],[2459565876494606882,3472328296227680304,11574427654092267680,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,2459565876494606882,11574427654092267680,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,14757395258967641292,18374966859414961920,18442521884633399280],[67555025218437360,2459565876494606882,11574427654092267680,14757395258967641292,18374966859414961920],[2459565876494606882,12297829382473034410,14178673876263027908,17361641481138401520,18374966859414961920],[723401728380766730,2459565876494606882,12297829382473034410,13889313184910721216,18374966859414961920],[2459565876494606882,8246779703540740722,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,5787213827046133840,13889313184910721216,17361641481138401520,18374966859414961920],[2459565876494606882,3472328296227680304,5787213827046133840,17361641481138401520,18374966859414961920],[2459565876494606882,5787213827046133840,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,2459565876494606882,5787213827046133840,17361641481138401520,18374966859414961920],[2459565876494606882,4957412933946328268,12297829382473034410,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14719114078010526788,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 71 [7886351367869167288,13699899429464837921,1081006802891383029,13598858410187526392,11465891650532839927,10461775042948139421,5904431274536956920,17296671544675120911,119927638002912]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := [[2459565876494606882,4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520],[2459565876494606882,12297829382473034410,16348879061405328098,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,16348879061405328098,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,13889313184910721216,17361641481138401520,18429010879589711808],[2459565876494606882,12297829382473034410,17361641481138401520,18429010879589711808],[2459565876494606882,4539697694678990592,12297829382473034410,13889313184910721216,17361641481138401520],[1080880403494997760,2459565876494606882,12297829382473034410,17361641481138401520,18432388630850633676],[2459565876494606882,12297829382473034410,17348130476094714048,17361641481138401520,18374966859414961920],[2459565876494606882,2516987647930278638,12297829382473034410,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,17307597460963651632,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17447774138291909154,18374966859414961920],[922126094231669964,2459565876494606882,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15983518966682279376,17361641481138401520,18374966859414961920],[2459565876494606882,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920],[2518113565017252594,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3396328892856938274,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,11577242446809702570,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,13892690936171643084,17361641481138401520,18374966859414961920],[12297829382473034410,12731870419501494448,14757395258967641292,18374966859414961920,18442521884633399280]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 65 [16280819473048474461,7203350485738733477,1135182842347631095,1701520303917082493,1400904189791498935,3680587630483929672,16]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := [[67555025218437360,12297829382473034410,12731870419501494448,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17601461820663854148,18374966859414961920],[768438411859724970,4919131752989213764,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13524516048731159472,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[3688504376926679856,4919131752989213764,12297829382473034410,17361641481138401520,18374966859414961920],[4968672104816067828,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5711777382218878788,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3038287259199220266,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18410996206198128512],[9151454082924314368,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[9259542123273814144,12297829382473034410,17072280789786094828,17361641481138401520,18374966859414961920],[9259542123273814144,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[6845575888801652480,9259542123273814144,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18420003542893920160],[6845575888801652480,12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520],[11574427654092267680,12297829382473034410,13889313184910721216,17072280789786094828,18374966859414961920],[12297829382473034410,13889313184910721216,17072280789786094828,17361641481138401520,18374966859414961920],[9982943851654580874,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18383974196110753568]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 22 [3437366089979531809,5849911187255393970,213807]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := [[11574427654092267680,12297829382473034410,14757395258967641292,16069088665292300032,17361641481138401520],[2314885530818453536,5497853135693827148,12297829382473034410,17361641481138401520,18374966859414961920],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[2314885530818453536,6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[5497853135693827148,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[5497853135693827148,6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[5497853135693827148,11574427654092267680,12297829382473034410,13889313184910721216,18374966859414961920],[3472328296227680304,5497853135693827148,12297829382473034410,17361641481138401520,18374966859414961920],[768438411859724970,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[5832250510525092080,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[11529390970613309440,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[11574427654092267680,12249977906276641280,14757395258967641292,17361641481138401520,18420003542893920160],[6124988953138320640,11574427654092267680,14757395258967641292,17361641481138401520,18420003542893920160],[11574427654092267680,12295014589755599520,14757395258967641292,17361641481138401520,18420003542893920160],[11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18420003542893920160],[868082074056920076,11574427654092267680,12297829382473034410,14757395258967641292,18420003542893920160],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18420003542893920160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 33 [5454969858208448308,9674909856022929259,1148682579734183747,5155827420008]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := [[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[11574427654092267680,12252792698994076170,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17316604797659443280,18374966859414961920],[45036683478958240,6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292,18442521884633399280],[67555025218437360,6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292],[6845575888801652480,11574427654092267680,11596945995831746800,12297829382473034410,14757395258967641292],[6845575888801652480,11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292],[868082074056920076,6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292],[6845575888801652480,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520],[3472328296227680304,6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,14757395258967641292,17207390840222969548,17361641481138401520,18374966859414961920],[11574427654092267680,12249977906276641280,13889313184910721216,14757395258967641292,18374966859414961920],[868082074056920076,11574427654092267680,12249977906276641280,14757395258967641292,18374966859414961920],[11574427654092267680,14757395258967641292,17361641481138401520,17699416607230588320,18374966859414961920],[11574427654092267680,14757395258967641292,15982393049595305420,17361641481138401520,18374966859414961920],[11574427654092267680,15982393049595305420,17361641481138401520,18374966859414961920],[6124988953138320640,11574427654092267680,13889313184910721216,14757395258967641292,18374966859414961920],[868082074056920076,6124988953138320640,11574427654092267680,14757395258967641292,18374966859414961920],[57421771435671756,6124988953138320640,11574427654092267680,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 52 [15272751159972146955,17563545488587845475,12718252646113157926,32361251184005876,8962999046007393343,6585721934641201913,425035364013]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := [[6124988953138320640,11574427654092267680,14757395258967641292,18442521884633399280],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[4539697694678990592,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,13889313184910721216,14757395258967641292,16927600444109941482,18374966859414961920],[3038287259199220266,11574427654092267680,13889313184910721216,14757395258967641292,18374966859414961920],[11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18429010879589711808],[11574427654092267680,12297829382473034410,14757395258967641292,18429010879589711808],[4539697694678990592,11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292],[11574427654092267680,12297829382473034410,13889313184910721216,14699973487531969536,18374966859414961920],[3674993371882992384,11574427654092267680,12297829382473034410,13889313184910721216,18374966859414961920],[11574427654092267680,12297829382473034410,12442509728149187756,14757395258967641292,18374966859414961920],[11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17050888365133589664,17361641481138401520,18374966859414961920],[2350914877601620128,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2497847057451721386,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[3526372316402430192,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[11565420317396476032,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6866968313454157644,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 73 [1012046539432610716,4271218048468214710,2268542845823191933,10055307546219182272,16621780806901482422,7328019864507440066,1388448957284224575,15006679088143471576,105]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := [[11595820078744772844,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11538398307309101088,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12259548201515919906,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,12943542831852598176,14757395258967641292,17361641481138401520,18374966859414961920],[9268549459969605792,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,13902824189954408688,14757395258967641292,18374966859414961920],[3674993371882992384,11574427654092267680,12297829382473034410,14757395258967641292,18442521884633399280],[6868094230541131600,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[11574427654092267680,12297829382473034410,14754017507706719424,14757395258967641292,18374966859414961920],[11574427654092267680,12297829382473034410,14754017507706719424,18374966859414961920],[11574427654092267680,12297829382473034410,14703351238792891404,14757395258967641292,18374966859414961920],[12297829382473034410,14468034567615334600,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,12297829382473034410,14468034567615334600,17361641481138401520,18374966859414961920],[12297829382473034410,14468034567615334600,17361641481138401520,18374966859414961920,18431262713763659720],[3963228146148325120,12297829382473034410,14468034567615334600,17361641481138401520,18374966859414961920],[3617008641903833650,12297829382473034410,14699973487531969536,17361641481138401520,18374966859414961920],[57421771435671756,3617008641903833650,12297829382473034410,17361641481138401520,18374966859414961920],[3617008641903833650,12297829382473034410,17361641481138401520,18374966859414961920,18389040823002136370],[3617008641903833650,12297829382473034410,14772032181098302720,17361641481138401520,18374966859414961920],[3673304496252531450,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 35 [6970739898305295408,7073983566481193787,17733798117764169023,775842]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18070969245931993800,18374966859414961920],[12297829382473034410,14757395258967641292,17307597460963651632,18085043209519168250,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18028747355170470450,18374966859414961920],[9847833801217706154,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[12297829382473034410,14482108531202509050,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14902075604643794638,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14178673876263027908,17361641481138401520,18374966859414961920],[723401728380766730,5832250510525092080,12297829382473034410,14757395258967641292,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17316604797659443280,18374966859414961920],[12297829382473034410,13889313184910721216,14612714913291487946,14757395258967641292,18374966859414961920],[723401728380766730,12297829382473034410,13889313184910721216,14757395258967641292,18429010879589711808],[723401728380766730,12297829382473034410,14757395258967641292,18429010879589711808],[723401728380766730,4539697694678990592,12297829382473034410,13889313184910721216,14757395258967641292],[723401728380766730,12297829382473034410,13889313184910721216,14699973487531969536,18374966859414961920],[723401728380766730,3674993371882992384,12297829382473034410,13889313184910721216,18374966859414961920],[12297829382473034410,14757395258967641292,14846905667382070794,17361641481138401520,18374966859414961920],[723401728380766730,3526372316402430192,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17709549861013353924,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920],[778571665642490574,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 23 [7547803320631467025,2489350373680877483,146391327]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := [[4254277713131092746,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,9847833801217706154,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,12297829382473034410,13902824189954408688,14757395258967641292,18374966859414961920],[723401728380766730,12297829382473034410,14703351238792891404,14757395258967641292,18374966859414961920],[12297829382473034410,13889313184910721216,15914838024376868060,17361641481138401520,18374966859414961920],[57421771435671756,12297829382473034410,15914838024376868060,17361641481138401520,18374966859414961920],[3472328296227680304,10127624197330734220,12297829382473034410,17361641481138401520,18374966859414961920],[10127624197330734220,12297829382473034410,17361641481138401520,18374966859414961920,18432388630850633676],[5787213827046133840,14757395258967641292,17207390840222969548,17361641481138401520,18374966859414961920],[3038287259199220266,5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[4539697694678990592,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520],[5787213827046133840,9982943851654580874,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15875430926332779600,17361641481138401520,18374966859414961920],[2497847057451721386,5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,12649678472152395660,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920],[5826620925090222300,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12259548201515919906,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17307597460963651632,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 10 [14776135571969348083,921360]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := [[8309268101867795280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[768438411859724970,5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12252792698994076170,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16195191379033383104,17361641481138401520,18374966859414961920],[12297829382473034410,12695841072718327856,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16915778314696714944,17361641481138401520,18374966859414961920],[6123863036051346684,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12153149036796881064,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,12541590431802895884,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13416428008381659696,14757395258967641292,17361641481138401520,18374966859414961920],[4551519824092217130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14699973487531969536,17361641481138401520,18422818335611355050],[3684563667122271010,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17339123139398922400,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18206079296368868520,18374966859414961920],[11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[12297829382473034410,14757395258967641292,17361641481138401520,17555862178641408930,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17339123139398922400,18374966859414961920],[9982943851654580874,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 21 [1301627231339279120,17502848180]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := [[12297829382473034410,14757395258967641292,14954993707731570570,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14699973487531969536,17361641481138401520,18422818335611355050],[3472328296227680304,12297829382473034410,14738254668489084040,17361641481138401520,18374966859414961920],[3490342969619263600,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13893816853258617040,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,3684563667122271010,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,13892690936171643084,14757395258967641292,17361641481138401520,18422818335611355050],[12297829382473034410,13889313184910721216,14766965554206919918,17361641481138401520,18374966859414961920],[12297829382473034410,13898320521606512864,14757395258967641292,17361641481138401520,18374966859414961920],[3508357643010846896,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14719114078010526788,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17316604797659443280,18229723555195321596,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17316604797659443280,18374966859414961920],[12297829382473034410,13901135314323947754,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18182435037542415444,18374966859414961920],[913681716079365294,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[3511172435728281786,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,9982943851654580874,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,15982393049595305420,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 13 [8444059283716691409,163]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := [[868082074056920076,12297829382473034410,15982393049595305420,17361641481138401520,18374966859414961920],[57421771435671756,12297829382473034410,15982393049595305420,17361641481138401520],[12297829382473034410,14757395258967641292,15042252281972052160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15982393049595305420,17361641481138401520,18442521884633399280],[12297829382473034410,15042252281972052160,15982393049595305420,17361641481138401520,18374966859414961920],[940140767623253260,12297829382473034410,15982393049595305420,17361641481138401520,18374966859414961920],[12297829382473034410,15982393049595305420,17361641481138401520,18442521884633399280],[8084084684473004080,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9857404096456984780,12297829382473034410,17361641481138401520,18229723555195321596,18374966859414961920],[3472328296227680304,9857404096456984780,12297829382473034410,17361641481138401520,18374966859414961920],[9857404096456984780,12297829382473034410,17361641481138401520,17941488780929988860,18374966859414961920],[8084084684473004080,9857404096456984780,12297829382473034410,17361641481138401520,18374966859414961920],[11596945995831746800,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920],[868082074056920076,11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[3472328296227680304,11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,18442521884633399280],[9277556796665397440,11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,17076784458133990652,18374966859414961920],[2319389199166349360,11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 52 [13127843119037906128,736117480722985229,8972005814672782285,1384710785413904252,244089808452702304]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_18 : List (List Nat) := [[5479838462302243852,11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,15402545749803718080,17361641481138401520,18374966859414961920],[12176793295623334140,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12153149036796881064,14757395258967641292,17361641481138401520,18374966859414961920],[6704836252929907980,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[8444378152304670000,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12295014589755599520,14757395258967641292,17361641481138401520],[6124988953138320640,12297829382473034410,14754017507706719424,14757395258967641292,17361641481138401520],[6124988953138320640,12297829382473034410,14754017507706719424,17361641481138401520],[12297829382473034410,14757395258967641292,16927600444109941482,17361641481138401520,18429010879589711808],[4539697694678990592,12297829382473034410,14757395258967641292,16927600444109941482,17361641481138401520],[3038287259199220266,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[3038287259199220266,4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[3472328296227680304,4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520],[9982943851654580874,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[3674993371882992384,12297829382473034410,13889313184910721216,17361641481138401520,18429010879589711808],[12153149036796881064,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_18 : LevelN true s6_T 4 s6_d_4_18 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 59 [82473339095154128,12988404265323965744,5700225151278436832,12806600627762999796,8917435919063789329,5584816566667]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_19 : List (List Nat) := [[4340410370284600380,12297829382473034410,14757395258967641292,18374966859414961920],[2497847057451721386,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[4543075445939912460,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17564306556793713600,18374966859414961920],[9847833801217706154,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,17361641481138401520,17564306556793713600,18374966859414961920],[12297829382473034410,13889313184910721216,17361641481138401520,18216212550151634124,18374966859414961920],[12297829382473034410,13889313184910721216,14770906264011328764,17361641481138401520,18374966859414961920],[3529750067663352060,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18172301783759649840,18374966859414961920],[12587190073825341102,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,12587190073825341102,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,12297829382473034410,14757395258967641292,17361641481138401520,18420566501437407138],[6701458501668986112,11719107999768421026,12297829382473034410,14757395258967641292,17361641481138401520],[11673508357745975808,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920,18420566501437407138],[11719107999768421026,14757395258967641292,17361641481138401520,18420566501437407138],[45599642022445218,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[6701458501668986112,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[6701458501668986112,11719107999768421026,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_19 : LevelN true s6_T 4 s6_d_4_19 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 37 [11942158565050786325,16482847801356857667,6121727657916898512,253679910696527]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_20 : List (List Nat) := [[11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[868082074056920076,9982943851654580874,12297829382473034410,14757395258967641292,18374966859414961920],[3472328296227680304,12297829382473034410,17361641481138401520,18172301783759649840,18374966859414961920],[2497847057451721386,3472328296227680304,12297829382473034410,17361641481138401520,18374966859414961920],[3472328296227680304,9847833801217706154,12297829382473034410,17361641481138401520,18374966859414961920],[922126094231669964,3472328296227680304,12297829382473034410,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14703351238792891404,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15010726603536781392,17361641481138401520,18374966859414961920],[9946914504871414282,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3732415143318664140,12297829382473034410,14757395258967641292,17361641481138401520],[5796221163741925488,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[732409065076558378,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5823243173829300432,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[759431075163933322,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[8093092021168795728,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3029279922503428618,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14754017507706719424,17361641481138401520],[12144141700101089416,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11683078652985254434,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_20 : LevelN true s6_T 4 s6_d_4_20 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 15 [13624544576305570130,13467]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_21 : List (List Nat) := [[9836011671804479616,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[12295014589755599520,14757395258967641292,17216398176918761196,17361641481138401520,18374966859414961920],[2459002917951119904,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[4921383587163161676,12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[2461817710668554794,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14754017507706719424,17215835218375274218,17361641481138401520,18374966859414961920],[2461817710668554794,12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920],[9838826464521914506,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,13527330841448594362,17361641481138401520,18374966859414961920],[3688504376926679856,9838826464521914506,12297829382473034410,17361641481138401520,18374966859414961920],[9847270842674219176,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2495595223277773474,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9982380893111093896,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3036035425025272354,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_21 : LevelN true s6_T 4 s6_d_4_21 := levelStep_fast (nl := 107) (nx := s6_x_3) (decHints s6_P 21 [4817957642905504900,73952863953947]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := ((((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ (s6_d_4_3 ++ s6_d_4_4))) ++ ((s6_d_4_5 ++ (s6_d_4_6 ++ s6_d_4_7)) ++ (s6_d_4_8 ++ (s6_d_4_9 ++ s6_d_4_10)))) ++ (((s6_d_4_11 ++ s6_d_4_12) ++ (s6_d_4_13 ++ (s6_d_4_14 ++ s6_d_4_15))) ++ ((s6_d_4_16 ++ (s6_d_4_17 ++ s6_d_4_18)) ++ (s6_d_4_19 ++ (s6_d_4_20 ++ s6_d_4_21)))))
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 (LevelN_append s6_l_4_3 s6_l_4_4))) (LevelN_append (LevelN_append s6_l_4_5 (LevelN_append s6_l_4_6 s6_l_4_7)) (LevelN_append s6_l_4_8 (LevelN_append s6_l_4_9 s6_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s6_l_4_11 s6_l_4_12) (LevelN_append s6_l_4_13 (LevelN_append s6_l_4_14 s6_l_4_15))) (LevelN_append (LevelN_append s6_l_4_16 (LevelN_append s6_l_4_17 s6_l_4_18)) (LevelN_append s6_l_4_19 (LevelN_append s6_l_4_20 s6_l_4_21)))))
def s6_x_4 := toC16 s6_d_4
set_option maxHeartbeats 0 in
theorem s6_n_4 : 434 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[2459565876494606882,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,9838263505978427528,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9259542123273814144,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,17940362863843014904,18374966859414961920],[8102099357864587376,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[8102099357864587376,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18413248040372076424],[8574984534393648896,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[9838263505978427528,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[3472328296227680304,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920,18432388630850633676]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 222 [1536009016898926512,12836666386261560337,414612723192841530,4689022441276011979,1367705793017884948,1306444115530042619,1278050656559842065,1996250982679101455,22822571399299150,17518754923097641249,13556393509414571841,4832381999229702352,2382686900599395537,12757871946953171217,18092457173862824735,13479555589027599709,5860044218220828091,17586480681724277559,1162113]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[57421771435671756,9838263505978427528,12297829382473034410,17361641481138401520,18374966859414961920],[3674993371882992384,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[57421771435671756,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920],[1012762419733073422,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17294086455919964160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2314885530818453536,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 236 [12795273071654146065,13497567065834329883,17730390322994167573,13475572862028038512,11464951978844586993,1445432056755908901,418658576928642033,15479014993232459791,13407183092976775447,15389065948288789196,1095521478855815465,16146214131794251644,4553145396662441233,18378947032388682826,1106150121395203890,18248311895593127771,16171901658056245014,17362485102641484533,17362875129225728546,15433554723438129986,17541239241923769079,4696148375934026306,6155384658522411057,1498863127313077]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,17506321826814554866,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15046755950319947984,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18384537154654240546],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[12297829382473034410,14757395258967641292,17361641481138401520,18384537154654240546],[2459565876494606882,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[12297829382473034410,14757395258967641292,15924971278159633664,17361641481138401520],[2459565876494606882,4919131752989213764,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,5787213827046133840,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[868082074056920076,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,3472328296227680304,12297829382473034410,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 324 [780054584294877989,17301193226724707509,3387252397831146418,4414992472582656028,17664513385944254323,15202980105123255698,13776470945339760175,6689257158990303741,16956403715009230564,6170764382260417877,13109156034490783036,4351872860104672606,11491484082273240911,15858614873410346840,2689019886370379024,7418929416144810514,2498819325805655919,15841608442319929362,17294287639420489613,5738985945105723318,16500432463268398331,18171795176690094530,2449970978927103761,73921318944059148,3887273976205892609,5986199565851956291,8786592305205431711,1248913261844558305,17141538169167740831,5734482480954706426,2879796829109613818,14782445296023451639,2736869297475615135,5766092906155914530,1510838074549]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[2459565876494606882,12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[57421771435671756,2459565876494606882,12297829382473034410,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,12731870419501494448,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[3472328296227680304,4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9259542123273814144,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 194 [231218204336409615,17800196543439368240,8580272287682690885,17812043782564086191,16086214886567129875,2473397033516618416,5401790331781165279,16497608429027778373,3780760238963186418,1234566863381202015,17714539182708442161,1526989721590692689,5223937725398102239,12614735387053462035,12616463963513741081,12662706828897108266,1555991127158527996,2315960760846188207,6148327551956690412,224462459392]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[2314885530818453536,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5497853135693827148,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5497853135693827148,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11529390970613309440,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18420003542893920160],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[12297829382473034410,14757395258967641292,17361641481138401520,18420003542893920160],[45036683478958240,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6845575888801652480,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[6845575888801652480,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,11574427654092267680,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[868082074056920076,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[3472328296227680304,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 319 [15051025616488850929,2314941189229428560,14409952793584405489,1445675344913829905,17825051058303856915,10805516440723275653,13019948717197752307,12732730698464471028,844139191215277040,13809725104961833803,826112233785678836,12722455919975249215,2953058665736238260,10804982139792082239,4581840596585973439,7740471759510407237,4268207325094542767,10320961079358193503,13289906179978516724,13165868046029112307,37702477661042934,9869714415056732738,5073744535507968648,3390630201295799074,9223409420396898544,10056491755215937280,17388425020113861775,10733589768681615667,363313955738740978,17314357871956546111,17973726410687090603,13542936918823161732,17445239200977177590,2477576975896682525,18108852011026609490,2447247905428049816,16076812150673233909,17478117224570549249,40955]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := [[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920,18442521884633399280],[67555025218437360,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[67555025218437360,11574427654092267680,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14468034567615334600,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14468034567615334600,17361641481138401520,18374966859414961920],[3617008641903833650,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3617008641903833650,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18432388630850633676],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14902075604643794638,17361641481138401520,18374966859414961920],[12297829382473034410,14178673876263027908,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 305 [18261973472337174324,17419956280160641036,18333929949622038572,17440256575395460040,289159401723662621,3690970589884182580,6968877661303280095,1287832637930483087,216245771409940260,6919270654900652895,15239044458250051062,4504767881995511,17375205332801888529,16145406318187999517,1287775582998893079,4832962733785751082,6562271452536627252,2158664727240905183,2172388827096544721,16118697466305310977,2157791570078684945,13915543552478216466,16087453735603805680,6049178816042129425,9232385559161467972,2400537759990292976,2311847587690194206,17794023119372169728,2157525699242557713,2819780184338743906,3608340800067]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := [[723401728380766730,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[723401728380766730,12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[723401728380766730,3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[67555025218437360,723401728380766730,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18374966859414961920],[10127624197330734220,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[67555025218437360,5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17207390840222969548,17361641481138401520,18374966859414961920],[4957412933946328268,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5832250510525092080,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 261 [9660936729272818,16112931816325730061,7851409958023842593,3752943106462457329,3593630772470423026,1383131829571025073,17668258084024494530,7142131022877975069,3593762552179963599,2158033530840818215,4850705248548771203,3175619447951986996,3593608624415453505,16070110159421251066,16073535155328830513,431555973180495921,95350692540985823,1303222759300547039,5819286094566474207,17528536433030803935,95734413077372709,3593718699634466288,13850893080241331993,10672950798876423168,5896134007848961072,17429989516345545732,1445673154262512669,11461682063743062545,3680937605835341244,14480696858837536]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := [[12249977906276641280,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[868082074056920076,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18422818335611355050],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18422818335611355050],[12297829382473034410,14738254668489084040,14757395258967641292,17361641481138401520,18374966859414961920],[3684563667122271010,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18422818335611355050],[12297829382473034410,14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14766965554206919918,17361641481138401520,18374966859414961920],[12297829382473034410,14719114078010526788,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17316604797659443280,17361641481138401520,18374966859414961920],[47851476196393130,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[47851476196393130,868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[47851476196393130,3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 250 [3696434539591376369,16073615479742258978,17553044881612673105,17366218998130484509,2158721615013033245,16069406923425067621,2159847514790180945,16068935053419152037,3729928622128823377,6092516865483256883,2256830157196103681,72059029930578708,95107963603067472,1593695806145502704,4842552890325152691,1517787704928068063,16438149986658885109,1370031984184927409,2621621942656032580,14184633565306683730,1373621396446515475,16080366559302148575,16102090456167630881,7052377815188260961,7052394304473264457,5431867929989685831,6146676678117678849,7052364757934170591,14]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := [[12297829382473034410,14757395258967641292,15982393049595305420,17361641481138401520,18374966859414961920],[12297829382473034410,15982393049595305420,17361641481138401520,18374966859414961920],[9857404096456984780,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9857404096456984780,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17721934948970067440,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11596945995831746800,12297829382473034410,14757395258967641292,18374966859414961920],[6124988953138320640,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[868082074056920076,6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[57421771435671756,6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18442521884633399280],[12297829382473034410,13889313184910721216,14757395258967641292,16927600444109941482,17361641481138401520,18374966859414961920],[3038287259199220266,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[3038287259199220266,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920,18429010879589711808]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 328 [2157224947091509728,14930896442462434806,3553871522876743481,17717314809335345631,14924424863433443101,72395377946342201,85904255569961233,3573357752532988176,2157689443526443313,2513041808816157111,1288062624321119712,2162628468988182869,18334681673016046047,16155320949958506269,4043654680056176113,6774315082403054047,17734595913610891747,16094234312029888289,9358200807467460721,1765937806711463414,2379903862862634752,407608686010069471,3168033790633047348,14939358359852004404,3764372189606518329,17776520711208399327,4674944836884448172,15572872226850229199,9358230075508601668,14632242247974264318,2157384612650750245,4916435479018148121,14767915820324876563,5841732967211281871,4913728626077553377,11461989990874046387,2717708596]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := [[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18429010879589711808],[12297829382473034410,14757395258967641292,17361641481138401520,18429010879589711808],[4539697694678990592,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[4539697694678990592,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520],[4539697694678990592,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,13889313184910721216,14757395258967641292,18229723555195321596,18374966859414961920],[12297829382473034410,13889313184910721216,14699973487531969536,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,13889313184910721216,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[67555025218437360,12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12153149036796881064,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[12587190073825341102,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11719107999768421026,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[868082074056920076,3472328296227680304,12297829382473034410,14757395258967641292,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 315 [1725178350972444145,17423566116426218431,2373956590912607049,14699343543402102303,16493059224803183499,1505350448292399889,1879149620355178266,17545761472833880543,11177317522596814811,11597083712114778897,17518432701621670015,1331128103468997041,17371827496850158097,1272213417836386589,1230082006217068818,5445379327067550538,3283651535604523347,5750862901017178386,2158142400050608708,2540585571810742761,6139605864125124898,10511252125537918754,1881927059754656295,2157542124218810385,4804737939403050,16088059230899151361,16077324749039154593,2160709533869928785,2157754301421789848,11664193421226139498,2387501134515936761,2174572174719966994,2382723197801929729,5882001422610940945,1362934775842116063,5397]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_10 : List (List Nat) := [[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[868082074056920076,3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,13455272147882261178,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,9982943851654580874,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[9982943851654580874,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18388477864458649392],[3472328296227680304,12297829382473034410,14757395258967641292,14916149568230969088,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14699973487531969536,17361641481138401520,18374966859414961920],[57421771435671756,3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,3674993371882992384,12297829382473034410,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[67555025218437360,3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[2497847057451721386,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3526372316402430192,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18432388630850633676],[12288259087233755784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676],[12297829382473034410,14757395258967641292,17348130476094714048,17361641481138401520,18374966859414961920],[12259548201515919906,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_10 : LevelN true s6_T 5 s6_d_5_10 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 261 [10511139615089533407,11664105460345200475,17676680993677054381,13835359464633596908,17312364071589463090,11664302137220773149,3108245928364291166,1350976393106792927,2501977239658345537,2603409382048969394,1953984662691226916,4916164637620314667,16092227070697886529,2494730315355079601,1239387115176533490,2158125559658184383,16068889594928684953,18154892116996789681,10020856905159684575,1382961539620664337,6125247865728148383,4846736608879046863,2254248648148120591,14918369337061361656,2442170567707794929,76995793932457028,2179912772566044432,5062573609809154267,56132]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_11 : List (List Nat) := [[12297829382473034410,14757395258967641292,17307597460963651632,17361641481138401520,18374966859414961920],[57421771435671756,3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520],[9847833801217706154,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13902824189954408688,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18442521884633399280],[768438411859724970,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18216212550151634124,18374966859414961920],[922126094231669964,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12295014589755599520,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12295014589755599520,14757395258967641292,17361641481138401520,18374966859414961920],[6147507294877799760,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14754017507706719424,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920],[12252792698994076170,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14770906264011328764,17361641481138401520,18374966859414961920],[12297829382473034410,14703351238792891404,14757395258967641292,17361641481138401520,18374966859414961920],[11577242446809702570,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14973571339666640844,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_11 : LevelN true s6_T 5 s6_d_5_11 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 407 [770642214415694111,1234304555478491615,12817017233255567684,4905318517925589270,5980810755914743025,2158127134754872821,2157291236718927817,4906163678201376971,11183936728733520689,13028706580880886579,4745419566605775945,17437977340693254627,2177844322823024480,10511125615977912079,2392036686059135838,3549154342455865601,2463797878751490337,14991109044895225169,2180272781045728498,2026040122859648011,3333193947059241439,3161560069324024783,1495721747157214238,17592205694238413553,1244138231047505949,15789044223574151699,2157812193395744241,1305342262561071697,368782461469017106,4545331672311930352,2158664864717534552,16293532943410656652,13885819351866945,17602954522616930819,5042094192706235421,16069295658071429684,1257381663665494977,1457791826133070113,3459805760460247330,2536567975494233907,2170823857998783987,211311272243]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_12 : List (List Nat) := [[12297829382473034410,13892690936171643084,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_12 : LevelN true s6_T 5 s6_d_5_12 := levelStep_fast (nl := 434) (nx := s6_x_4) (decHints s6_P 25 [7052487418955554561,2535829029477486898,12769]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := (((s6_d_5_0 ++ (s6_d_5_1 ++ s6_d_5_2)) ++ (s6_d_5_3 ++ (s6_d_5_4 ++ s6_d_5_5))) ++ ((s6_d_5_6 ++ (s6_d_5_7 ++ s6_d_5_8)) ++ ((s6_d_5_9 ++ s6_d_5_10) ++ (s6_d_5_11 ++ s6_d_5_12))))
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 (LevelN_append s6_l_5_1 s6_l_5_2)) (LevelN_append s6_l_5_3 (LevelN_append s6_l_5_4 s6_l_5_5))) (LevelN_append (LevelN_append s6_l_5_6 (LevelN_append s6_l_5_7 s6_l_5_8)) (LevelN_append (LevelN_append s6_l_5_9 s6_l_5_10) (LevelN_append s6_l_5_11 s6_l_5_12))))
def s6_x_5 := toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5 : 241 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[6124988953138320640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 241) (nx := s6_x_5) (decHints s6_P 929 [1323120475769727867,286894756264529074,13874481938564626112,2300246274928021259,15118829969388871443,6727822315127513332,1105140397686179552,16177479681758928723,17294948481895046945,18354340083050954576,2244244241122328737,13975958264365799931,16968315396564148037,17357419223459484128,3412003517094735008,18235005575064391504,1085124497719424480,3386726711430152448,491701681547116563,17367834836869509470,2518623179009781715,15433577491321259250,3400867530094375666,3432574778120353016,945612285421821755,851248237032645120,4544679783474330927,5705731217401576656,2945393601939465461,9940254141889245214,8572161360005143024,2450028566841008160,765368023029786735,16280666799895355904,2357336054792323616,18036798826842303599,968060626522989236,18014978062577408,15343804477642760240,11526118199139824096,3618064120439309819,3736284769637577539,12397213509424980771,59937294848475888,9154410251082007347,9162561210755866161,235385301285946867,3766190923628544687,288843923787285887,4949249572997448499,1080872366810219076,16155268859875593472,4866130048974171953,12745023070447878964,2441227035443404301,12400265011267759,6893589902356590083,3691121137450728181,16929271769535298175,11381148349769981871,18325084152269890289,4549227914045062919,16139790502292567026,3656672157515071696,3743123651994526655,4577336584180844529,3324834470719029028,17546017483018742111,2764997052766445415,4765430602006486911,2450517908571431202,2387511705532626111,17442493463100793154,12643843167908651537,6850413815829488155,7777804693271813675,6142685532290950031,18357707881049258995,17447015067396560177,4596759595236556790,10324768265982850034,14263613566678896469,17514235177829675794,3743890209628803346,3608002413294989743,2269752575978041567,17645969381325862031,1436771155671322433,13781934307554948463,3826078191249014856,15416741007785736847,4905620816666081524,2388105390191493136,15057539046668818676,3485686014953725455,1625546986256020548,3467266226538886211,17519885678479523632,17604522518991025067,6878669963506962294,4507872568184364888,859803443]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 241) (nx := s6_x_5) (decHints s6_P 178 [3473174093194661661,17645989487065447359,9867989587393770443,4561339600888546275,4836344071851062263,151418187033342788,4913957296007152162,2594600197987209012,5035642509710237486,11476385433282167874,17447564226324284483,5720963985809215264,16713777629542806055,2530498743723908898,2436203447740014626,1103930763314847522,3854856010787188983,4477479448537588275,3]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ s6_d_6_1)
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 s6_l_6_1)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 24 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 24) (nx := s6_x_6) (decHints s6_P 24 [3178639035888102267,14753809681759431931,1007699057305583309,19741]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)


end Bank126940

namespace Bank128517
def s7_T : Nat := 0x2c2c2c2c2c2c2c2c
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x8,0x20]
def s7_QM : List Nat := [0x1,0x2,0x10,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[0xcccccccccccccccc,0xe0e0e0e0e0e0e0e0],[0xdcdcdcdcdcdcdcdc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0],[0x2222222222222222,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0x5050505050505050,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s21_T : Nat := 0x23cc23cc23cc23cc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,8,9,13],[0,1,4,5,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x200,0x2000]
def s21_QM : List Nat := [0x1,0x2,0x10,0x20,0x400,0x800,0x1000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0xae0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)


end Bank128517

namespace Bank128077
def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s11_T : Nat := 7957419012188434030
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x1e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s14_T : Nat := 5398209473496632042
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,11,14],[0,2,4,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)


end Bank128077

namespace Bank127886
def s5_T : Nat := 0x6c6c6c6c6c6c6c6c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x4,0x8,0x20,0x40]
def s5_QM : List Nat := [0x1,0x2,0x10,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[0xa0a0a0a0a0a0a0a0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xa0a0a0a0a0a0a0a0,0xcccccccccccccccc],[0xa0a0a0a0a0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[0x5050505050505050,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s11_T : Nat := 0x3e3e3e3e3e3e3e3e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s11_QM : List Nat := [0x1,0x40,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[0xcccccccccccccccc,0xf2f2f2f2f2f2f2f2],[0xcececececececece,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[0xcccccccccccccccc,0xeeeeeeeeeeeeeeee,0xf0f0f0f0f0f0f0f0],[0x2222222222222222,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa],[0xa0a0a0a0a0a0a0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [0x10]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x6e6e6e6e6e6e6e6e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s12_QM : List Nat := [0x1,0x10,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xc4c4c4c4c4c4c4c4],[0xa2a2a2a2a2a2a2a2,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[0xa0a0a0a0a0a0a0a0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[0xa0a0a0a0a0a0a0a,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc],[0xc0c0c0c0c0c0c0c,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s26_T : Nat := 0x3cf83cf83cf83cf8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s26_B s12_B s12_L (by decide +kernel)
def s26_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(2,[(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,10,11,12,13],[0,1,2,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x100,0x200,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s26_d_2 : List (List Nat) := [[0xcc0ccc0ccc0ccc0c,0xf0f0f0f0f0f0f0f0,0xffaaffaaffaaffaa]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x4]) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcc0ccc0ccc0ccc0c,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 1 [0x3]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf000f000f000f000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0],[0xf000f000f000f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xf000f000f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 12 [0x126301212512]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 16 [0x7e00e122e12113e0,0x9873]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)


end Bank127886

namespace Bank127899
def s4_T : Nat := 0x3636363636363636
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x10,0x20]
def s4_QM : List Nat := [0x1,0x8,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[0xcccccccccccccccc,0xfafafafafafafafa]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfafafafafafafafa],[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa],[0xcccccccccccccccc,0xfafafafafafafafa],[0xa0a0a0a0a0a0a0a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0x5050505050505050,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0x0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s41_T : Nat := 0x3632363236323632
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s41_B s4_B s4_L (by decide +kernel)
def s41_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,4,5,9,10,12,13],[0,2,3,6,7,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x10,0x20,0x200,0x400,0x1000,0x2000]
def s41_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x800,0x4000,0x8000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x8e0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)


end Bank127899

namespace Bank128106
def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[17216961135462248174,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[12297829382473034410,17216961135462248174,17361641481138401520],[17216961135462248174,17361641481138401520],[2459565876494606882,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16]
def s5_QM : List Nat := [1,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[12297829382473034410,12731870419501494448],[16927600444109941482,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[12297829382473034410,17216961135462248174,17361641481138401520],[4919131752989213764,12297829382473034410,17361641481138401520],[12297829382473034410,13889313184910721216,17361641481138401520],[3472328296227680304,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[5497853135693827148,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[9838263505978427528,14757395258967641292,17361641481138401520],[4919131752989213764,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s13_T : Nat := 12442509728149187756
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128]
def s13_QM : List Nat := [1,2,16,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s16_T : Nat := 277538561939080154
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[2,1,3],false),(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false),(71777214294589695,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(1,[(1,0,1)]),(3,[]),(0,[]),(4,[]),(1,[(3,1,2)]),(0,[(2,0,1)]),(4,[(3,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,64,128,256,512]
def s16_QM : List Nat := [1,4,32,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,6,2,5,0,4,9,13,7,10,11,12,3,8,19,35],[14,15,16,17,18,20,23,24,30,31,32,33,34,38,21,22],[25,26,27,28,29,36,37,39,40,41,42,43,44]]
def s16_d_3 : List (List Nat) := [[70932776479359228,14757395258967641292,17361641481138401520,18422818335611355050],[14757395258967641292,17361641481138401520,18388477864458649392,18422818335611355050],[3684563667122271010,17361641481138401520,18384537154654240546,18422818335611355050],[1083695196212432650,3684563667122271010,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [4]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[1012762419733073422,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[66992066674950382,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,18085043209519168250,18229723555195321596,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,18085043209519168250,18374966859414961920],[3617008641903833650,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[70369817935872250,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,15914838024376868060,17361641481138401520,18374966859414961920],[12297829382473034410,15914838024376868060,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18397485201154441040],[5787213827046133840,12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920],[3684563667122271010,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3684563667122271010,12297829382473034410,17361641481138401520,18374966859414961920],[1083695196212432650,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18422818335611355050],[3472328296227680304,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[14738254668489084040,17361641481138401520,18374966859414961920,18422818335611355050],[3684563667122271010,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[3684563667122271010,17361641481138401520,18374966859414961920,18422818335611355050],[14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920,18422818335611355050],[1083695196212432650,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[47851476196393130,3472328296227680304,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,17361641481138401520,18229723555195321596,18374966859414961920,18432388630850633676],[12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445899635894321148],[70932776479359228,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18388477864458649392],[3472328296227680304,12297829382473034410,14757395258967641292,18374966859414961920,18442521884633399280],[1084258154755919628,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920,18442521884633399280],[3688504376926679856,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920,18442521884633399280],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,14770906264011328764,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 62 [1369687082972224288,12183389452634432576,4662426350327578177,7163703296399012388,1635]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 35 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[14757395258967641292,17361641481138401520,18374966859414961920,18422818335611355050],[47851476196393130,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 35) (nx := s16_x_4) (decHints s16_P 232 [2964775938319986688,8120027520637737505,2522603695309697827,83792682499083131,2314885531683528706,3076841604746580704,2068484012502033724,2168420282761745438,3160166957968007820,2314915127355630059,14065862396504955835,3697492684652089792,3698558977573239827,2179656466348452963,144417814781579569,18224999739159658690,2103218431356899597,77991778838712629]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 11 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 11) (nx := s16_x_5) (decHints s16_P 26 [7711771150533013648,12948151961059031857,26]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)


end Bank128106

namespace Bank128047
def s8_T : Nat := 7378697629483820646
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 17795682518166861558
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x1e0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s20_T : Nat := 16348879061405328098
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s31_T : Nat := 3182967604875373612
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s31_B s8_B s8_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1e0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17162354156744011308
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(2,0,1)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,9,10,11,13,14,15],[0,1,4,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,5,1,4,3,6,2]]
def s32_d_3 : List (List Nat) := [[0x2a2a2a2a2a2a2a2a,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff30ff30ff30ff30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[0x2222222222222222,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0x3030303030303030,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0xaaaaaaaaaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 8 [0x30214400]) s32_cfg (s32_l_3) s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 3 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 3) (nx := s32_x_4) (decHints s32_P 11 [0x7e216656e031e0]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)


end Bank128047

namespace Bank128201
def s10_T : Nat := 5208492444341520456
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64]
def s10_QM : List Nat := [2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[9838263505978427528,13889313184910721216],[868082074056920076,4919131752989213764]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
set_option maxHeartbeats 0 in
theorem s10_n_1 : 2 = s10_d_1.length := by decide +kernel
def s10_d_2 : List (List Nat) := [[9838263505978427528,14757395258967641292,17361641481138401520],[4919131752989213764,14757395258967641292,17361641481138401520],[12297829382473034410,13889313184910721216,14757395258967641292],[868082074056920076,12297829382473034410,14757395258967641292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [4112]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxHeartbeats 0 in
theorem s10_n_2 : 4 = s10_d_2.length := by decide +kernel
def s10_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6365935209750747224
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16]
def s11_QM : List Nat := [1,2,4,32,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 2 5 32 33 1023 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[12297829382473034410,17506321826814554866],[12153149036796881064,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
set_option maxHeartbeats 0 in
theorem s11_n_1 : 2 = s11_d_1.length := by decide +kernel
def s11_d_2 : List (List Nat) := [[9838263505978427528,12297829382473034410,17361641481138401520],[2459565876494606882,12297829382473034410,17361641481138401520],[12297829382473034410,17361641481138401520,18229723555195321596],[868082074056920076,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxHeartbeats 0 in
theorem s11_n_2 : 4 = s11_d_2.length := by decide +kernel
def s11_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s18_T : Nat := 3656978698491409088
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(2,0,1),(1,2,3)]),(1,[(1,1,2),(0,0,3)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,7,9,12],[0,1,2,3,4,5,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,128,512,4096]
def s18_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 12 12 2047 4 11 2048 8594130945 17592186044415 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,2,18,12,13,14,15,16,17,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s18_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18378344610675883788],[12297829382473034410,14757395258967641292,17361641481138401520,17510262536618963712],[12297829382473034410,14757395258967641292,18226345803934399728,18374966859414961920],[3526372316402430192,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920],[1084258154755919628,12297829382473034410,14757395258967641292,18374966859414961920],[57421771435671756,3674993371882992384,12297829382473034410,17361641481138401520],[12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [6923]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
theorem s18_n_3 : 9 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := [[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14699973487531969536,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 9) (nx := s18_x_3) (decHints s18_P 42 [93241888885910273,2378465232812310875,11208053923279235841,16]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 12 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 12) (nx := s18_x_4) (decHints s18_P 21 [8526494274335670528,875026950440]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)


end Bank128201

namespace Bank127621
def s23_T : Nat := 13599952493558414524
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,128]
def s23_QM : List Nat := [1,2,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,3,1]]
def s23_d_1 : List (List Nat) := [[5497853135693827148,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[9838263505978427528,14757395258967641292,17361641481138401520],[4919131752989213764,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [12321]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8305890350606873412
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,8,13,14],[0,3,5,10,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,256,8192,16384]
def s24_QM : List Nat := [1,8,32,1024,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 4 5 32 33825 1048575 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s26_T : Nat := 8320245574422459204
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,8,13,14,16,18,21,22,30],[0,3,5,10,15,23,26])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,256,8192,16384,65536,262144,2097152,4194304,1073741824]
def s26_QM : List Nat := [1,8,32,1024,32768,8388608,67108864]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2528]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)


end Bank127621

namespace Bank127672
def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0_d_2 : List (List Nat) := [[9838263505978427528,17216961135462248174,17361641481138401520],[12297829382473034410,14757395258967641292,17506321826814554866],[12297829382473034410,14757395258967641292,15046755950319947984],[12297829382473034410,14757395258967641292,17651002172490708212],[12297829382473034410,12731870419501494448,14757395258967641292],[12297829382473034410,17072280789786094828,17361641481138401520],[5497853135693827148,12297829382473034410,17361641481138401520],[12297829382473034410,14468034567615334600,17361641481138401520],[3617008641903833650,12297829382473034410,17361641481138401520],[723401728380766730,5787213827046133840,14757395258967641292],[14757395258967641292,16927600444109941482,17361641481138401520],[3038287259199220266,14757395258967641292,17361641481138401520],[12153149036796881064,14757395258967641292,17361641481138401520],[6076574518398440532,14757395258967641292,17361641481138401520],[868082074056920076,3472328296227680304,12297829382473034410]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520],[2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520],[4919131752989213764,12297829382473034410,14757395258967641292,17361641481138401520],[11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250],[723401728380766730,12297829382473034410,14757395258967641292,17361641481138401520],[5787213827046133840,12297829382473034410,14757395258967641292,17361641481138401520],[12297829382473034410,13889313184910721216,14757395258967641292,17361641481138401520],[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596],[868082074056920076,12297829382473034410,14757395258967641292,17361641481138401520],[3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[12297829382473034410,12731870419501494448],[16927600444109941482,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[12297829382473034410,17216961135462248174,17361641481138401520],[4919131752989213764,12297829382473034410,17361641481138401520],[12297829382473034410,13889313184910721216,17361641481138401520],[3472328296227680304,12297829382473034410,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s7_T : Nat := 137924843154309610
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(2,[(3,1,2)]),(1,[(0,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,256]
def s7_QM : List Nat := [1,4,16,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,2,0,6,9,11,12,4,5,7,8,13,14,17,3,16],[27,15,18,19,10,20,21,22,23,24,25,26,28]]
def s7_d_1 : List (List Nat) := [[18368774315436605162,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[13889313184910721216,18350759642045021866,18374966859414961920],[361419384918639876,17216961135462248174,18374966859414961920],[1229501458975559952,18085043209519168250,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [5]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[14757395258967641292,17361641481138401520,18350759642045021866,18374966859414961920],[14757395258967641292,18080539541171272426,18374966859414961920,18432388630850633676],[12297829382473034410,12659248767391674286,14757395258967641292,18374966859414961920],[361419384918639876,12297829382473034410,14757395258967641292,18374966859414961920],[1084258154755919628,12297829382473034410,17216961135462248174,18374966859414961920],[17215835218375274218,17361641481138401520,18374966859414961920,18442521884633399280],[12297829382473034410,13527330841448594362,17361641481138401520,18374966859414961920],[1229501458975559952,12297829382473034410,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,18085043209519168250,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 7 [2964612661]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 9 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[12297829382473034410,17361641481138401520,18229723555195321596,18374966859414961920,18432388630850633676],[12297829382473034410,14757395258967641292,18229723555195321596,18374966859414961920,18442521884633399280],[12297829382473034410,14757395258967641292,17361641481138401520,18158790778715962368,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445899635894321148],[70932776479359228,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[216176080698999552,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3674993371882992384,12297829382473034410,17361641481138401520,18374966859414961920,18432388630850633676],[12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432388630850633676],[1084258154755919628,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[1084258154755919628,12297829382473034410,14757395258967641292,18374966859414961920,18432388630850633676],[1084258154755919628,12297829382473034410,14757395258967641292,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,17577817561837401072,18374966859414961920],[12297829382473034410,14754017507706719424,17361641481138401520,18374966859414961920,18442521884633399280],[3688504376926679856,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920,18442521884633399280],[3688504376926679856,12297829382473034410,17361641481138401520,18374966859414961920],[1080880403494997760,12297829382473034410,14757395258967641292,18374966859414961920,18442521884633399280],[12297829382473034410,14757395258967641292,14973571339666640844,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 9) (nx := s7_x_3) (decHints s7_P 34 [7134619973286433024,1455985695757742147,292117248811]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 18 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676],[3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280],[1080880403494997760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 18) (nx := s7_x_4) (decHints s7_P 113 [1216036923886514491,13164497457368879328,1347105527995789684,1998112451199479851,1226312462965573665,2309943168355895320,18152622178629085481,3072018286757601292,4117535135150529,23300]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 5 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 5) (nx := s7_x_5) (decHints s7_P 13 [12689737136883192046,6]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s23_T : Nat := 8988138191974058
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,17,21),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,9,10,11,13,14,15,16,17,18,19,20],[0,2,4,6,8,12,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576]
def s23_QM : List Nat := [1,4,16,64,256,4096,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [7678]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)


end Bank127672

namespace Bank127577
def s0_T : Nat := 14612714913291487946
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s36_T : Nat := 10995706271387654296
def s36_R : List Nat := [0,1,2]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s36_s_0
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x1e0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s40_T : Nat := 6507237804165978702
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s40_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s40_B s3_B s3_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,4,[0,2,3],true),(3674993371882992384,3,[0,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  simp only [s40_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s40_s_0
  · exact s40_s_1
  · exact s40_s_2
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(2,2,0)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,6,9,11,12,14],[0,4,5,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := s40_t.mts.map (Nat.pow 2)
def s40_QM : List Nat := s40_t.xts.map (Nat.pow 2)
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,2,3,1,6,4,5]]
def s40_d_4 : List (List Nat) := [[0x5050505050505050,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00],[0x5500550055005500,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0],[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xff00ff00ff00ff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 6 [0x110200]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 3 = s40_d_4.length := rfl
def s40_d_5 : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 3) (nx := s40_x_4) (decHints s40_P 13 [0xbe061e01514102e3]) s40_cfg (s40_l_4) s40_n_4 rfl (by decide +kernel)
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 1 = s40_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)


end Bank127577

def targetPlain : Nat := 18085981178669363212

private theorem signedSlice {T G R E L d} (gl : LowN true R G L)
    (gb : baseOK G R E = true) (f : Row → Row) (flip : Bool)
    (dom : ∀ r, bit (f r) (W d) = true)
    (hav : supply true ((rootsW R).map observe) ((theInputs.map observe).map (restrictRows f)))
    (he : restrictRows f (observe (W T)) = observe (W G) ∨
      restrictRows f (observe (W T)) = inv (observe (W G))) :
    SliceProp true [0,1,2,3,4,5] T (d,L,[0,1,2,3,4,5],flip) := by
  have hp := observe_proper (baseOK_ok gb).2.2.2.2.2
  refine ⟨⟨f,rootsW R,dom,?_,?_,?_⟩, fun _ h => h⟩
  · intro a ha
    apply hav
    apply List.mem_map_of_mem
    exact List.mem_map_of_mem ha
  · rcases he with he | he
    · rwa [he]
    · rw [he]
      intro hc
      apply hp
      simpa only [inv_inv'] using inv_constant hc
  · intro q bank hr hv
    rcases he with he | he
    · exact gl q bank hr (he ▸ hv)
    · rw [he] at hv
      apply gl q bank hr
      simpa only [inv_inv'] using avail_inv rfl hv

private theorem rootKnown {R : List Nat} {v : Wire Row} {j : Nat} (flip : Bool) (hj : j ∈ R) (h : ∀ r, v r = (if flip then inv (observe (W (xN j))) else observe (W (xN j))) r) : Available true ((rootsW R).map observe) v := by
  rw [funext h]
  have a : Available true ((rootsW R).map observe) (observe (W (xN j))) := Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  cases flip
  · exact a
  · exact avail_inv rfl a
private theorem rootConst {R : List Nat} {v : Wire Row} (b : Bool) (h : ∀ r, v r = b) : Available true ((rootsW R).map observe) v := Or.inr (Or.inl ⟨b, funext h⟩)

namespace Map0
private def row (y : Row) : Row := ([4, 5, 0, 1, 12, 13, 8, 9, 36, 37, 32, 33, 44, 45, 40, 41, 4, 5, 0, 1, 12, 13, 8, 9, 36, 37, 32, 33, 44, 45, 40, 41, 4, 5, 0, 1, 12, 13, 8, 9, 36, 37, 32, 33, 44, 45, 40, 41, 4, 5, 0, 1, 12, 13, 8, 9, 36, 37, 32, 33, 44, 45, 40, 41] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127986.s18_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (56294136361779,6,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank127986.s18_L Bank127986.s18_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map0
namespace Map1
private def row (y : Row) : Row := ([51, 19, 59, 27, 55, 23, 63, 31, 35, 3, 43, 11, 39, 7, 47, 15, 51, 19, 59, 27, 55, 23, 63, 31, 35, 3, 43, 11, 39, 7, 47, 15, 51, 19, 59, 27, 55, 23, 63, 31, 35, 3, 43, 11, 39, 7, 47, 15, 51, 19, 59, 27, 55, 23, 63, 31, 35, 3, 43, 11, 39, 7, 47, 15] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank129435.s25_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootConst true (by decide +kernel)
  · exact rootConst true (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (9838263505978427528,6,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank129435.s25_L Bank129435.s25_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map1
namespace Map2
private def row (y : Row) : Row := ([61, 62, 21, 22, 57, 58, 17, 18, 45, 46, 5, 6, 41, 42, 1, 2, 61, 62, 21, 22, 57, 58, 17, 18, 45, 46, 5, 6, 41, 42, 1, 2, 61, 62, 21, 22, 57, 58, 17, 18, 45, 46, 5, 6, 41, 42, 1, 2, 61, 62, 21, 22, 57, 58, 17, 18, 45, 46, 5, 6, 41, 42, 1, 2] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank126940.s6_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (7349986742061367398,8,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank126940.s6_L Bank126940.s6_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map2
namespace Map3
private def row (y : Row) : Row := ([21, 20, 7, 6, 53, 52, 39, 38, 17, 16, 3, 2, 49, 48, 35, 34, 21, 20, 7, 6, 53, 52, 39, 38, 17, 16, 3, 2, 49, 48, 35, 34, 21, 20, 7, 6, 53, 52, 39, 38, 17, 16, 3, 2, 49, 48, 35, 34, 21, 20, 7, 6, 53, 52, 39, 38, 17, 16, 3, 2, 49, 48, 35, 34] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128517.s21_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (14356099988914380,5,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank128517.s21_L Bank128517.s21_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map3
namespace Map4
private def row (y : Row) : Row := ([56, 60, 58, 62, 48, 52, 50, 54, 40, 44, 42, 46, 32, 36, 34, 38, 56, 60, 58, 62, 48, 52, 50, 54, 40, 44, 42, 46, 32, 36, 34, 38, 56, 60, 58, 62, 48, 52, 50, 54, 40, 44, 42, 46, 32, 36, 34, 38, 56, 60, 58, 62, 48, 52, 50, 54, 40, 44, 42, 46, 32, 36, 34, 38] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128077.s14_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootConst true (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (6148914689804861440,5,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank128077.s14_L Bank128077.s14_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map4
namespace Map5
private def row (y : Row) : Row := ([51, 49, 50, 48, 39, 37, 38, 36, 59, 57, 58, 56, 47, 45, 46, 44, 51, 49, 50, 48, 39, 37, 38, 36, 59, 57, 58, 56, 47, 45, 46, 44, 51, 49, 50, 48, 39, 37, 38, 36, 59, 57, 58, 56, 47, 45, 46, 44, 51, 49, 50, 48, 39, 37, 38, 36, 59, 57, 58, 56, 47, 45, 46, 44] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127886.s26_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootConst true (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (1085350948802396160,6,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank127886.s26_L Bank127886.s26_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map5
namespace Map6
private def row (y : Row) : Row := ([49, 48, 61, 60, 17, 16, 29, 28, 33, 32, 45, 44, 1, 0, 13, 12, 49, 48, 61, 60, 17, 16, 29, 28, 33, 32, 45, 44, 1, 0, 13, 12, 49, 48, 61, 60, 17, 16, 29, 28, 33, 32, 45, 44, 1, 0, 13, 12, 49, 48, 61, 60, 17, 16, 29, 28, 33, 32, 45, 44, 1, 0, 13, 12] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127899.s41_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (3459661728999223299,5,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank127899.s41_L Bank127899.s41_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map6
namespace Map7
private def row (y : Row) : Row := ([34, 42, 35, 43, 38, 46, 39, 47, 48, 56, 49, 57, 52, 60, 53, 61, 34, 42, 35, 43, 38, 46, 39, 47, 48, 56, 49, 57, 52, 60, 53, 61, 34, 42, 35, 43, 38, 46, 39, 47, 48, 56, 49, 57, 52, 60, 53, 61, 34, 42, 35, 43, 38, 46, 39, 47, 48, 56, 49, 57, 52, 60, 53, 61] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128106.s16_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootConst true (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (3689517696291962880,7,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank128106.s16_L Bank128106.s16_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map7
namespace Map8
private def row (y : Row) : Row := ([9, 41, 12, 44, 1, 33, 4, 36, 25, 57, 28, 60, 17, 49, 20, 52, 9, 41, 12, 44, 1, 33, 4, 36, 25, 57, 28, 60, 17, 49, 20, 52, 9, 41, 12, 44, 1, 33, 4, 36, 25, 57, 28, 60, 17, 49, 20, 52, 9, 41, 12, 44, 1, 33, 4, 36, 25, 57, 28, 60, 17, 49, 20, 52] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128047.s32_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (1302123111085380114,6,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank128047.s32_L Bank128047.s32_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map8
namespace Map9
private def row (y : Row) : Row := ([51, 50, 55, 54, 3, 2, 7, 6, 59, 58, 63, 62, 11, 10, 15, 14, 51, 50, 55, 54, 3, 2, 7, 6, 59, 58, 63, 62, 11, 10, 15, 14, 51, 50, 55, 54, 3, 2, 7, 6, 59, 58, 63, 62, 11, 10, 15, 14, 51, 50, 55, 54, 3, 2, 7, 6, 59, 58, 63, 62, 11, 10, 15, 14] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128201.s18_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootConst true (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (14757170078986325196,6,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank128201.s18_L Bank128201.s18_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map9
namespace Map10
private def row (y : Row) : Row := ([61, 31, 52, 22, 57, 27, 48, 18, 45, 15, 36, 6, 41, 11, 32, 2, 61, 31, 52, 22, 57, 27, 48, 18, 45, 15, 36, 6, 41, 11, 32, 2, 61, 31, 52, 22, 57, 27, 48, 18, 45, 15, 36, 6, 41, 11, 32, 2, 61, 31, 52, 22, 57, 27, 48, 18, 45, 15, 36, 6, 41, 11, 32, 2] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank126940.s6_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (2454780730589612100,8,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank126940.s6_L Bank126940.s6_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map10
namespace Map11
private def row (y : Row) : Row := ([35, 43, 39, 47, 50, 58, 54, 62, 33, 41, 37, 45, 48, 56, 52, 60, 35, 43, 39, 47, 50, 58, 54, 62, 33, 41, 37, 45, 48, 56, 52, 60, 35, 43, 39, 47, 50, 58, 54, 62, 33, 41, 37, 45, 48, 56, 52, 60, 35, 43, 39, 47, 50, 58, 54, 62, 33, 41, 37, 45, 48, 56, 52, 60] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank129435.s24_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootConst true (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (6149008513365442560,5,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank129435.s24_L Bank129435.s24_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map11
namespace Map12
private def row (y : Row) : Row := ([2, 18, 38, 54, 3, 19, 39, 55, 10, 26, 46, 62, 11, 27, 47, 63, 0, 16, 36, 52, 1, 17, 37, 53, 8, 24, 44, 60, 9, 25, 45, 61, 2, 18, 38, 54, 3, 19, 39, 55, 10, 26, 46, 62, 11, 27, 47, 63, 0, 16, 36, 52, 1, 17, 37, 53, 8, 24, 44, 60, 9, 25, 45, 61] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127621.s26_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 4) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (17361641477348724495,6,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank127621.s26_L Bank127621.s26_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map12
namespace Map13
private def row (y : Row) : Row := ([40, 41, 12, 13, 32, 33, 4, 5, 56, 57, 28, 29, 48, 49, 20, 21, 40, 41, 12, 13, 32, 33, 4, 5, 56, 57, 28, 29, 48, 49, 20, 21, 40, 41, 12, 13, 32, 33, 4, 5, 56, 57, 28, 29, 48, 49, 20, 21, 40, 41, 12, 13, 32, 33, 4, 5, 56, 57, 28, 29, 48, 49, 20, 21] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128047.s32_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (217020519272165424,6,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank128047.s32_L Bank128047.s32_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map13
namespace Map14
private def row (y : Row) : Row := ([24, 60, 26, 62, 17, 53, 19, 55, 8, 44, 10, 46, 1, 37, 3, 39, 24, 60, 26, 62, 17, 53, 19, 55, 8, 44, 10, 46, 1, 37, 3, 39, 24, 60, 26, 62, 17, 53, 19, 55, 8, 44, 10, 46, 1, 37, 3, 39, 24, 60, 26, 62, 17, 53, 19, 55, 8, 44, 10, 46, 1, 37, 3, 39] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128077.s14_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (5809732167517472010,5,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank128077.s14_L Bank128077.s14_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map14
namespace Map15
private def row (y : Row) : Row := ([39, 54, 7, 22, 37, 52, 5, 20, 47, 62, 15, 30, 45, 60, 13, 28, 35, 50, 3, 18, 33, 48, 1, 16, 43, 58, 11, 26, 41, 56, 9, 24, 39, 54, 7, 22, 37, 52, 5, 20, 47, 62, 15, 30, 45, 60, 13, 28, 35, 50, 3, 18, 33, 48, 1, 16, 43, 58, 11, 26, 41, 56, 9, 24] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127672.s23_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 4) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (6149008514797120170,8,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank127672.s23_L Bank127672.s23_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map15
namespace Map16
private def row (y : Row) : Row := ([24, 26, 48, 50, 28, 30, 52, 54, 9, 11, 33, 35, 13, 15, 37, 39, 24, 26, 48, 50, 28, 30, 52, 54, 9, 11, 33, 35, 13, 15, 37, 39, 24, 26, 48, 50, 28, 30, 52, 54, 9, 11, 33, 35, 13, 15, 37, 39, 24, 26, 48, 50, 28, 30, 52, 54, 9, 11, 33, 35, 13, 15, 37, 39] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127886.s26_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (23926104590952960,6,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank127886.s26_L Bank127886.s26_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map16
namespace Map17
private def row (y : Row) : Row := ([56, 57, 28, 29, 32, 33, 4, 5, 58, 59, 30, 31, 34, 35, 6, 7, 56, 57, 28, 29, 32, 33, 4, 5, 58, 59, 30, 31, 34, 35, 6, 7, 56, 57, 28, 29, 32, 33, 4, 5, 58, 59, 30, 31, 34, 35, 6, 7, 56, 57, 28, 29, 32, 33, 4, 5, 58, 59, 30, 31, 34, 35, 6, 7] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank129435.s24_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (1080863979019960560,5,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank129435.s24_L Bank129435.s24_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map17
namespace Map18
private def row (y : Row) : Row := ([33, 37, 32, 36, 57, 61, 56, 60, 3, 7, 2, 6, 27, 31, 26, 30, 33, 37, 32, 36, 57, 61, 56, 60, 3, 7, 2, 6, 27, 31, 26, 30, 33, 37, 32, 36, 57, 61, 56, 60, 3, 7, 2, 6, 27, 31, 26, 30, 33, 37, 32, 36, 57, 61, 56, 60, 3, 7, 2, 6, 27, 31, 26, 30] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank127577.s40_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootKnown (j := 1) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (3674937518400209100,6,[0,1,2,3,4,5],true) := by
  apply signedSlice Bank127577.s40_L Bank127577.s40_B row
  · decide +kernel
  · exact found
  · apply Or.inr
    funext r
    revert r
    decide +kernel
end Map18
namespace Map19
private def row (y : Row) : Row := ([24, 28, 26, 30, 16, 20, 18, 22, 8, 12, 10, 14, 0, 4, 2, 6, 24, 28, 26, 30, 16, 20, 18, 22, 8, 12, 10, 14, 0, 4, 2, 6, 24, 28, 26, 30, 16, 20, 18, 22, 8, 12, 10, 14, 0, 4, 2, 6, 24, 28, 26, 30, 16, 20, 18, 22, 8, 12, 10, 14, 0, 4, 2, 6] : List (Fin 64)).getD y.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem found : supply true ((rootsW Bank128077.s14_R).map observe) ((theInputs.map observe).map (restrictRows row)) := by
  intro wire hw
  change wire ∈ [restrictRows row (observe (W (xN 0))),restrictRows row (observe (W (xN 1))),restrictRows row (observe (W (xN 2))),restrictRows row (observe (W (xN 3))),restrictRows row (observe (W (xN 4))),restrictRows row (observe (W (xN 5)))] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootConst false (by decide +kernel)
  · exact rootKnown (j := 1) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 0) false (by decide) (by decide +kernel)
  · exact rootKnown (j := 2) true (by decide) (by decide +kernel)
  · exact rootKnown (j := 3) true (by decide) (by decide +kernel)
  · exact rootConst false (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert : SliceProp true [0,1,2,3,4,5] targetPlain (1431655765,5,[0,1,2,3,4,5],false) := by
  apply signedSlice Bank128077.s14_L Bank128077.s14_B row
  · decide +kernel
  · exact found
  · apply Or.inl
    funext r
    revert r
    decide +kernel
end Map19
private def slices : List SliceD := [(56294136361779,6,[0,1,2,3,4,5],false),(9838263505978427528,6,[0,1,2,3,4,5],true),(7349986742061367398,8,[0,1,2,3,4,5],true),(14356099988914380,5,[0,1,2,3,4,5],true),(6148914689804861440,5,[0,1,2,3,4,5],false),(1085350948802396160,6,[0,1,2,3,4,5],true),(3459661728999223299,5,[0,1,2,3,4,5],true),(3689517696291962880,7,[0,1,2,3,4,5],true),(1302123111085380114,6,[0,1,2,3,4,5],false),(14757170078986325196,6,[0,1,2,3,4,5],true),(2454780730589612100,8,[0,1,2,3,4,5],true),(6149008513365442560,5,[0,1,2,3,4,5],true),(17361641477348724495,6,[0,1,2,3,4,5],true),(217020519272165424,6,[0,1,2,3,4,5],false),(5809732167517472010,5,[0,1,2,3,4,5],false),(6149008514797120170,8,[0,1,2,3,4,5],false),(23926104590952960,6,[0,1,2,3,4,5],false),(1080863979019960560,5,[0,1,2,3,4,5],false),(3674937518400209100,6,[0,1,2,3,4,5],true),(1431655765,5,[0,1,2,3,4,5],false)]
private theorem certified : ∀ s ∈ slices, SliceProp true [0,1,2,3,4,5] targetPlain s := by
  simp only [slices, List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true]
  exact ⟨Map0.cert,Map1.cert,Map2.cert,Map3.cert,Map4.cert,Map5.cert,Map6.cert,Map7.cert,Map8.cert,Map9.cert,Map10.cert,Map11.cert,Map12.cert,Map13.cert,Map14.cert,Map15.cert,Map16.cert,Map17.cert,Map18.cert,Map19.cert,trivial⟩

private def recipes : List (Nat × List (Nat × Nat × Nat)) := [(3,[(0, 0, 5)]),(3,[]),(1,[]),(6,[(0, 0, 5)]),(4,[]),(6,[]),(0,[(0, 0, 5)]),(1,[(1, 2, 3)]),(0,[(0, 0, 5), (1, 2, 6)]),(0,[]),(4,[(1, 2, 3)]),(0,[(0, 0, 5), (2, 3, 6)]),(1,[(0, 2, 3)]),(0,[(0, 0, 5), (2, 2, 6)]),(1,[(2, 2, 3)]),(0,[(1, 2, 3)]),(4,[(2, 2, 3)]),(3,[(0, 0, 5), (1, 2, 6)]),(1,[(3, 2, 3)]),(0,[(0, 0, 5), (1, 2, 3)]),(0,[(0, 2, 3)]),(0,[(0, 0, 5), (2, 2, 3), (1, 6, 7)]),(0,[(2, 2, 3)]),(5,[]),(2,[]),(0,[(3, 2, 3)]),(0,[(0, 0, 5), (0, 2, 3)]),(1,[(1, 2, 3), (3, 4, 6)]),(2,[(1, 2, 3)]),(0,[(0, 0, 5), (2, 2, 3)]),(4,[(0, 2, 3)]),(1,[(2, 2, 5)]),(1,[(1, 2, 5)]),(4,[(1, 3, 4)]),(2,[(2, 2, 3)]),(7,[(3, 2, 3)]),(5,[(1, 2, 3)]),(1,[(3, 2, 3), (1, 2, 3)]),(0,[(0, 0, 5), (2, 3, 6), (1, 2, 3)]),(7,[]),(1,[(2, 2, 3), (1, 5, 6)]),(0,[(0, 0, 5), (1, 2, 6), (2, 3, 6)]),(0,[(0, 0, 5), (3, 2, 3)]),(11,[]),(7,[(0, 2, 3)]),(1,[(0, 2, 3), (1, 2, 3)]),(13,[(2, 2, 3)]),(6,[(0, 0, 5), (1, 2, 6)]),(0,[(0, 0, 5), (2, 2, 6), (1, 2, 6)]),(4,[(3, 2, 3)]),(7,[(1, 2, 3)]),(0,[(0, 0, 5), (1, 2, 6), (3, 3, 7)]),(0,[(0, 0, 5), (1, 2, 6), (1, 3, 7)]),(1,[(2, 3, 5)]),(13,[(1, 2, 3)]),(1,[(2, 3, 5), (1, 4, 6)]),(2,[(1, 2, 3), (3, 4, 6)]),(6,[(0, 0, 5), (2, 2, 6)]),(0,[(0, 0, 5), (1, 2, 3), (3, 6, 7)]),(2,[(0, 2, 3)]),(5,[(1, 0, 2)]),(13,[]),(14,[]),(5,[(0, 2, 3)]),(0,[(3, 2, 3), (1, 2, 3)]),(1,[(2, 2, 5), (1, 2, 5)]),(1,[(1, 2, 5), (3, 4, 6)]),(0,[(0, 0, 5), (2, 3, 6), (2, 2, 7)]),(0,[(0, 0, 5), (0, 2, 3), (1, 6, 7)]),(2,[(3, 2, 3)]),(5,[(2, 2, 3)]),(0,[(0, 2, 3), (1, 2, 3)]),(1,[(2, 2, 5), (1, 3, 6)]),(1,[(1, 2, 3), (3, 5, 6)]),(2,[(3, 2, 3), (1, 2, 3)]),(0,[(0, 0, 5), (1, 2, 6), (1, 2, 3)]),(5,[(3, 0, 2)]),(5,[(3, 0, 3)]),(8,[(3, 0, 3)]),(8,[(0, 0, 3)]),(1,[(1, 2, 5), (3, 3, 6)]),(1,[(1, 2, 5), (1, 3, 6)]),(1,[(2, 3, 5), (1, 4, 6), (1, 2, 3)]),(1,[(2, 2, 3), (1, 5, 6), (3, 4, 7)]),(4,[(2, 2, 4)]),(7,[(2, 2, 3)]),(9,[(1, 2, 3)]),(10,[(1, 0, 2)]),(1,[(2, 2, 5), (2, 2, 3)]),(1,[(2, 2, 5), (1, 2, 3)]),(1,[(1, 2, 5), (1, 2, 3)]),(1,[(1, 2, 5), (2, 3, 5)]),(1,[(2, 3, 5), (1, 2, 3)]),(2,[(0, 2, 3), (1, 2, 3)]),(0,[(0, 0, 5), (2, 2, 6), (1, 3, 7)]),(0,[(0, 0, 5), (2, 2, 6), (1, 2, 3)]),(1,[(1, 2, 5), (2, 3, 5), (1, 4, 7)]),(10,[]),(5,[(3, 2, 3)]),(6,[(2, 2, 4)]),(11,[(1, 2, 3)]),(16,[(2, 0, 3)]),(1,[(1, 2, 5), (2, 2, 3)]),(1,[(2, 3, 5), (2, 2, 6)]),(1,[(2, 3, 5), (1, 2, 6)]),(1,[(0, 2, 3), (1, 5, 6)]),(1,[(3, 2, 3), (1, 5, 6)]),(5,[(2, 2, 3), (1, 0, 6)]),(6,[(0, 0, 5), (2, 2, 4)]),(10,[(1, 0, 2), (3, 4, 6)]),(0,[(0, 0, 5), (2, 3, 6), (1, 2, 7)]),(0,[(0, 0, 5), (3, 2, 3), (1, 6, 7)]),(2,[(0, 0, 3), (2, 2, 6), (1, 2, 3)]),(9,[]),(12,[]),(2,[(0, 0, 3)]),(9,[(0, 2, 3)]),(9,[(3, 2, 3)]),(9,[(2, 2, 3)]),(10,[(2, 0, 2)]),(10,[(3, 0, 2)]),(12,[(2, 2, 3)]),(12,[(1, 2, 3)]),(2,[(0, 0, 3), (1, 2, 3)]),(5,[(3, 0, 3), (2, 2, 6)]),(5,[(1, 0, 2), (3, 0, 3)]),(5,[(3, 0, 3), (1, 2, 3)]),(5,[(0, 2, 3), (1, 2, 3)]),(5,[(3, 2, 3), (1, 2, 3)]),(6,[(0, 0, 5), (3, 4, 6)]),(7,[(0, 2, 3), (1, 2, 3)]),(7,[(3, 2, 3), (1, 2, 3)]),(8,[(3, 0, 3), (2, 0, 3)]),(8,[(2, 0, 3), (1, 4, 6)]),(9,[(0, 2, 3), (1, 2, 3)]),(9,[(3, 2, 3), (1, 2, 3)]),(0,[(0, 0, 5), (2, 2, 6), (2, 2, 3)]),(0,[(0, 0, 5), (1, 2, 6), (2, 2, 3)]),(8,[]),(17,[]),(3,[(0, 1, 2)]),(7,[(3, 0, 2)]),(7,[(1, 0, 2)]),(8,[(2, 0, 3)]),(8,[(1, 0, 3)]),(12,[(0, 2, 3)]),(12,[(3, 2, 3)]),(13,[(3, 2, 3)]),(17,[(1, 2, 3)]),(2,[(0, 0, 3), (2, 2, 6)]),(2,[(0, 0, 3), (1, 2, 6)]),(3,[(0, 0, 5), (2, 2, 6)]),(7,[(3, 0, 2), (1, 0, 2)]),(8,[(0, 0, 3), (2, 0, 3)]),(10,[(2, 0, 2), (1, 0, 2)]),(0,[(0, 0, 5), (3, 2, 3), (1, 2, 3)]),(2,[(0, 0, 3), (1, 2, 6), (1, 2, 3)]),(2,[(0, 0, 3), (2, 2, 3), (1, 6, 7)]),(15,[]),(19,[]),(10,[(0, 0, 2)]),(11,[(1, 0, 2)]),(11,[(2, 2, 3)]),(14,[(0, 0, 2)]),(14,[(2, 0, 4)]),(15,[(1, 2, 3)]),(15,[(0, 2, 3)]),(15,[(3, 2, 3)]),(15,[(2, 2, 3)]),(16,[(1, 2, 3)]),(2,[(0, 0, 3), (2, 2, 3)]),(2,[(0, 0, 3), (3, 0, 3)]),(2,[(0, 0, 3), (0, 2, 3)]),(2,[(0, 0, 3), (3, 2, 3)]),(4,[(1, 3, 4), (1, 2, 3)]),(4,[(2, 2, 3), (3, 4, 6)]),(5,[(3, 0, 2), (1, 0, 2)]),(5,[(3, 0, 2), (1, 3, 6)]),(5,[(1, 0, 2), (3, 3, 6)]),(5,[(1, 0, 2), (1, 3, 6)]),(5,[(1, 0, 2), (1, 2, 3)]),(5,[(3, 0, 3), (1, 2, 6)]),(5,[(0, 2, 3), (1, 0, 6)]),(5,[(3, 2, 3), (1, 0, 6)]),(5,[(1, 2, 3), (3, 0, 6)]),(7,[(3, 0, 2), (1, 2, 3)]),(7,[(1, 0, 2), (3, 3, 6)]),(7,[(1, 0, 2), (1, 3, 6)]),(7,[(1, 0, 2), (1, 2, 3)]),(7,[(1, 2, 3), (3, 0, 6)]),(12,[(0, 2, 3), (1, 2, 3)]),(12,[(3, 2, 3), (1, 2, 3)]),(12,[(1, 2, 3), (3, 4, 6)]),(13,[(3, 2, 3), (1, 2, 3)]),(13,[(1, 2, 3), (3, 4, 6)]),(15,[(0, 2, 3), (1, 2, 3)]),(15,[(3, 2, 3), (1, 2, 3)]),(16,[(2, 0, 3), (2, 2, 3)]),(18,[(2, 0, 1), (1, 2, 6)]),(0,[(0, 0, 5), (0, 2, 3), (1, 2, 3)]),(2,[(0, 0, 3), (2, 2, 6), (2, 2, 3)]),(2,[(0, 0, 3), (1, 2, 6), (2, 2, 3)]),(2,[(0, 0, 3), (1, 2, 6), (3, 4, 7)]),(2,[(0, 0, 3), (3, 0, 3), (1, 4, 7)]),(2,[(0, 0, 3), (3, 0, 3), (1, 2, 3)]),(2,[(0, 0, 3), (3, 0, 3), (2, 2, 7)]),(2,[(0, 0, 3), (3, 0, 3), (1, 2, 7)]),(2,[(0, 0, 3), (0, 2, 3), (1, 6, 7)]),(2,[(0, 0, 3), (3, 2, 3), (1, 6, 7)]),(2,[(0, 0, 3), (1, 2, 3), (3, 6, 7)]),(2,[(0, 0, 3), (1, 2, 3), (3, 4, 7)]),(3,[(0, 0, 5), (1, 2, 6), (0, 1, 7)]),(5,[(1, 0, 2), (3, 0, 3), (2, 2, 7)]),(2,[(0, 0, 3), (3, 0, 3), (1, 4, 7), (1, 2, 3)]),(2,[(0, 0, 3), (2, 2, 3), (1, 6, 7), (3, 4, 8)])]
private def allCuts : List CutV := recipes.map (mkCut true slices)
private theorem validCuts : ∀ c ∈ allCuts, CutP true [0,1,2,3,4,5] targetPlain c :=
  cutsGood certified (by decide +kernel)

def leafOk (cap : Nat) (ws : List Nat) : Bool := allCuts.any fun c =>
  (ws.all (av true c.1 c.2.2.2)) && decide (cap + c.2.2.1 < c.2.1 + sumc c.1 ws)

theorem leafSound {cap : Nat} {ws : List Nat} (nd : (ws.map W).Nodup)
    (h : leafOk cap ws = true) : Impossible true (W targetPlain) cap (ws.map W).toFinset := by
  obtain ⟨c, hmem, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨f, roots, bank, hdom, hnc, hr, hP, hlo⟩ := validCuts c hmem
  intro k hk live
  have step := list_run live (ws.map W) nd rfl
  have he : (((ws.map W).map observe).map (restrictRows f)) = ws.map (RF f) := by
    simp only [List.map_map,Function.comp_def, RF]
  have hs : supply true bank (((ws.map W).map observe).map (restrictRows f)) := by
    rw [he]
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact av_ok hdom hP (hc.1 v hv)
  have lp := projected_bound f step hnc hr hs hlo
  rw [he] at lp
  have lower := sumc_ok hdom ws
  omega


def canSkip (cap : Nat) (ws : List Sig) (a b : Sig) (o : Fin 4) (ka kb : Bool) : Bool :=
  let v := bin o.val a b
  a == b || ws.contains v || v == zero || v == one || decide (cap < (childTwo ws a b o.val ka kb).length)

def stepOK (target : Sig) (cap : Nat) (ws : List Sig) (child : List Sig → Bool) : Bool :=
  decide ws.Nodup && !(ws.contains target) &&
  ws.all (fun a => ws.all (fun b => (List.finRange 4).all (fun o =>
    [false,true].all (fun ka => [false,true].all (fun kb =>
      canSkip cap ws a b o ka kb || child (childTwo ws a b o.val ka kb))))))

theorem checkedStep {target : Sig} {cap : Nat} {ws : List Sig} {child : List Sig → Bool}
    (test : stepOK target cap ws child = true)
    (prov : ∀ v, child v = true → Impossible true target (cap - 1) v.toFinset) :
    Impossible true target cap ws.toFinset := by
  have raw := Bool.and_eq_true_iff.mp test
  have hdr := Bool.and_eq_true_iff.mp raw.1
  have nd : ws.Nodup := of_decide_eq_true hdr.1
  have out : target ∉ ws := by simpa using hdr.2
  apply enum_step nd out
  intro a ha b hb d hd ka kb hab hfresh hproper hlen
  let o : Fin 4 := ⟨d, by rcases hd with h | ⟨_,h⟩ <;> omega⟩
  have h0 := List.all_eq_true.mp raw.2 a ha
  have h1 := List.all_eq_true.mp h0 b hb
  have h2 := List.all_eq_true.mp h1 o (by simp)
  have h3 := List.all_eq_true.mp h2 ka (by cases ka <;> simp)
  have h4 := List.all_eq_true.mp h3 kb (by cases kb <;> simp)
  rcases Bool.or_eq_true_iff.mp h4 with hh|hh
  · simp only [canSkip, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hh
    rcases hh with (((h|h)|h)|h)|h
    · exact False.elim (hab h)
    · exact False.elim (hfresh h)
    · exact False.elim (hproper.1 h)
    · exact False.elim (hproper.2 h)
    · exact False.elim (Nat.not_lt_of_ge hlen h)
  · exact prov _ hh

def failAt (T : Sig) (ws : List Sig) (a b : Row) : Bool :=
  bit a T != bit b T && ws.all (fun w => bit a w == bit b w)

theorem failAt_sound {T : Sig} {ws : List Sig} {a b : Row} {cap : Nat}
    (h : failAt T ws a b = true) : Impossible true T cap ws.toFinset := by
  simp only [failAt, Bool.and_eq_true, bne_iff_ne] at h
  intro k _ live
  obtain ⟨v,hv,hd⟩ := live_row_difference live h.1
  exact hd (beq_iff_eq.mp (List.all_eq_true.mp h.2 v (List.mem_toFinset.mp hv)))


private def rowPairs : List (Row × Row) := [(41, 57), (18, 26), (33, 37), (24, 28), (4, 12), (4, 20), (13, 45), (0, 33), (33, 41), (20, 24), (44, 45), (45, 61), (2, 43), (12, 41), (24, 57)]
def terminal (leaf : Nat → List Nat → Bool) (goal : Sig) (cap : Nat) (ws : List Sig) : Bool :=
  (decide ws.Nodup && leaf cap (ws.map BitVec.toNat)) ||
  rowPairs.any (fun z => failAt goal ws z.1 z.2)

theorem terminal_sound {leaf : Nat → List Nat → Bool} {goal : Sig}
    (sound : ∀ {cap : Nat} {l : List Nat}, (l.map W).Nodup → leaf cap l = true →
      Impossible true goal cap (l.map W).toFinset) {cap : Nat} {ws : List Sig}
    (h : terminal leaf goal cap ws = true) : Impossible true goal cap ws.toFinset := by
  rcases Bool.or_eq_true_iff.mp h with hl | hf
  · have e : (ws.map BitVec.toNat).map W = ws := by simp [List.map_map, Function.comp_def, W]
    obtain ⟨hn, hl⟩ := Bool.and_eq_true_iff.mp hl
    have ok : ((ws.map BitVec.toNat).map W).Nodup := e.symm ▸ of_decide_eq_true hn
    simpa only [e] using sound ok hl
  · obtain ⟨_, _, hq⟩ := List.any_eq_true.mp hf
    exact failAt_sound hq

abbrev States := List (Nat × List Sig)
def inStates (states : States) (cap : Nat) (w : List Sig) : Bool :=
  states.any (fun row => row.1 == cap && row.2.toFinset == w.toFinset)
def memoRow (leaf : Nat → List Nat → Bool) (goal : Sig) (states : States) (row : Nat × List Sig) : Bool :=
  decide (0 < row.1) && stepOK goal row.1 row.2 (fun v =>
    terminal leaf goal (row.1 - 1) v || inStates states (row.1 - 1) v)
def memoOK (leaf : Nat → List Nat → Bool) (goal : Sig) (states : States) : Bool :=
  states.all (memoRow leaf goal states)

theorem memoSound {leaf : Nat → List Nat → Bool} {goal : Sig} {states : States}
    (sound : ∀ {cap : Nat} {l : List Nat}, (l.map W).Nodup → leaf cap l = true →
      Impossible true goal cap (l.map W).toFinset) (all : memoOK leaf goal states = true) :
    ∀ (cap : Nat) (ws : List Sig), inStates states cap ws = true → Impossible true goal cap ws.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro ws hm
    obtain ⟨row, hrow, eq⟩ := List.any_eq_true.mp hm
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp eq
    have ec : row.1 = cap := beq_iff_eq.mp hc
    have es : row.2.toFinset = ws.toFinset := beq_iff_eq.mp hs
    obtain ⟨hpos, step⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all row hrow)
    have hp : 0 < row.1 := of_decide_eq_true hpos
    rw [← ec, ← es]
    apply checkedStep step
    intro v hv
    rcases Bool.or_eq_true_iff.mp hv with he | he
    · exact terminal_sound sound he
    · exact ih _ (by omega) v he
private def expand : States → List Nat → States
  | ss, [] => ss
  | ss, n :: tail =>
    let (k,w) := ss.getD (n/4096) (0,[])
    let z := childTwo w (w.getD (n/256%16) zero) (w.getD (n/16%16) zero) (n/4%4) (n.testBit 0) (n.testBit 1)
    expand ((k-1,z)::ss) tail
private def nodes : States := expand [(8,theInputs)] [571, 4671, 8272, 12851, 16951, 89, 12859, 16959, 20527, 24639, 25440, 32807, 29536, 33057, 8281, 8537, 29258, 21066, 20525, 28697, 28733, 37198, 36893, 53326, 69686, 69686, 50016, 69702, 69653, 77908, 69669, 98356, 73, 8508, 16966, 20806, 308]

section
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem targetOK : baseOK targetPlain [0,1,2,3,4,5] [(0, 32, 33), (1, 0, 2), (2, 2, 6), (3, 2, 10), (4, 4, 20), (5, 1, 33)] = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem allFromIndex {α : Type} (xs : List α) (base : α) (check : α → Bool)
    (hs : ∀ i, i < xs.length → check (xs.getD i base) = true) : xs.all check = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hs 0 (by simp), ih ?_⟩
    intro j hj
    exact hs (j+1) (by simp [hj])
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem noIndices {P : Nat → Prop} : ∀ j, j < 0 → P j := by intro j h; omega
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem nextIndex {P : Nat → Prop} {k} (before : ∀ j, j < k → P j) (atK : P k) :
    ∀ j, j < k + 1 → P j := by
  intro j hj
  by_cases h : j < k
  · exact before j h
  · have e : j = k := by omega
    exact e.symm ▸ atK
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private def atRow (i : Nat) : Bool := memoRow leafOk (W targetPlain) nodes (nodes.getD i (0,[]))
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row0 : atRow 0 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row1 : atRow 1 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row2 : atRow 2 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row3 : atRow 3 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row4 : atRow 4 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row5 : atRow 5 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row6 : atRow 6 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row7 : atRow 7 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row8 : atRow 8 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row9 : atRow 9 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row10 : atRow 10 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row11 : atRow 11 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row12 : atRow 12 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row13 : atRow 13 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row14 : atRow 14 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row15 : atRow 15 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row16 : atRow 16 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row17 : atRow 17 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row18 : atRow 18 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row19 : atRow 19 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row20 : atRow 20 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row21 : atRow 21 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row22 : atRow 22 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row23 : atRow 23 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row24 : atRow 24 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row25 : atRow 25 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row26 : atRow 26 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row27 : atRow 27 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row28 : atRow 28 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row29 : atRow 29 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row30 : atRow 30 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row31 : atRow 31 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row32 : atRow 32 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row33 : atRow 33 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row34 : atRow 34 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row35 : atRow 35 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row36 : atRow 36 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem row37 : atRow 37 = true := by decide +kernel
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem rangeCert : ∀ j, j < 38 → atRow j = true := (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex (nextIndex noIndices row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23) row24) row25) row26) row27) row28) row29) row30) row31) row32) row33) row34) row35) row36) row37)
set_option maxRecDepth 2097152 in
set_option maxHeartbeats 0 in
private theorem rootCert : memoOK leafOk (W targetPlain) nodes = true := by
  apply allFromIndex nodes (0,[])
  intro j hj
  apply rangeCert
  have hn : nodes.length = 38 := by decide +kernel
  omega
end
private theorem targetLB : LowN true [0,1,2,3,4,5] targetPlain 9 :=
  lowOf targetOK (memoSound leafSound rootCert 8 theInputs (by decide +kernel))

private def targetCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [12, 15]⟩], 16⟩
private theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf targetPlain) 11 :=
  ⟨targetCircuit, by simp [PEqualNP.MetaComplexity.FanInTwo, targetCircuit], by decide, by decide +kernel⟩

private theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf targetPlain) t) : 11 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := targetPlain) (Tp := targetPlain) (V := 11)
    (p0 := 3) (p1 := 7) (p2 := 15) (p3 := 47)
    (by decide +kernel) (by decide +kernel) targetOK targetLB h hlt
end PEqualNP.Outside.V_meta_129782__k11

theorem PEqualNP.Outside.V_meta_129782__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085981178669363212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085981178669363212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129782__k11.upper, PEqualNP.Outside.V_meta_129782__k11.lower⟩
