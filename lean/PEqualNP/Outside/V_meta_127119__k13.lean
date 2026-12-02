import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127119__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 15914838024376868060
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18085043209519168250
def w4 : Nat := 3472328296227680304
def w5 : Nat := 17361641481138401520
def w6 : Nat := 5497853135693827148
def w7 : Nat := 9838263505978427528
def w8 : Nat := 4919131752989213764
def w9 : Nat := 17216961135462248174
def w10 : Nat := 17506321826814554866
def w11 : Nat := 9982943851654580874
def w12 : Nat := 723401728380766730
def w13 : Nat := 18374966859414961920
def w14 : Nat := 18229723555195321596
def w15 : Nat := 16927600444109941482
def w16 : Nat := 13599952493558414524
def w17 : Nat := 3038287259199220266
def w18 : Nat := 4340410370284600380
def w19 : Nat := 17072280789786094828
def w20 : Nat := 17940362863843014904
def w21 : Nat := 578721382704613384
def w22 : Nat := 13889313184910721216
def w23 : Nat := 12153149036796881064
def w24 : Nat := 15046755950319947984
def w25 : Nat := 11574427654092267680
def w26 : Nat := 9259542123273814144
def w27 : Nat := 18374403900871474942
def w28 : Nat := 1012762419733073422
def w29 : Nat := 144680345676153346
def w30 : Nat := 12587190073825341102
def w31 : Nat := 2459565876494606882
def w32 : Nat := 5787213827046133840
def w33 : Nat := 18378344610675883788
def w34 : Nat := 14916149568230969088
def w35 : Nat := 18226345803934399728
def w36 : Nat := 922126094231669964
def w37 : Nat := 868082074056920076
def w38 : Nat := 14699973487531969536
def w39 : Nat := 18432388630850633676
def w40 : Nat := 57421771435671756
def w41 : Nat := 1080880403494997760
def w42 : Nat := 47851476196393130
def w43 : Nat := 18220716218499529948
def w44 : Nat := 15986896717943201244
def w45 : Nat := 18422818335611355050
def w46 : Nat := 18445336677350834170
def w47 : Nat := 70369817935872250
def w48 : Nat := 17364456273855836410
def w49 : Nat := 18377781652132396810
def w50 : Nat := 2814792717434890
def w51 : Nat := 17316604797659443280
def w52 : Nat := 18442521884633399280
def w53 : Nat := 12295014589755599520
def w54 : Nat := 6147507294877799760
def w55 : Nat := 15982393049595305420
def w56 : Nat := 12249977906276641280
def w57 : Nat := 6124988953138320640
def w58 : Nat := 10127624197330734220
def w59 : Nat := 6191981019813271022
def w60 : Nat := 18067028536127584954
def w61 : Nat := 18446462603027742720
def w62 : Nat := 1291989857302614510
def w63 : Nat := 16914089439066254010
def w64 : Nat := 3689292666634436642
def w65 : Nat := 18062507275593640618
def w66 : Nat := 18084988019189401800
def w67 : Nat := 18445336462602469320
def w68 : Nat := 430718046600574920
def w69 : Nat := 8122893570882031786
def w70 : Nat := 8589302374813881600
def w71 : Nat := 18067028467408108202
def w72 : Nat := 8300260559013573376
def w73 : Nat := 3674993371882992384
def w74 : Nat := 10304428364357742336
def w75 : Nat := 8084049293942476800
def w76 : Nat := 14973606524038737868
def w77 : Nat := 3689292520605548544
def w78 : Nat := 14482108531202509050
def w79 : Nat := 66992066674950382
def w80 : Nat := 6144129543616877892
def w81 : Nat := 18019177059931191824
def w82 : Nat := 18441958926089912302
def w83 : Nat := 14472538235963230424
def w84 : Nat := 1224997790627664128
def w85 : Nat := 17149969068787297792
def w86 : Nat := 3684563667122271010
def w87 : Nat := 17298590124267859984
def w88 : Nat := 3741985438557942766
def w89 : Nat := 18446463625229959406
def w90 : Nat := 18446687779573189836
def w91 : Nat := 18379695858927127552
def w92 : Nat := 3746714438070108398
def w93 : Nat := 17437640884509143550
def w94 : Nat := 16145651027206529040
def w95 : Nat := 18446482316927635950
def w96 : Nat := 17154492459625021440
def w97 : Nat := 17365582190942810366
def w98 : Nat := 18379471558555009024
def w99 : Nat := 13522827173100698538
def w100 : Nat := 17433700174704734704
def w101 : Nat := 16208702384077070576
def w102 : Nat := 18446481294725419264
def w103 : Nat := 17221483504097755136
def w104 : Nat := 15118814643886281168
def w105 : Nat := 15697536026590894552
def w106 : Nat := 7093840606479409778
def w107 : Nat := 8603695420111484774
def w108 : Nat := 13893816853258617040
def w109 : Nat := 5859272520612467024
def w110 : Nat := 7383445174664774724
def w111 : Nat := 3703704257600828262
def w112 : Nat := 5778769448893829170
def w113 : Nat := 18014618416001894400
def w114 : Nat := 70369603187507400
def w115 : Nat := 360348443413067520
def w116 : Nat := 3732415143318664140
def w117 : Nat := 8348675199911883740
def w118 : Nat := 8309268101867795280
def w119 : Nat := 18436836155386023116
def w120 : Nat := 6172840429334713770
def w121 : Nat := 8627583701799884202
def w122 : Nat := 16199695047381278928
def w123 : Nat := 8120114031256170672
def w124 : Nat := 17212138531432811724
def w125 : Nat := 5778206490350342192
def w126 : Nat := 12307399677712313036
def w127 : Nat := 16920281983044610768
def w128 : Nat := 13902824189954408688
def w129 : Nat := 3698862669815939072
def w130 : Nat := 14747824963728362666
def w131 : Nat := 3689311212303225088
def w132 : Nat := 16932104112457837306
def w133 : Nat := 17579506437467862006
def w134 : Nat := 13875802179867033744
def w135 : Nat := 17578380520380888050
def w136 : Nat := 17578324230539493568
def w137 : Nat := 12316969972951591662
def w138 : Nat := 18038317650409749076
def w139 : Nat := 5817050629850943674
def w140 : Nat := 3727573847591551146
def w141 : Nat := 18389322083230547712
def w142 : Nat := 17343626739027341472
def w143 : Nat := 1579098714480973290
def w144 : Nat := 12302426809957023744
def w145 : Nat := 17202343205676974080
def w146 : Nat := 8637059662377451520
def w147 : Nat := 6153699838856156518
def w148 : Nat := 12292856660746633216
def w149 : Nat := 18157045613244106952
def w150 : Nat := 13527556172612864170
def w151 : Nat := 12320310126068795592
def w152 : Nat := 14738254668489084040
def w153 : Nat := 5836191220329500926
def w154 : Nat := 5769199153654550544
def w155 : Nat := 12321567108377804800
def w156 : Nat := 2464313421675560960
def w157 : Nat := 9857404096456984780
def w158 : Nat := 12288259087233755784
def w159 : Nat := 18446556353573901636
def w160 : Nat := 17207390840222969548
def w161 : Nat := 17577817561837401072
def w162 : Nat := 18157101903085501434
def w163 : Nat := 4634274729984802896
def w164 : Nat := 9847833801217706154
def w165 : Nat := 14766965554206919918
def w166 : Nat := 18438018216285503456
def w167 : Nat := 2233819500556328704
def w168 : Nat := 18379470527762857744
def w169 : Nat := 17222027762353630976
def w170 : Nat := 5788339744133107796
def w171 : Nat := 3612504973555937826
def w172 : Nat := 18062524867779689130
def w173 : Nat := 18369900232523579118
def w174 : Nat := 2464069544842502706
def w175 : Nat := 17568810225141609424
def w176 : Nat := 18384537154654240546
def w177 : Nat := 11063261296606091656
def w178 : Nat := 18394107449893519172
def w179 : Nat := 18028747355170470450
def w180 : Nat := 19140590478557252
def w181 : Nat := 56143812506384
def w182 : Nat := 3679497040230888208
def w183 : Nat := 18397429057341934656
def w184 : Nat := 3679440896418381824
def w185 : Nat := 14718044304736059216
def w186 : Nat := 17279449533789302732
def w187 : Nat := 8318838397107073906
def w188 : Nat := 8309141314433187840
def w189 : Nat := 12273716362325852160
def w190 : Nat := 4938272343467771016
def w191 : Nat := 15991963344834584046
def w192 : Nat := 1234568085866942754
def w193 : Nat := 9819122915499870276
def w194 : Nat := 6182410724573992396
def w195 : Nat := 12264146213115461632
def w196 : Nat := 16861734294521965056
def w197 : Nat := 65866149587976426
def w198 : Nat := 13883120640932364458
def w199 : Nat := 3722844848079385514
def w200 : Nat := 13857787506475450448
def w201 : Nat := 17294086455919964160
def w202 : Nat := 17348130476094714048
def w203 : Nat := 18422537230001766400
def w204 : Nat := 17339123139398922400
def w205 : Nat := 18086169126606142206
def w206 : Nat := 3697511713622471504
def w207 : Nat := 18225219886847425772
def w208 : Nat := 18216212550151634124
def w209 : Nat := 14761898927315537116
def w210 : Nat := 3679722371395158016
def w211 : Nat := 18446706471270866380
def w212 : Nat := 13455272147882261178
def w213 : Nat := 18446556061516125440
def w214 : Nat := 15402545749803718080
def w215 : Nat := 18446697623638234560
def w216 : Nat := 52355144544288954
def w217 : Nat := 12321717518132545740
def w218 : Nat := 18085606168062655228
def w219 : Nat := 6138499958182008112
def w220 : Nat := 18427603410216550314
def w221 : Nat := 18440833009002938346
def w222 : Nat := 1513232564892996864
def w223 : Nat := 6143003626529903936
def w224 : Nat := 18446556336394032448
def w225 : Nat := 13848780169779658800
def w226 : Nat := 2488276762212442760
def w227 : Nat := 13541967763579255790
def w228 : Nat := 1244138381106221380
def w229 : Nat := 9809552620260591650
def w230 : Nat := 5796221163741925488
def w231 : Nat := 18080539541171272426
def w232 : Nat := 1147872470169948142
def w233 : Nat := 9570295239278626
def w234 : Nat := 17303656751159242786
def w235 : Nat := 12302576927653988488
def w236 : Nat := 17221708680643202252
def w237 : Nat := 22518341739479120
def w238 : Nat := 37598143717938
def w239 : Nat := 17197820544983690922
def w240 : Nat := 16204198715729174752
def w241 : Nat := 1157442765409226768
def w242 : Nat := 17357137812790505696
def w243 : Nat := 1075813776603614958
def w244 : Nat := 12320347724212513530
def w245 : Nat := 17221464803810143998
def w246 : Nat := 17153909778591706638
def w247 : Nat := 17303093792615755808
def w248 : Nat := 15924971278159633664
def w249 : Nat := 17447774138291909154
def w250 : Nat := 13474975696904305408
def w251 : Nat := 18441395967546425324
def w252 : Nat := 18420003542893920160
def w253 : Nat := 3684000708578784032
def w254 : Nat := 16126510436727971788
def w255 : Nat := 6845575888801652480
def w256 : Nat := 6866968313454157644
def w257 : Nat := 12943542831852598176
def w258 : Nat := 18397485201154441040
def w259 : Nat := 12649678472152395660
def w260 : Nat := 18414373957459050380
def w261 : Nat := 8286749760128316160
def w262 : Nat := 12610271374108307200
def w263 : Nat := 18436892299198529500
def w264 : Nat := 5826620925090222300
def w265 : Nat := 16195191379033383104
def w266 : Nat := 1166450102105018416
def w267 : Nat := 5832250510525092080
def w268 : Nat := 16915778314696714944
def w269 : Nat := 17307597460963651632
def w270 : Nat := 18429010879589711808
def w271 : Nat := 4539697694678990592
def w272 : Nat := 4551519824092217130
def w273 : Nat := 14954993707731570570
def w274 : Nat := 17343626807746818224
def w275 : Nat := 3467824627879784480
def w276 : Nat := 67555025218437360
def w277 : Nat := 13898320521606512864
def w278 : Nat := 3463320959531888656
def w279 : Nat := 13901135314323947754
def w280 : Nat := 15042252281972052160
def w281 : Nat := 2319389199166349360
def w282 : Nat := 8084084684473004080
def w283 : Nat := 13511005043687472
def w284 : Nat := 12286007253059807872
def w285 : Nat := 13811061947366031274
def w286 : Nat := 6129492621486216464
def w287 : Nat := 17269879238550024106
def w288 : Nat := 17352634144442609872
def w289 : Nat := 5782710158698238016
def w290 : Nat := 11578931322440163504
def w291 : Nat := 12302333050820930234
def w292 : Nat := 12727366751153598624
def w293 : Nat := 8093092021168795728
def w294 : Nat := 8102099357864587376
def w295 : Nat := 18413248040372076424
def w296 : Nat := 8574984534393648896
def w297 : Nat := 18388477864458649392
def w298 : Nat := 14770906264011328764
def w299 : Nat := 18446744069414584320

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
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w2,w5],[w8,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s2_d_2 : List (List Nat) := [[w7,w9,w5],[w0,w2,w10],[w11,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w7,w0,w2,w5],[w0,w2,w9,w5],[w12,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 4 [8448]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 12 [205163978892336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 6915382748194037752
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,5,6,9,10,12],[1,2,13])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,512,1024,4096]
def s3_QM : List Nat := [2,4,8192]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 6 3 8 37449 262143 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [53216]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 17795682518166861558
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,128]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w12,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w5,w14],[w12,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1591483802437686806
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1,0],[1],[0,1],[0],[0,1,0]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16]
def s5_QM : List Nat := [1,8,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[3,0,12,2,8,20,9,10,14,4,5,40,24,1,50,6],[11,35,36,53,29,15,16,51,75,76,110,62,87,17,13,71],[57,59,28,30,22,27,83,42,49,101,79,32,33,34,88,63],[114,43,69,120,18,96,72,23,149,7]]
def s5_d_1 : List (List Nat) := [[w15,w14],[w0,w16],[w17,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 3 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w2,w5],[w7,w9,w5],[w12,w19,w5],[w17,w2,w5],[w7,w9,w20],[w0,w15,w14],[w0,w19,w3],[w15,w14],[w0,w2,w20],[w21,w9,w5],[w17,w22,w14],[w18,w0,w2],[w18,w0,w22],[w18,w0,w14],[w9,w3,w14],[w23,w2,w3],[w12,w2,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 3) (nx := s5_x_1) (decHints s5_P 13 [16923825565372448]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 17 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w12,w25,w2,w5],[w12,w0,w2,w5],[w26,w0,w2,w5],[w7,w0,w2,w20],[w0,w2,w15,w5],[w0,w2,w20],[w21,w0,w2,w5],[w17,w22,w2,w5],[w17,w0,w2,w5],[w17,w2,w5],[w7,w0,w9,w5],[w7,w9,w5],[w12,w0,w2,w3],[w0,w2,w3,w14],[w12,w2,w9,w5],[w23,w0,w2,w5],[w0,w2,w5,w27],[w28,w0,w2,w5],[w29,w0,w2,w5],[w7,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 17) (nx := s5_x_2) (decHints s5_P 43 [13444805624403605169,8968573723576743360,7758683708630801163,5385677111547440001,693]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w0,w30,w2,w5],[w11,w0,w2,w5],[w0,w2,w9,w5],[w12,w31,w2,w5],[w12,w32,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 17) (nx := s5_x_2) (decHints s5_P 7 [277881079119557]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ s5_d_3_1)
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 s5_l_3_1)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 25 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w7,w0,w2,w5],[w0,w2,w9,w5],[w12,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 25) (nx := s5_x_3) (decHints s5_P 48 [15328734722853161787,13248247995087114704,14664795497324135871,15090767108249570572,2078619219772626103,905650]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 12 [9755575166776853169,10]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 6275298884249343766
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,6,[0,1,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,6,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,4,8,9,14],[0,3,5,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,256,512,16384]
def s6_QM : List Nat := [1,8,32,64,2048,8192,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 127 6 7 128 34630287489 4398046511103 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_6 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [36832]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 18319796922153238076
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false),(12297829382473034410,4,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,3,4,5,9,10,11,12,13,14,15],[1,6,7,8])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,512,1024,2048,4096,8192,16384,32768]
def s7_QM : List Nat := [2,64,128,256]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 7 7 15 11 4 16 1172812402961 17592186044415 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,1,7,8,10,16,0,14,3,4,5,6,9,11,12,20],[17,18,19,13]]
def s7_d_3 : List (List Nat) := [[w0,w22,w14,w13],[w0,w2,w5,w33],[w0,w2,w34,w5],[w0,w2,w35,w13],[w36,w0,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [6]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 5 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w22,w2,w5,w13],[w0,w2,w5,w14,w13],[w37,w0,w2,w5,w13],[w0,w38,w2,w5,w13],[w0,w2,w5,w13,w39],[w40,w0,w2,w5,w13],[w41,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 24 [10756849303426175489,4307157264]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 7 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 7) (nx := s7_x_4) (decHints s7_P 21 [5887085825533804800,628171564578484916]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 6302320894336718710
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,5,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(3,0,2),(1,3,1)]),(1,[]),(2,[(1,0,2)]),(0,[]),(1,[(2,0,1),(1,3,2)]),(2,[]),(0,[(3,0,2)]),(1,[(1,0,1)]),(1,[(2,0,2)]),(1,[(1,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[2]],[1,2,4,5,6,8,9,10,12],[0,3,7,11,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,16,32,64,256,512,1024,4096]
def s8_QM : List Nat := [1,8,128,2048,8192]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 11 11 31 9 5 32 1134979744801 35184372088831 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[4,2,6,0,3,8,9,11,12,10,5,22,13,14,15,17],[19,1,7,27,18,30,20,21]]
def s8_d_3 : List (List Nat) := [[w42,w0,w43,w13],[w0,w44,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1715]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w42,w0,w2,w5,w45],[w0,w2,w5,w13,w46],[w47,w0,w2,w5,w13],[w42,w0,w2,w48,w13],[w0,w2,w5,w48,w13],[w0,w2,w5,w49],[w50,w0,w2,w5,w13],[w42,w0,w2,w51,w13],[w42,w0,w2,w5,w52],[w53,w0,w2,w5,w13],[w54,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 21 [32443610173555731,8061464]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 11 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w2,w5,w3,w13],[w42,w0,w2,w5,w13],[w0,w2,w5,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 11) (nx := s8_x_4) (decHints s8_P 71 [384236503015885568,100787979362123787,8225543911402847019,13092715093326980642,16181874541562907531,8225]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 3 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 3) (nx := s8_x_5) (decHints s8_P 16 [11390310108651520481,131504]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 1538565699349910874
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,6,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,4,6,8,10,12],[0,2,5,9,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,64,256,1024,4096]
def s9_QM : List Nat := [1,4,32,512,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 7 5 32 1108378657 34359738367 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [53216]) s9_cfg (LevelN_nil true s9_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 6221254864074593878
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16]
def s10_QM : List Nat := [1,8,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,5]]
def s10_d_1 : List (List Nat) := [[w0,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w2,w14],[w0,w14],[w37,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17708423943926379968
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [64,128,1024,8192,16384]
def s11_QM : List Nat := [4,16,2048]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8459578032978818406
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[2,0,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(1,[]),(0,[]),(0,[(1,0,2)]),(2,[]),(0,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,8,12,13,14],[0,3,4,7,9,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,256,4096,8192,16384]
def s12_QM : List Nat := [1,8,16,128,512,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 63 6 6 64 1090785345 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[4,2,1,6,0,3,5,7,8,9]]
def s12_d_3 : List (List Nat) := [[w0,w55,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [4]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w56,w0,w2,w5,w13],[w0,w2,w5,w13,w45],[w42,w0,w2,w5,w13],[w57,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 12 [107821698983186]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 16 [1864657865924547040,7698]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8970181431921507452
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64]
def s13_QM : List Nat := [1,2,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_1 : List (List Nat) := [[w58,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w7,w2,w5],[w8,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3996405248099226982
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (217020518514230019,4,[4,0,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (6148914691236517205,6,[2,4,1,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (6148820867675914240,5,[1,2,3],false) := mkSlice (w := 16) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (264913582878960,6,[0,1,3],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (17361641481138401520,7,[1,0,3,4],false) := mkSlice (w := 4) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (18446462603027742720,7,[1,0,2,3],false) := mkSlice (w := 16) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (281470681808895,7,[0,2,1,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(1085086035472220160,4,[0,1,3],false),(217020518514230019,4,[4,0,3],false),(6148914691236517205,6,[2,4,1,3],false),(6148820867675914240,5,[1,2,3],false),(71776119077928960,4,[0,1,2],false),(67555025218437360,4,[0,1,4],false),(3472328296227680304,4,[0,3,4],false),(264913582878960,6,[0,1,3],false),(5787213827046133840,4,[1,3,4],false),(17361641481138401520,7,[1,0,3,4],false),(3689348814741910323,6,[2,0,3,4],false),(18446462603027742720,7,[1,0,2,3],false),(281470681808895,7,[0,2,1,3],false),(16557098929935,4,[0,1,3],false),(18374966859414961920,4,[4,2,1,0],true),(1085102592571150095,6,[0,1,4,3],false),(93823560602965,4,[2,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(2,1,2)]),(3,[(2,0,2),(3,3,1)]),(4,[(3,1,2),(1,3,0)]),(1,[(0,0,1)]),(5,[(3,1,2)]),(6,[(2,1,2)]),(7,[]),(6,[(1,1,2)]),(5,[(1,1,2)]),(7,[(2,1,2),(1,1,2)]),(8,[(3,0,2),(1,3,1)]),(5,[(3,0,2),(1,3,1)]),(5,[(3,1,2),(1,3,0)]),(7,[(1,0,2),(3,0,2)]),(7,[(1,0,1),(1,0,2)]),(7,[(3,0,2)]),(0,[]),(3,[(1,0,2)]),(9,[]),(7,[(1,0,1),(2,3,2)]),(10,[(2,0,1)]),(4,[(3,0,2)]),(11,[(3,1,2),(0,0,3)]),(8,[(3,0,2)]),(11,[(3,1,2)]),(3,[(2,0,2),(1,3,1)]),(7,[(0,0,2)]),(7,[(2,1,2),(1,3,0)]),(10,[]),(12,[]),(11,[(1,1,3),(0,0,3)]),(11,[(3,1,2),(3,1,3)]),(11,[(3,1,3),(0,0,3)]),(11,[]),(11,[(1,0,3),(2,0,3)]),(10,[(3,1,2)]),(4,[]),(7,[(3,1,2),(3,3,0)]),(0,[(3,1,2)]),(13,[(3,1,2)]),(8,[(1,0,2)]),(7,[(0,1,2)]),(14,[]),(7,[(1,0,1),(3,3,2)]),(13,[]),(15,[(3,0,3),(1,4,1)]),(3,[(3,0,2),(3,3,1)]),(7,[(1,0,2),(3,1,2)]),(2,[(0,2,3),(1,2,3)]),(7,[(1,1,2)]),(7,[(1,0,1),(1,1,2)]),(10,[(1,0,1),(0,4,3)]),(7,[(3,1,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(3,[(0,1,2)]),(7,[(2,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(12,[(3,0,1),(0,4,2)]),(7,[(2,0,2)]),(7,[(0,0,2),(1,3,1)]),(7,[(2,0,1)]),(2,[(2,1,2),(1,4,3)]),(11,[(3,1,2),(0,0,1)]),(7,[(3,1,2),(1,3,0)]),(16,[]),(5,[]),(10,[(0,1,2),(1,1,2)]),(12,[(1,0,3),(3,0,3)]),(3,[(0,0,1)]),(11,[(3,1,2),(1,1,3)]),(10,[(2,1,2)]),(7,[(1,0,2),(2,3,1)]),(12,[(0,2,3),(1,2,3)]),(3,[(0,0,2)]),(10,[(3,1,2),(1,4,3)]),(13,[(1,1,2)]),(7,[(1,1,2),(3,0,2)]),(7,[(3,1,2),(1,1,2)]),(10,[(1,0,1)]),(3,[]),(7,[(1,0,1),(1,3,2)]),(9,[(3,0,3),(1,0,1)]),(7,[(1,0,1)]),(8,[]),(12,[(3,0,1),(1,0,2)]),(10,[(1,1,2)]),(12,[(1,0,2),(1,4,3)]),(12,[(1,0,3),(2,4,2)]),(12,[(1,0,2),(2,4,3)]),(11,[(1,0,1),(1,4,3)]),(11,[(1,0,1),(0,4,3)]),(9,[(3,0,3),(3,1,2)]),(15,[(3,0,3)]),(12,[(3,0,1),(3,0,3)]),(11,[(1,0,1),(2,4,3)]),(12,[(1,0,2),(1,2,3)]),(10,[(0,1,2)]),(12,[(3,2,3),(1,4,0)]),(12,[(3,2,3),(3,0,1)]),(6,[]),(12,[(0,2,3)]),(12,[(1,0,2)]),(12,[(1,0,2),(0,4,3)]),(11,[(0,0,3)]),(11,[(1,0,1)]),(12,[(1,0,2),(3,4,3)]),(12,[(1,2,3),(2,4,0)]),(7,[(3,0,2),(1,3,1)]),(12,[(3,0,3),(1,4,2)]),(9,[(3,0,3),(1,1,2)]),(12,[(1,2,3),(1,0,1)]),(12,[(2,0,2),(3,4,1)]),(12,[(3,2,3),(1,0,1)]),(12,[(2,0,2),(1,4,3)]),(12,[(2,0,2),(3,4,3)]),(11,[(2,0,3)]),(12,[(3,0,1),(1,2,3)]),(12,[(3,0,2),(1,4,3)]),(15,[(1,0,3)]),(10,[(3,1,2),(3,4,3)]),(7,[(1,0,2),(1,1,2)]),(7,[(0,1,2),(1,3,0)]),(7,[(1,1,2),(2,3,0)]),(7,[(2,0,2),(1,3,1)]),(7,[(1,0,2)]),(7,[(0,0,1),(1,3,2)]),(12,[(3,0,1),(1,0,3)]),(8,[(3,1,2)]),(7,[(2,1,2),(3,3,0)]),(12,[(1,0,3),(0,0,3)]),(15,[(0,0,3)]),(12,[(1,0,3),(1,2,3)]),(3,[(3,0,1)]),(3,[(0,0,2),(1,0,2)]),(11,[(1,1,3)]),(15,[(2,0,3)]),(10,[(2,1,2),(1,4,3)]),(12,[(3,0,3),(3,2,3)]),(11,[(1,0,3)]),(12,[(1,2,3),(3,2,3)]),(12,[(1,0,3)]),(15,[]),(12,[(2,0,2)]),(12,[(3,0,2)]),(7,[(0,0,1)]),(12,[(1,0,3),(0,4,2)]),(12,[(3,0,2),(2,4,3)]),(12,[(1,2,3)]),(12,[(3,2,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,5,6,8,10,12,17,18,20,21,22,24,25,26,28,29],[0,3,4,7,9,11,13,14,16,19,23,27,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,32,64,256,1024,4096,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912]
def s14_QM : List Nat := [1,8,16,128,512,2048,8192,16384,65536,524288,8388608,134217728,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 154 154 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,30,38,2,6,19,20,8,22,44,84,90,70,31,37,35],[17,25,63,88,56,75,55,18,83,104,23,39,26,129,87,52],[28,33,74,114,3,54,7,101,51,123,146,86,91,21,98,131],[85,96,121,76,68,10,36,78,16,58,69,48,49,89,112,137],[64,103,81,95,145,57,93,94,92,127,139,60,190,97,125,102],[106,99,111,115,79,152,47,71,42,43,66,50,113,0,193,117],[109,204,124,143,29,180,196,136,156,159,163,165,175,191,53,140],[147,161,167,223,241,110,325,154,155,160,164,166,174,206,232,107],[153,162,168,181,197,234,262,303,465,499,157,158,24,173,176,178],[183,185,186,187,45,194,46,212,59,213,218,224,229,231,239,260],[261,263,265,272,330,118,443,27,171,184,188,189,195,201,203,214],[215,216,227,235,238,240,245,254,116,170,177,192,198,202,205,207],[208,209,210,217,221,222,228,230,233,242,256,100,275,327,356,357],[419,456,179,182,199,200,211,244,247,80,248,252,253,258,108,268],[269,270,271,285,302,304,326,328,120,351,384,444,482,524,169,172],[220,225,226,236,237,243,249,251,257,259,105,273,274,276,282,284],[287,307,331,347,355,385,387,388,393,396,414]]
def s14_d_3 : List (List Nat) := [[w59,w2,w60,w61],[w62,w2,w63,w61],[w64,w9,w60,w13],[w62,w2,w60,w61],[w2,w65,w66,w67],[w68,w0,w2,w66],[w69,w70,w2,w13],[w70,w2,w71,w39],[w72,w70,w0,w2],[w73,w70,w2,w71],[w70,w74,w2,w71],[w75,w70,w0,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [559]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 12 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w77,w9,w3,w45,w39],[w78,w2,w9,w45,w61],[w79,w80,w2,w3,w61],[w0,w2,w81,w39,w61],[w73,w0,w2,w81,w61],[w62,w0,w2,w3,w61],[w0,w2,w81,w82,w61],[w0,w83,w13,w82,w61],[w84,w0,w2,w81,w61],[w77,w32,w0,w85,w39],[w62,w32,w0,w2,w61],[w86,w32,w80,w13,w61],[w62,w0,w2,w5,w61],[w70,w0,w9,w5,w39],[w59,w0,w2,w87,w61],[w79,w57,w2,w60,w61],[w88,w0,w2,w5,w89],[w62,w0,w2,w5,w90],[w0,w2,w87,w13,w91],[w62,w77,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 6 [10772847783984]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w92,w0,w2,w5,w82],[w86,w77,w80,w5,w13],[w92,w0,w2,w87,w13],[w62,w0,w2,w93,w61],[w62,w0,w2,w94,w61],[w62,w0,w2,w5,w95],[w62,w0,w2,w96,w5],[w62,w0,w2,w97,w61],[w2,w9,w60,w13,w89],[w64,w0,w9,w87,w13],[w84,w0,w2,w87,w89],[w2,w9,w60,w13,w98],[w79,w84,w2,w60,w61],[w62,w0,w2,w87,w61],[w62,w0,w2,w5,w89],[w62,w0,w2,w5,w98],[w62,w99,w2,w5,w61],[w62,w0,w55,w5,w61],[w62,w0,w2,w100,w61],[w62,w0,w2,w101,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 8 [16128221500159491391,68948178911949824]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w62,w0,w2,w5,w102],[w62,w0,w2,w103,w5],[w79,w99,w2,w5,w102],[w79,w0,w55,w101,w61],[w79,w0,w2,w100,w102],[w99,w2,w104,w13,w61],[w99,w2,w105,w13,w61],[w106,w99,w2,w13,w61],[w107,w0,w108,w13,w61],[w86,w8,w109,w13,w61],[w110,w0,w55,w5,w13],[w0,w83,w45,w39,w61],[w111,w0,w3,w13,w61],[w112,w0,w2,w39,w61],[w0,w2,w113,w66,w39],[w114,w0,w2,w66,w39],[w114,w73,w0,w2,w66],[w2,w65,w66,w13],[w0,w2,w113,w66,w67],[w114,w0,w2,w66,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 14 [12506511522874589407,430885823715479028,32303]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w114,w115,w0,w2,w66],[w32,w70,w2,w13,w45],[w111,w32,w0,w13,w61],[w32,w70,w0,w2,w39],[w73,w32,w70,w0,w2],[w116,w117,w0,w13,w61],[w73,w118,w0,w13,w119],[w120,w108,w2,w13,w61],[w121,w2,w5,w13,w45],[w120,w2,w122,w13,w61],[w120,w123,w2,w13,w61],[w120,w2,w124,w5,w13],[w120,w121,w2,w5,w13],[w125,w126,w2,w45,w61],[w2,w127,w13,w45,w61],[w70,w2,w5,w45,w39],[w75,w70,w2,w13,w45],[w77,w0,w128,w45,w39],[w129,w0,w130,w5,w39],[w131,w80,w5,w45,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 5 [1007681377355562543,1232]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w77,w0,w108,w45,w39],[w86,w132,w45,w39,w61],[w111,w0,w133,w13,w61],[w111,w0,w134,w13,w61],[w111,w0,w135,w13,w61],[w111,w0,w108,w13,w61],[w86,w0,w2,w136,w13],[w42,w75,w70,w2,w13],[w137,w2,w138,w13,w61],[w139,w137,w2,w13,w61],[w140,w0,w128,w2,w13],[w131,w0,w55,w5,w141],[w131,w0,w126,w5,w39],[w131,w70,w0,w5,w39],[w75,w70,w0,w2,w39],[w73,w75,w70,w0,w2],[w57,w70,w2,w71,w13],[w70,w0,w2,w142,w13],[w75,w70,w2,w71,w13],[w70,w0,w2,w71,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 15 [17451205555415671796,16144840818215235427,13681724493234372831,5]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w70,w2,w71,w13],[w75,w70,w74,w0,w2],[w143,w0,w2,w5,w61],[w116,w0,w144,w5,w13],[w116,w0,w145,w5,w13],[w116,w146,w0,w5,w13],[w116,w0,w63,w13,w61],[w147,w148,w2,w5,w13],[w77,w147,w2,w5,w13],[w147,w144,w2,w5,w13],[w0,w99,w2,w149,w13],[w0,w150,w128,w2,w13],[w0,w151,w2,w5,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 12) (nx := s14_x_3) (decHints s14_P 11 [16144839373427297180,4608307422736285919,14683632]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := ((s14_d_4_0 ++ (s14_d_4_1 ++ s14_d_4_2)) ++ (s14_d_4_3 ++ (s14_d_4_4 ++ s14_d_4_5)))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append s14_l_4_0 (LevelN_append s14_l_4_1 s14_l_4_2)) (LevelN_append s14_l_4_3 (LevelN_append s14_l_4_4 s14_l_4_5)))
def s14_x_4 := toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4 : 113 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w2,w9,w3,w45,w39,w61],[w73,w2,w9,w3,w45,w61],[w152,w9,w3,w13,w45,w61],[w86,w9,w3,w13,w45,w61],[w2,w85,w9,w3,w45,w61],[w79,w2,w9,w3,w45,w61],[w80,w2,w9,w3,w13,w61],[w79,w0,w2,w3,w39,w61],[w99,w2,w9,w3,w13,w61],[w0,w78,w2,w9,w13,w61],[w79,w73,w0,w2,w3,w61],[w0,w2,w85,w3,w82,w61],[w79,w0,w2,w3,w82,w61],[w80,w2,w3,w13,w82,w61],[w86,w0,w3,w13,w82,w61],[w0,w2,w9,w81,w13,w61],[w79,w84,w0,w2,w3,w61],[w79,w0,w2,w81,w13,w61],[w0,w2,w81,w13,w61],[w0,w2,w132,w9,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 47 [7295832306655366207,18248382087028866351,15201569550064561925,5756434096719947327,17999137300332560230,2747485642579956]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w32,w80,w2,w9,w13,w61],[w77,w32,w0,w9,w13,w39],[w32,w0,w2,w85,w39,w61],[w79,w32,w0,w2,w39,w61],[w32,w99,w2,w9,w13,w61],[w79,w73,w32,w0,w2,w61],[w77,w32,w0,w2,w85,w13],[w77,w32,w0,w2,w13,w82],[w79,w77,w32,w0,w2,w13],[w84,w77,w32,w0,w2,w13],[w32,w0,w2,w85,w82,w61],[w79,w32,w0,w2,w82,w61],[w32,w80,w2,w13,w82,w61],[w86,w32,w0,w13,w82,w61],[w79,w84,w32,w0,w2,w61],[w79,w153,w0,w2,w13,w61],[w79,w154,w0,w2,w13,w61],[w79,w32,w0,w2,w13,w98],[w77,w0,w9,w5,w45,w39],[w0,w2,w85,w5,w82,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 41 [4105988250437365558,17327349456254140207,17938945895735191283,10589591305156517062,339623034652]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w86,w77,w0,w9,w5,w13],[w86,w0,w2,w85,w5,w61],[w79,w86,w0,w2,w5,w61],[w86,w99,w9,w5,w13,w61],[w86,w0,w9,w135,w13,w61],[w86,w0,w108,w9,w13,w61],[w86,w0,w85,w9,w5,w61],[w79,w86,w0,w9,w5,w61],[w77,w0,w2,w85,w5,w45],[w79,w77,w0,w2,w5,w45],[w79,w84,w0,w2,w5,w61],[w0,w155,w55,w9,w5,w13],[w77,w0,w55,w9,w5,w13],[w79,w0,w2,w55,w5,w61],[w80,w55,w9,w5,w13,w61],[w156,w0,w55,w9,w5,w13],[w0,w55,w85,w9,w5,w61],[w79,w0,w55,w9,w5,w61],[w157,w0,w155,w9,w5,w13],[w79,w57,w0,w155,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 17 [5704655611933778987,1904640629883568]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w77,w57,w0,w9,w5,w39],[w70,w0,w2,w9,w5,w13],[w79,w77,w57,w0,w2,w5],[w79,w59,w0,w2,w5,w61],[w79,w57,w0,w2,w97,w61],[w79,w57,w0,w2,w87,w61],[w79,w57,w0,w2,w5,w98],[w77,w158,w9,w5,w13,w39],[w80,w0,w2,w85,w5,w61],[w79,w80,w0,w2,w5,w61],[w77,w80,w9,w5,w13,w39],[w80,w2,w9,w5,w13,w159],[w80,w144,w2,w9,w5,w13],[w80,w2,w85,w9,w5,w61],[w79,w80,w2,w9,w5,w61],[w77,w0,w85,w9,w5,w39],[w77,w0,w85,w5,w39],[w79,w77,w0,w9,w5,w39],[w77,w0,w160,w5,w13,w39],[w99,w2,w9,w161,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 32 [5702135433772865343,17612518186715956983,17506636668851237842,301725889536]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w99,w128,w2,w9,w13,w61],[w79,w0,w99,w2,w5,w61],[w99,w2,w9,w162,w13,w61],[w163,w99,w2,w9,w13,w61],[w99,w2,w85,w9,w5,w61],[w79,w99,w2,w9,w5,w61],[w164,w128,w2,w9,w13,w61],[w0,w128,w2,w13,w82,w61],[w0,w128,w2,w165,w13,w61],[w79,w73,w0,w2,w161,w61],[w79,w73,w0,w128,w2,w61],[w79,w0,w128,w2,w13,w61],[w79,w88,w0,w2,w5,w61],[w79,w73,w0,w2,w97,w61],[w79,w73,w0,w2,w87,w61],[w79,w73,w0,w2,w5,w89],[w79,w73,w0,w2,w5,w98],[w0,w2,w85,w5,w82,w90],[w79,w0,w2,w5,w82,w90],[w80,w2,w5,w13,w82,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 25 [54044030089053760,2368754925408088258,8039503644164351993,176829]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w86,w0,w5,w13,w82,w90],[w0,w2,w9,w5,w13,w91],[w79,w84,w0,w2,w5,w90],[w79,w0,w2,w97,w13,w90],[w79,w0,w2,w87,w13,w90],[w79,w0,w2,w5,w13,w91],[w77,w0,w2,w85,w5,w82],[w79,w77,w0,w2,w5,w82],[w77,w80,w2,w5,w13,w82],[w86,w77,w0,w5,w13,w82],[w92,w0,w2,w9,w5,w13],[w79,w84,w77,w0,w2,w5],[w79,w92,w0,w2,w5,w13],[w79,w77,w0,w2,w87,w13],[w0,w2,w85,w5,w166,w61],[w79,w167,w0,w2,w5,w61],[w84,w0,w2,w5,w168,w61],[w0,w2,w169,w5,w82,w61],[w0,w2,w85,w87,w13,w61],[w62,w0,w2,w9,w5,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 34 [17998602913073426219,1509373602124668747,5706411657105945899,1509654947701088033,871885886303]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w62,w0,w2,w5,w13,w61],[w80,w2,w85,w5,w82,w61],[w86,w0,w85,w5,w82,w61],[w62,w0,w2,w85,w5,w61],[w62,w0,w2,w5,w82,w61],[w62,w0,w2,w5,w61],[w86,w80,w9,w5,w13,w61],[w0,w2,w101,w13,w82,w61],[w86,w80,w0,w5,w13,w61],[w80,w2,w5,w13,w82,w159],[w80,w144,w2,w5,w13,w82],[w86,w80,w2,w5,w13,w61],[w0,w108,w2,w13,w82,w61],[w86,w0,w108,w2,w13,w61],[w86,w0,w135,w13,w82,w61],[w86,w0,w108,w13,w82,w61],[w0,w2,w9,w97,w13,w89],[w79,w84,w0,w2,w97,w61],[w0,w2,w9,w87,w13,w89],[w0,w2,w9,w87,w13,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 26 [17843057212317715206,4550321655804473250,9581039209745134768,1794295490541727]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w79,w2,w9,w60,w13,w61],[w79,w84,w0,w2,w87,w61],[w84,w0,w2,w87,w13,w61],[w79,w64,w0,w9,w5,w13],[w79,w84,w0,w2,w5,w89],[w79,w84,w0,w2,w5,w98],[w79,w0,w2,w101,w13,w61],[w79,w62,w0,w2,w5,w61],[w84,w62,w0,w2,w5,w61],[w79,w84,w99,w2,w5,w61],[w79,w84,w0,w55,w5,w61],[w79,w84,w0,w2,w100,w61],[w79,w84,w0,w2,w101,w61],[w79,w84,w0,w2,w5,w102],[w79,w84,w0,w2,w103,w5],[w0,w2,w165,w87,w13,w61],[w0,w2,w97,w13,w89],[w79,w170,w0,w2,w13,w61],[w79,w0,w2,w60,w13,w61],[w79,w64,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 66 [18334019905552513183,8022589559248268661,9581794274333157119,17455690405348046943,3391757524934012680,3670872439988888571,10484125924657068367,13627627245086628288,17997182389817214646,916116571849736117]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w99,w55,w9,w5,w13,w61],[w99,w2,w9,w100,w13,w61],[w99,w2,w101,w9,w13,w61],[w99,w2,w9,w5,w13,w102],[w99,w2,w9,w103,w5,w13],[w0,w55,w9,w100,w13,w61],[w0,w55,w101,w9,w13,w61],[w0,w55,w9,w103,w5,w13],[w0,w2,w9,w100,w13,w102],[w0,w2,w101,w9,w13,w102],[w0,w2,w101,w9,w103,w13],[w163,w0,w99,w2,w13,w61],[w171,w0,w9,w5,w13,w61],[w171,w9,w5,w172,w13,w61],[w171,w0,w5,w173,w13,w61],[w174,w0,w9,w5,w13,w61],[w73,w0,w24,w13,w39,w61],[w73,w0,w2,w175,w13,w61],[w0,w128,w2,w13,w176,w61],[w73,w0,w2,w161,w176,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 23 [316425921425522758,9360240959115990260,0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w73,w0,w128,w2,w176,w61],[w0,w108,w2,w13,w176,w61],[w31,w4,w80,w5,w13,w61],[w80,w107,w2,w5,w13,w61],[w31,w80,w144,w2,w5,w13],[w31,w0,w128,w13,w39,w61],[w86,w0,w128,w2,w13,w61],[w31,w99,w2,w161,w13,w61],[w31,w99,w128,w2,w13,w61],[w177,w99,w2,w5,w13,w61],[w31,w99,w2,w162,w13,w61],[w31,w163,w99,w2,w13,w61],[w73,w0,w2,w104,w13,w61],[w57,w0,w155,w2,w5,w178],[w86,w107,w0,w5,w13,w61],[w86,w8,w0,w135,w13,w61],[w86,w8,w0,w108,w13,w61],[w8,w0,w155,w55,w5,w13],[w177,w0,w55,w5,w13,w61],[w156,w8,w0,w55,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 21 [2880789889859651141,2950841994660198815,1660203506]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w80,w2,w3,w13,w45,w61],[w86,w0,w3,w13,w39,w61],[w80,w2,w3,w45,w39,w61],[w0,w152,w3,w45,w39,w61],[w86,w0,w3,w45,w39,w61],[w137,w2,w3,w13,w45,w61],[w0,w2,w179,w13,w45,w61],[w40,w86,w0,w3,w13,w61],[w0,w78,w2,w45,w61],[w0,w152,w3,w13,w82,w61],[w0,w2,w60,w13,w45,w61],[w180,w86,w0,w3,w13,w61],[w0,w83,w2,w13,w45,w61],[w86,w0,w83,w2,w13,w61],[w0,w126,w2,w3,w39,w61],[w0,w2,w66,w13,w39],[w0,w78,w2,w13,w90],[w73,w0,w2,w66,w13],[w0,w2,w113,w66,w13],[w0,w2,w66,w13,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 128 [4613427889477911907,17370120929024136180,2664374299173916416,7202951522633649984,15051943978947466383,14401516066469239498,15526951428159699898,6545328516039232218,12509649509786766791,8717512297137492799,18209651277375054069,5392836215621423008,14265937828152792463,17714335008759418541,9063371164792971221,12514568667823628204,942061]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_11 : List (List Nat) := [[w114,w0,w2,w66,w13],[w115,w0,w2,w66,w13],[w181,w182,w0,w2,w5,w13],[w0,w2,w5,w13,w183],[w182,w32,w0,w13,w39,w61],[w184,w182,w32,w0,w2,w13],[w181,w182,w32,w0,w2,w13],[w32,w0,w2,w13,w183],[w32,w0,w185,w2,w13],[w77,w32,w0,w186,w13],[w32,w57,w2,w45,w39,w61],[w77,w32,w57,w2,w13,w45],[w32,w80,w2,w13,w45,w61],[w73,w32,w0,w45,w39,w61],[w86,w32,w0,w13,w39,w61],[w32,w80,w2,w45,w39,w61],[w32,w0,w152,w45,w39,w61],[w86,w32,w0,w45,w39,w61],[w77,w32,w0,w2,w45,w39],[w32,w137,w2,w13,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_11 : LevelN true s14_T 5 s14_d_5_11 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 106 [15222016330586325493,12500011863513627354,12525370337472806495,12499649149229903221,14614441584984174044,12486224309805306058,13627835073774644011,13865773788005446322,2264041986055721457,15131176792319458493,14318834064956399563,7710280231534260705,6930762708614626155,577811001407]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_12 : List (List Nat) := [[w40,w86,w32,w0,w13,w61],[w73,w118,w0,w2,w45,w61],[w73,w163,w0,w2,w45,w61],[w73,w32,w0,w130,w2,w61],[w73,w77,w32,w0,w2,w45],[w32,w0,w152,w13,w82,w61],[w180,w86,w32,w0,w13,w61],[w86,w187,w0,w2,w13,w61],[w86,w163,w0,w2,w13,w61],[w86,w77,w32,w0,w2,w13],[w32,w0,w155,w2,w55,w13],[w77,w32,w0,w2,w55,w13],[w156,w32,w0,w2,w55,w13],[w32,w157,w0,w155,w2,w13],[w32,w57,w0,w155,w2,w39],[w32,w0,w126,w2,w39,w61],[w77,w32,w57,w0,w2,w39],[w73,w77,w32,w57,w0,w2],[w32,w57,w70,w0,w2,w13],[w32,w70,w0,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_12 : LevelN true s14_T 5 s14_d_5_12 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 41 [12711399500393149547,2088387952215000758,17941029664393871583,16552276190510364808,17420429137771761137,16902994730839]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_13 : List (List Nat) := [[w116,w32,w0,w13,w39,w61],[w116,w32,w0,w13,w61],[w32,w80,w0,w144,w2,w13],[w77,w32,w80,w0,w2,w13],[w118,w0,w2,w13,w39,w61],[w73,w77,w32,w0,w13,w39],[w118,w0,w99,w2,w13,w61],[w73,w188,w118,w0,w2,w13],[w73,w77,w118,w0,w2,w13],[w118,w0,w2,w13,w90],[w77,w118,w0,w2,w13],[w77,w32,w0,w99,w2,w13],[w120,w189,w2,w5,w13,w45],[w120,w152,w2,w5,w13,w61],[w86,w120,w2,w5,w13,w61],[w77,w120,w2,w5,w13,w45],[w190,w120,w2,w5,w13,w61],[w120,w2,w191,w5,w13,w61],[w192,w120,w2,w5,w13,w61],[w120,w193,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_13 : LevelN true s14_T 5 s14_d_5_13 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 65 [8304883025297789151,13807310758479755264,1008732782403719093,894926650279272419,5798022437441421504,18257546336001389821,18253211678403691508]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_14 : List (List Nat) := [[w120,w189,w2,w5,w13],[w77,w120,w2,w5,w13],[w126,w2,w5,w45,w61],[w56,w108,w2,w13,w45,w61],[w194,w195,w0,w2,w5,w13],[w125,w0,w126,w2,w13,w61],[w86,w0,w55,w5,w13,w61],[w86,w57,w0,w5,w39,w61],[w70,w0,w2,w5,w13,w45],[w77,w57,w2,w5,w45,w39],[w57,w108,w2,w13,w45,w61],[w70,w2,w5,w13,w45],[w2,w196,w15,w5,w45,w61],[w197,w2,w15,w5,w45,w61],[w0,w198,w2,w5,w45,w61],[w199,w0,w200,w2,w13,w61],[w80,w2,w5,w13,w45,w159],[w80,w144,w2,w5,w13,w45],[w73,w80,w2,w5,w45,w61],[w80,w2,w5,w13,w45,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_14 : LevelN true s14_T 5 s14_d_5_14 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 47 [1969759121059528533,13329563261317887871,17632144528194713999,17348412702711553879,17588525905566627016,12999580129889820657,176820]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_15 : List (List Nat) := [[w77,w80,w2,w5,w13,w45],[w0,w128,w2,w45,w39,w61],[w73,w77,w0,w5,w45,w39],[w0,w130,w5,w39,w61],[w86,w0,w5,w13,w39,w90],[w86,w77,w0,w5,w13,w39],[w86,w0,w135,w13,w39,w61],[w86,w0,w108,w13,w39,w61],[w86,w0,w201,w5,w39,w61],[w77,w158,w2,w5,w45,w39],[w158,w2,w202,w5,w45,w61],[w80,w2,w5,w45,w39,w159],[w80,w144,w2,w5,w45,w39],[w80,w2,w5,w45,w39,w90],[w77,w80,w2,w5,w45,w39],[w0,w152,w5,w203,w39,w61],[w0,w108,w2,w45,w39,w61],[w86,w0,w5,w45,w39,w90],[w86,w77,w0,w5,w45,w39],[w86,w0,w135,w45,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_15 : LevelN true s14_T 5 s14_d_5_15 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 41 [175358975369540277,1265563184983093871,5791980049962579186,4251824137002383,12926323853903]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_16 : List (List Nat) := [[w86,w0,w108,w45,w39,w61],[w86,w0,w204,w5,w39,w61],[w86,w0,w137,w5,w13,w61],[w137,w2,w205,w13,w45,w61],[w154,w137,w2,w13,w45,w61],[w86,w88,w0,w5,w13,w61],[w40,w86,w0,w135,w13,w61],[w40,w86,w0,w108,w13,w61],[w77,w0,w128,w2,w13,w45],[w129,w0,w130,w2,w5,w13],[w0,w99,w130,w2,w5,w61],[w0,w130,w2,w161,w45,w61],[w73,w109,w0,w2,w45,w61],[w0,w128,w130,w2,w45,w61],[w73,w77,w0,w128,w2,w45],[w73,w129,w0,w130,w2,w5],[w129,w0,w130,w2,w5,w45],[w0,w130,w2,w5,w82,w61],[w86,w0,w130,w2,w5,w61],[w77,w0,w130,w2,w5,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_16 : LevelN true s14_T 5 s14_d_5_16 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 23 [5415284467020040176,4787081997551027023,3138896719]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_17 : List (List Nat) := [[w73,w0,w108,w2,w45,w61],[w206,w0,w2,w5,w45,w61],[w111,w0,w5,w13,w61],[w86,w111,w0,w5,w13,w61],[w180,w86,w0,w135,w13,w61],[w180,w86,w0,w108,w13,w61],[w86,w2,w132,w13,w45,w61],[w0,w108,w2,w13,w45,w90],[w77,w0,w108,w2,w13,w45],[w86,w0,w5,w207,w13,w61],[w0,w99,w108,w2,w13,w61],[w86,w0,w2,w101,w13,w61],[w84,w0,w108,w2,w13,w61],[w86,w109,w0,w2,w13,w61],[w86,w0,w2,w135,w13,w90],[w86,w0,w2,w132,w13,w61],[w86,w0,w108,w2,w13,w90],[w86,w77,w0,w108,w2,w13],[w86,w0,w5,w208,w13,w61],[w0,w209,w5,w13,w45,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_17 : LevelN true s14_T 5 s14_d_5_17 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 41 [9161722143060771947,1099845432423454710,434112088381425648,9195513405207420779,39695079992622851]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_18 : List (List Nat) := [[w80,w2,w165,w5,w13,w61],[w77,w0,w165,w5,w13,w39],[w210,w0,w165,w5,w13,w39],[w0,w165,w201,w5,w39,w61],[w40,w210,w0,w165,w5,w13],[w0,w165,w5,w208,w13,w61],[w42,w70,w2,w5,w13],[w80,w59,w2,w5,w13,w61],[w42,w80,w144,w2,w5,w13],[w42,w77,w80,w2,w5,w13],[w140,w0,w2,w5,w13,w39],[w42,w137,w2,w205,w13,w61],[w42,w154,w137,w2,w13,w61],[w42,w77,w0,w128,w2,w13],[w73,w140,w0,w2,w5,w13],[w131,w0,w2,w55,w5,w13],[w131,w0,w55,w5,w13],[w0,w126,w2,w55,w5,w61],[w70,w0,w2,w55,w5,w13],[w0,w55,w15,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_18 : LevelN true s14_T 5 s14_d_5_18 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 40 [17783918693323057939,12393500817992462065,5461168375642246303,12989599908478274347,5162435297972]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_19 : List (List Nat) := [[w0,w22,w55,w5,w13,w211],[w4,w0,w55,w5,w13,w90],[w0,w212,w55,w5,w13,w61],[w4,w0,w55,w5,w13,w211],[w131,w157,w0,w5,w13],[w57,w0,w2,w60,w13,w61],[w0,w126,w2,w5,w39,w213],[w131,w57,w0,w2,w5,w39],[w131,w57,w0,w5,w39],[w131,w70,w0,w2,w5,w13],[w131,w57,w0,w2,w5,w141],[w0,w126,w155,w2,w5,w39],[w0,w2,w214,w5,w13,w215],[w197,w57,w0,w2,w5,w61],[w216,w57,w0,w2,w5,w61],[w4,w0,w217,w2,w5,w13],[w70,w0,w2,w5,w13,w39],[w125,w57,w0,w2,w39,w61],[w125,w57,w0,w126,w2,w61],[w77,w57,w0,w126,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_19 : LevelN true s14_T 5 s14_d_5_19 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 53 [5269090566778068852,16078688271543876382,7804069178525218544,5428085556611667052,11487759002706594996,11466996163115664062,16138663934]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_20 : List (List Nat) := [[w0,w126,w2,w5,w82,w61],[w80,w0,w126,w2,w5,w61],[w0,w126,w2,w218,w39,w61],[w125,w0,w126,w2,w39,w61],[w0,w217,w2,w5,w39],[w57,w70,w0,w2,w5,w39],[w70,w0,w2,w5,w39],[w219,w0,w2,w5,w39,w61],[w73,w70,w0,w2,w5],[w57,w75,w70,w0,w2,w13],[w70,w0,w2,w5,w13,w220],[w75,w70,w0,w2,w13],[w0,w2,w196,w5,w221,w61],[w197,w222,w0,w2,w5,w61],[w223,w0,w2,w5,w13,w224],[w116,w158,w0,w5,w13,w61],[w116,w80,w0,w5,w13,w61],[w116,w0,w225,w13,w39,w61],[w226,w116,w0,w5,w13,w61],[w116,w0,w227,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_20 : LevelN true s14_T 5 s14_d_5_20 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 72 [2180145888262640899,17951194144684244383,4901120426685009776,6626471032914219508,13830569800214903951,17415150334497510844,14246504037511748551,18419603713913371833,13772293722383290299,263181]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_21 : List (List Nat) := [[w228,w116,w0,w5,w13,w61],[w116,w229,w0,w5,w13,w61],[w116,w0,w225,w13,w61],[w73,w230,w0,w13,w39,w61],[w147,w2,w5,w13,w61],[w77,w158,w2,w5,w13,w82],[w158,w2,w201,w5,w82,w61],[w158,w2,w5,w172,w39,w61],[w158,w2,w5,w231,w13,w61],[w232,w0,w2,w5,w39,w61],[w80,w147,w2,w5,w13,w61],[w233,w80,w144,w2,w5,w13],[w233,w77,w80,w2,w5,w13],[w0,w2,w234,w5,w39,w61],[w131,w80,w0,w5,w13,w39],[w80,w99,w2,w5,w13,w61],[w80,w0,w128,w2,w13,w61],[w0,w235,w2,w5,w13,w39],[w80,w2,w5,w172,w39,w61],[w80,w2,w5,w231,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_21 : LevelN true s14_T 5 s14_d_5_21 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 40 [354643095393026308,13041104374339732591,13039732259085618207,2360522159894896453,6]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_22 : List (List Nat) := [[w80,w0,w2,w101,w13,w61],[w131,w80,w0,w2,w5,w13],[w80,w0,w2,w236,w5,w13],[w80,w0,w235,w2,w5,w13],[w80,w2,w5,w172,w13,w61],[w77,w0,w99,w5,w13,w39],[w77,w0,w128,w13,w39],[w171,w0,w5,w13,w39,w61],[w171,w0,w5,w172,w39,w61],[w154,w0,w2,w13,w82,w61],[w109,w0,w99,w2,w13,w61],[w109,w99,w2,w13,w61],[w77,w0,w99,w128,w2,w13],[w163,w0,w2,w13,w82,w61],[w0,w99,w2,w162,w13,w90],[w163,w0,w99,w2,w13,w90],[w77,w163,w0,w99,w2,w13],[w77,w164,w0,w128,w2,w13],[w73,w0,w150,w2,w5,w13],[w163,w109,w0,w2,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_22 : LevelN true s14_T 5 s14_d_5_22 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 54 [12849943139367608100,2604503288311597908,6944574943579795524,9231799772129124278,12970380174502086573,292598]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_23 : List (List Nat) := [[w237,w73,w109,w0,w2,w61],[w0,w2,w132,w13,w90],[w77,w0,w2,w132,w13],[w0,w151,w2,w5,w13],[w238,w174,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_23 : LevelN true s14_T 5 s14_d_5_23 := levelStep_fast (nl := 113) (nx := s14_x_4) (decHints s14_P 42 [13221122307485663236,4612883161472917372,18211099708338393156,15348513467618140189,22594378938]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := ((((s14_d_5_0 ++ (s14_d_5_1 ++ s14_d_5_2)) ++ (s14_d_5_3 ++ (s14_d_5_4 ++ s14_d_5_5))) ++ ((s14_d_5_6 ++ (s14_d_5_7 ++ s14_d_5_8)) ++ (s14_d_5_9 ++ (s14_d_5_10 ++ s14_d_5_11)))) ++ (((s14_d_5_12 ++ (s14_d_5_13 ++ s14_d_5_14)) ++ (s14_d_5_15 ++ (s14_d_5_16 ++ s14_d_5_17))) ++ ((s14_d_5_18 ++ (s14_d_5_19 ++ s14_d_5_20)) ++ (s14_d_5_21 ++ (s14_d_5_22 ++ s14_d_5_23)))))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 (LevelN_append s14_l_5_1 s14_l_5_2)) (LevelN_append s14_l_5_3 (LevelN_append s14_l_5_4 s14_l_5_5))) (LevelN_append (LevelN_append s14_l_5_6 (LevelN_append s14_l_5_7 s14_l_5_8)) (LevelN_append s14_l_5_9 (LevelN_append s14_l_5_10 s14_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_12 (LevelN_append s14_l_5_13 s14_l_5_14)) (LevelN_append s14_l_5_15 (LevelN_append s14_l_5_16 s14_l_5_17))) (LevelN_append (LevelN_append s14_l_5_18 (LevelN_append s14_l_5_19 s14_l_5_20)) (LevelN_append s14_l_5_21 (LevelN_append s14_l_5_22 s14_l_5_23)))))
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 465 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w2,w9,w3,w13,w45,w61],[w0,w2,w9,w3,w13,w39,w61],[w73,w0,w2,w9,w3,w13,w61],[w0,w2,w85,w9,w3,w13,w61],[w0,w2,w9,w3,w13,w82,w61],[w0,w2,w3,w13,w82,w61],[w79,w0,w2,w9,w3,w13,w61],[w79,w0,w2,w3,w13,w61],[w84,w0,w2,w9,w3,w13,w61],[w32,w0,w2,w5,w13,w82,w61],[w79,w32,w0,w2,w5,w13,w61],[w32,w0,w2,w9,w13,w39,w61],[w73,w32,w0,w2,w9,w13,w61],[w77,w32,w0,w2,w9,w13],[w32,w0,w2,w85,w9,w13,w61],[w32,w0,w2,w85,w13,w61],[w32,w0,w2,w9,w13,w82,w61],[w32,w0,w2,w13,w82,w61],[w79,w32,w0,w2,w9,w13,w61],[w79,w32,w0,w2,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 306 [15199881822732148019,12972039206081982683,15371926485165466353,4341282247062388973,17597203545230462527,18284384745907106660,4552301343266829523,15366368807081623360,15381192224676462421,8092736934429876709,4347028128975510877,3472481189796052527,13775903188960750851,8587613916872115444,17743950731309428155,963020792867437555,6728484392642826847,2019407618924175456,17866728685966406359,11192347081718739795,8656185806725053315,4073373406215653148,11494587230895157736,8900326442927871480,17547026614409770680,2051881911633836853,11197635803823273756,6889229751737671005,8197052037619797848,10335591760153000075,9477845171405500543,16270299660403554360,9204156066172445680,37039602175]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w84,w32,w0,w2,w9,w13,w61],[w84,w32,w0,w2,w13,w61],[w57,w2,w9,w5,w13,w45,w61],[w0,w2,w9,w5,w45,w39,w61],[w73,w0,w2,w9,w5,w45,w61],[w0,w152,w9,w5,w13,w45,w61],[w0,w2,w9,w5,w13,w82,w61],[w86,w0,w2,w9,w5,w13,w61],[w86,w0,w9,w5,w13,w45,w61],[w86,w0,w9,w5,w13,w61],[w77,w0,w2,w9,w5,w13,w45],[w0,w2,w85,w9,w5,w45,w61],[w0,w2,w85,w5,w45,w61],[w79,w0,w2,w9,w5,w45,w61],[w79,w0,w2,w5,w45,w61],[w0,w2,w239,w5,w13,w45,w61],[w0,w2,w5,w13,w82,w61],[w84,w0,w2,w9,w5,w13,w61],[w57,w0,w55,w9,w5,w13,w61],[w0,w2,w55,w9,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 230 [8069079395434098748,13384610199099603727,9201102295209343839,5279257850453537863,3688785718050634815,835896830973779263,2094467710719734705,1727798526559846612,10732372142867954479,11092805007470825739,10556326061880838923,1404886664564740061,18138985297241653533,5536107274780668978,2413703945429767195,16353997947741610639,11039232778279293567,13515557343860559763,1961312937733363982,1125072608989889316,13020673642374496732,1117156646704951988,12984784776699719490,1086525454673449907,1223827704]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w0,w55,w9,w5,w13,w61],[w57,w157,w0,w9,w5,w13,w61],[w57,w0,w2,w5,w13,w82,w61],[w57,w0,w137,w2,w5,w13,w61],[w57,w0,w155,w2,w9,w5,w13],[w57,w0,w2,w9,w5,w39,w61],[w73,w57,w0,w2,w9,w5,w61],[w77,w57,w0,w2,w9,w5,w13],[w57,w0,w2,w85,w9,w5,w61],[w79,w57,w0,w2,w9,w5,w61],[w79,w57,w0,w2,w5,w13,w61],[w79,w57,w0,w2,w5,w61],[w4,w0,w2,w5,w13,w82,w61],[w79,w4,w0,w2,w5,w13,w61],[w158,w2,w9,w5,w13,w39,w61],[w80,w0,w2,w9,w5,w13,w61],[w80,w2,w9,w5,w13,w39,w61],[w80,w2,w9,w5,w13,w61],[w73,w0,w9,w5,w13,w39,w61],[w77,w0,w9,w5,w13,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 211 [1420133288815563697,8717596352911987014,4883586121823133476,3439374676648640753,17550388091416606425,2188555738144691397,12759035505724093201,1449333505460754419,4841114029138397171,6608521848652348365,12751413743613769427,13622825231859419385,17622510118753955003,6946785845544205154,4286494874854776928,1099389673078886299,12173599108249624824,13082699189525354559,4286290772203639059,12779448799239320501,1437986480745040201,31300454424506511,3815466357193185008,17826867]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w0,w2,w85,w9,w5,w39,w61],[w0,w2,w85,w5,w39,w61],[w79,w0,w2,w9,w5,w39,w61],[w79,w0,w2,w5,w39,w61],[w0,w2,w160,w5,w13,w39,w61],[w73,w99,w2,w9,w5,w13,w61],[w0,w99,w2,w9,w5,w13,w61],[w99,w2,w9,w5,w13,w61],[w73,w164,w2,w9,w5,w13,w61],[w73,w0,w2,w5,w13,w82,w61],[w73,w0,w2,w165,w5,w13,w61],[w73,w0,w2,w9,w161,w13,w61],[w73,w0,w128,w2,w9,w13,w61],[w0,w128,w2,w9,w13,w61],[w73,w0,w2,w85,w9,w5,w61],[w79,w73,w0,w2,w9,w5,w61],[w79,w73,w0,w2,w5,w13,w61],[w79,w73,w0,w2,w5,w61],[w0,w2,w85,w9,w5,w13,w90],[w0,w2,w9,w5,w13,w82,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 218 [14137637820248029055,10318577286060770044,904978251401925658,17953313556439776032,10448519367951978850,17987235504106904335,14714654900681881987,810958338148025153,15078572382819340187,4751742844854071808,836274920328467553,3508906878086774539,12337962323924220084,17730437201587122645,17648209135535885272,17623698106320834475,67554157562642664,5440229551068214752,14718659793729102348,1205476165728273579,1007038245295300620,70366128574106479,13358512672015776703,13454398282056838138,18212446096565690874,15114]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w0,w2,w5,w13,w82,w90],[w79,w0,w2,w9,w5,w13,w90],[w79,w0,w2,w5,w13,w90],[w84,w0,w2,w9,w5,w13,w90],[w77,w0,w2,w85,w9,w5,w13],[w77,w0,w2,w85,w5,w13],[w77,w0,w2,w9,w5,w13,w82],[w77,w0,w2,w5,w13,w82],[w79,w77,w0,w2,w9,w5,w13],[w79,w77,w0,w2,w5,w13],[w84,w77,w0,w2,w9,w5,w13],[w84,w77,w0,w2,w5,w13],[w0,w2,w9,w5,w13,w166,w61],[w167,w0,w2,w9,w5,w13,w61],[w0,w2,w240,w85,w5,w13,w61],[w0,w2,w240,w5,w13,w82,w61],[w79,w0,w2,w240,w5,w13,w61],[w84,w0,w2,w240,w5,w13,w61],[w0,w2,w9,w5,w13,w168,w61],[w0,w2,w9,w169,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 275 [2098052838011648853,789853698373152880,1081928302975470379,1259874233408753144,3096075055349977436,5431893241826946816,12820551592943992590,13123315570108857018,17461009973664026448,5711813033168147448,1374515653467930868,14069584097056891636,17560731726941818700,13902860351800897445,5718809751147191581,8102088966715798456,15290063790592686863,2157988860291870464,3148292182364589984,8607170618706694955,16937788982795370975,13150290977907106288,2100067973813435066,12974390326418423821,5149655322211599026,6864791999216567296,2117925274397635653,17726397222389809364,15015229859628635210,15409945025567312640,17746064426793749248,1084602315080469936,4697963]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w241,w0,w2,w85,w5,w13,w61],[w241,w0,w2,w5,w13,w82,w61],[w79,w241,w0,w2,w5,w13,w61],[w241,w84,w0,w2,w5,w13,w61],[w79,w0,w2,w85,w5,w13,w61],[w79,w0,w2,w9,w5,w13,w61],[w79,w0,w2,w5,w13,w61],[w84,w0,w2,w85,w9,w5,w61],[w0,w2,w85,w9,w5,w82,w61],[w0,w2,w85,w5,w13,w82,w61],[w0,w2,w85,w5,w82,w61],[w0,w2,w85,w9,w5,w13,w61],[w80,w2,w9,w5,w13,w82,w61],[w86,w0,w9,w5,w13,w82,w61],[w79,w0,w2,w9,w5,w82,w61],[w79,w0,w2,w5,w82,w61],[w84,w0,w2,w5,w13,w82,w61],[w80,w0,w2,w5,w13,w82,w61],[w80,w0,w2,w5,w13,w61],[w80,w2,w5,w13,w82,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 188 [14991645364666290221,12637114864371764544,8016755654286581574,956503944128836344,1373938939266564336,12815274860618776883,15182402967158088178,18090785957672446898,18167348218442518423,2086306793816862583,17311768729973026863,13775650888418496486,16096179481602901756,2157537870887319313,1287767653155446657,18126728118444567800,17984594807889473319,790859994310795012,1086264235445835119,6878106983378121180,91111158143991031,2237808883413364838,16408185004123927223,11002097055909765584,2578772399]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w86,w0,w2,w5,w13,w82,w61],[w86,w0,w2,w5,w13,w61],[w86,w0,w5,w13,w82,w61],[w0,w2,w201,w5,w13,w82,w61],[w0,w2,w242,w5,w13,w82,w61],[w79,w0,w2,w9,w97,w13,w61],[w79,w0,w2,w9,w87,w13,w61],[w0,w2,w9,w87,w13,w61],[w79,w0,w2,w9,w5,w13,w89],[w79,w0,w2,w9,w5,w13,w98],[w79,w84,w0,w2,w9,w5,w61],[w79,w84,w0,w2,w5,w13,w61],[w79,w84,w0,w2,w5,w61],[w79,w0,w137,w2,w5,w13,w61],[w79,w0,w2,w165,w5,w13,w61],[w79,w0,w2,w97,w13,w61],[w79,w0,w2,w87,w5,w13,w61],[w79,w0,w2,w87,w13,w61],[w79,w0,w2,w5,w13,w89],[w79,w0,w2,w5,w13,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 279 [7420946520944533341,7552569084850674479,13020664305551789926,795898778215887540,15055852270973222159,15679630615118149149,4333058709193056354,4764228793197010425,8223002694453109215,13871327704135015424,3279216436520640009,16078446570909834396,2440837893814547489,17978639238291014906,17994681445289800221,16081690106370323484,12669221665878703137,8222995821456596473,9798794515677061599,2530443762153880239,10373758614234855119,10591253472888977151,17920168970222170841,1108442658467304221,5096029440598521787,7142131599878456025,6888028989696716077,3255264899692863391,5989207632288427467,13387281504146739356,2270691602595682764,16080946480458817425,1582271817626376961,13598950453549390283,16983842820835774364,17850353433551028113,3313523287842474386,2242119022589474605,10790504032243527926,760137576671]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w79,w0,w2,w201,w5,w13,w61],[w84,w99,w2,w9,w5,w13,w61],[w84,w0,w55,w9,w5,w13,w61],[w84,w0,w2,w9,w100,w13,w61],[w84,w0,w2,w101,w9,w13,w61],[w0,w2,w101,w9,w13,w61],[w84,w0,w2,w9,w5,w13,w102],[w84,w0,w2,w9,w103,w5,w13],[w0,w99,w2,w5,w13,w61],[w0,w2,w55,w5,w13,w61],[w0,w2,w9,w5,w172,w13,w61],[w2,w9,w5,w172,w13,w61],[w0,w2,w9,w5,w173,w13,w61],[w0,w2,w5,w173,w13,w61],[w243,w0,w2,w9,w5,w13,w61],[w243,w0,w2,w5,w13,w61],[w0,w244,w2,w9,w5,w13,w61],[w0,w2,w9,w245,w5,w13,w61],[w0,w2,w246,w9,w5,w13,w61],[w0,w2,w24,w13,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 279 [3593770376665106013,16128267647971433979,16076216657004219953,4746608804032806705,17518434317165589569,1377525600186396765,1287762329785348575,3593666077373242873,68081922932273154,17636692046320190432,13904251550267548309,14934516030829117919,9291437587101326838,12989562060235988796,1449950122501329072,810479062599143197,2243554252568998672,4270632058844429140,1238602063612756751,17488235118694453939,72348739923140000,3315387167035494147,1071087057739186397,16167091083808869840,12750207729478454001,202663094364975798,1797495621484816,15182958923435012566,2157505889763675650,7856546184139112852,9291505491082747376,8036819998617403888,136665163717242761]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w73,w0,w2,w24,w13,w61],[w77,w0,w2,w24,w13],[w4,w0,w2,w5,w13,w176,w61],[w0,w2,w5,w176,w39,w61],[w73,w0,w2,w5,w13,w176,w61],[w73,w0,w2,w5,w176,w61],[w86,w0,w2,w5,w13,w176,w61],[w77,w0,w2,w5,w13,w176],[w0,w2,w201,w5,w13,w176,w61],[w0,w2,w247,w5,w13,w176,w61],[w0,w2,w248,w5,w39,w61],[w77,w0,w2,w248,w5,w13],[w31,w4,w0,w5,w13,w39,w61],[w0,w2,w55,w5,w13,w39,w61],[w31,w80,w2,w5,w13,w39,w61],[w31,w80,w2,w5,w13,w61],[w31,w73,w0,w5,w13,w39,w61],[w73,w86,w0,w2,w5,w13,w61],[w31,w73,w99,w2,w5,w13,w61],[w31,w99,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 270 [12717303920854677939,3447493821695794696,3459301723910937476,3351220727960852510,13559782022556649584,12795629462491586624,1396450139065858320,10606428730783927125,6690869386549665269,12682330825269295541,8001657470037794296,13434004209635644730,1202657995027331826,462519944757702941,12988683920071788726,12949349924400530355,4806514921715469810,1418966146413457631,12902615239491601332,3547503554763552446,1521641883772222909,12849296751212188597,11056136128959946227,2159714826124910404,5899491503821032517,13382254836970757621,9592087841589541296,2964935135]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w31,w73,w0,w2,w161,w13,w61],[w31,w73,w0,w128,w2,w13,w61],[w31,w0,w128,w2,w13,w61],[w0,w2,w5,w249,w13,w61],[w31,w2,w5,w172,w13,w61],[w0,w2,w3,w13,w178,w61],[w32,w0,w2,w13,w178,w61],[w0,w2,w5,w178,w45,w61],[w57,w0,w2,w5,w13,w178,w61],[w57,w0,w2,w5,w178,w61],[w80,w0,w2,w5,w13,w178,w61],[w32,w0,w250,w2,w13,w61],[w0,w250,w2,w5,w45,w61],[w0,w99,w2,w5,w13,w45,w61],[w8,w57,w2,w5,w13,w45,w61],[w86,w8,w0,w5,w13,w45,w61],[w86,w8,w0,w5,w13,w61],[w57,w80,w0,w2,w5,w13,w61],[w8,w57,w0,w55,w5,w13,w61],[w8,w0,w55,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 319 [16115319761539927403,2158357497249746241,16090870944746180421,934444944914001,16086858907814395919,67767440393698369,17293880971799564032,7196769865444626592,3936409994525698575,17296653997491039075,2162026897498890400,602842498733902351,4149236190270293,13118682091819567135,4468986268768136046,6276923281972089685,10453049510077216053,14734788632406655157,13474789160009534965,12949039920261690828,11128640227138520771,11183529122787770457,16749381550658873779,15758695791532290865,10106640561572661196,4053485011579515628,1568693003457499553,11074560742560964081,4283474726335745547,6034453314295551683,4270734006848446267,24317925855547]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w8,w57,w0,w155,w2,w5,w13],[w0,w2,w5,w13,w251,w61],[w32,w0,w2,w13,w39,w61],[w73,w32,w0,w2,w13,w61],[w0,w2,w5,w252,w39,w61],[w73,w0,w2,w5,w252,w61],[w253,w0,w2,w5,w13,w252,w61],[w253,w0,w2,w5,w13,w61],[w0,w2,w254,w5,w13,w61],[w255,w0,w2,w5,w39,w61],[w256,w0,w2,w5,w13,w39,w61],[w256,w0,w2,w5,w13,w61],[w0,w257,w2,w5,w13,w61],[w0,w2,w3,w13,w45,w39,w61],[w0,w2,w3,w45,w39,w61],[w40,w0,w2,w3,w13,w45,w61],[w73,w0,w2,w3,w45,w61],[w0,w152,w2,w3,w13,w45,w61],[w0,w2,w3,w13,w45,w82,w61],[w180,w0,w2,w3,w13,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 370 [6092512480388411892,267433527597006511,13021228891720003081,9823286837803228930,512315733179076536,18102704356146589947,12683314158165063816,3691632632291625401,6129418119584715009,1104839865670834995,10448360764280488449,7379376727396578057,15182958923339534336,4613158478493387016,5416424145181212736,368733403643652939,12814430912089440307,3098775638175121763,5062598133656800075,1801674372944029,5899763114239004673,4165789089991095067,3581824008527479645,17307882158860923701,5886503119213353801,3833986265421837087,7052509710978602243,2157430780765524056,1220773817568408726,6182628263730417435,17370177127491157311,1220494126552383504,15064326199254823183,16091561708369206616,16072141248187462241,15948888702285563745,3592286395]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w86,w0,w2,w3,w13,w45,w61],[w86,w0,w2,w3,w13,w61],[w0,w2,w55,w3,w13,w61],[w57,w0,w2,w3,w39,w61],[w0,w2,w239,w3,w13,w61],[w2,w239,w3,w13,w61],[w0,w2,w3,w13,w39,w82,w61],[w80,w0,w2,w3,w13,w39,w61],[w80,w0,w2,w3,w13,w61],[w0,w2,w3,w13,w39,w90],[w0,w137,w2,w3,w13,w61],[w0,w2,w179,w13,w61],[w0,w99,w2,w3,w13,w61],[w0,w78,w2,w13,w61],[w73,w0,w2,w3,w13,w90],[w0,w2,w66,w13],[w182,w0,w2,w5,w13,w61],[w0,w2,w5,w13,w258,w90],[w0,w2,w186,w5,w13,w61],[w32,w0,w2,w5,w45,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 593 [5693413038676216899,15428759818828904895,7389717996118231507,6269912482714099190,10817076549833890677,1104848452487908763,17673304658199990707,6282664361680330800,5887627691329523486,1103507114442158080,6072839600323628887,3867739740563215,3472309179808592904,13210592845433810651,12743784027423182046,17127431116764220861,16649232559221243969,16999714540690066893,8355614700449217748,11493737311932512719,6918743289855570931,9083512333251371254,6135624519355065335,599521975187005685,15765643084811846629,14401509874991071738,6157916049270497117,3678235151659703815,3268830513270209968,13528177482615182707,13671169923782262461,13959408842700521485,12744020422423151081,14906278908962540989,14896159132844019387,11197343193048403675,636644297709755803,230810253835804061,1963586130420659543,5670049466943472052,13889580642081038107,4666868425220475594,13740959324948938948,13892129794917403713,12491535888084025546,8205466907126188741,12469017870536634370,17992138639672540592,11936117557643982621,16083464671489009061,5124519621419069809,3995219978431590879,28825552860417468,17632351962255003649,13308289916942911261,18257319904256495624,12682419127172160725,12716881599157436423,13022565003529678855,13560570934740694204,17293893397451048207,12875810028061527888,3683781128021521588,32776]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w73,w32,w0,w2,w5,w45,w61],[w86,w32,w0,w2,w5,w13,w61],[w32,w0,w2,w55,w5,w13,w61],[w32,w57,w0,w2,w5,w39,w61],[w0,w259,w2,w5,w13,w39,w61],[w32,w80,w0,w2,w5,w13,w61],[w32,w0,w99,w2,w5,w13,w61],[w32,w0,w2,w13,w260,w61],[w32,w0,w2,w260,w61],[w32,w261,w0,w2,w13,w61],[w32,w261,w0,w2,w61],[w32,w0,w2,w13,w258,w39,w61],[w73,w32,w0,w2,w13,w258,w61],[w182,w32,w0,w2,w13,w61],[w32,w0,w2,w13,w258,w90],[w77,w32,w0,w2,w13,w258],[w32,w0,w2,w186,w13,w61],[w32,w0,w262,w2,w13,w39,w61],[w32,w0,w262,w2,w13,w90],[w77,w32,w0,w262,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 384 [7740280389112982379,482080820464477696,13863780733664038763,74044413351493745,8196663497870830336,15780725286737677839,12910756589198554592,17451205506023530117,16779005325281273869,13310028843548433921,2886235514357883638,13812542809667990063,3317111888336395784,2025621373580395515,2232446827259016887,12889370911846730496,2232411604383217336,17601767037907432,9043236892713123947,12721412987468777141,36146667274338312,14731801169466170872,16072937287401370049,17352917885187394161,9752366184287482065,2160809862080692352,12716981294413323479,13238185383788509959,12712304983750942198,5832689835050479846,16948104687558068224,5832162595593816971,13194452277933339103,15127592050018233862,16128250046517653504,12808743871638965552,416221623334493196,481885619802365020,2157342447845717808,8913143]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w32,w57,w2,w13,w45,w61],[w32,w0,w38,w2,w13,w45,w61],[w32,w0,w2,w13,w45,w39,w61],[w32,w0,w2,w45,w39,w61],[w40,w32,w0,w2,w13,w45,w61],[w73,w32,w0,w2,w13,w45,w61],[w73,w32,w0,w2,w45,w61],[w32,w0,w152,w2,w13,w45,w61],[w32,w0,w2,w13,w45,w82,w61],[w180,w32,w0,w2,w13,w45,w61],[w86,w32,w0,w2,w13,w45,w61],[w86,w32,w0,w2,w13,w61],[w77,w32,w0,w2,w13,w45],[w32,w57,w0,w2,w55,w13,w61],[w32,w0,w2,w55,w13,w61],[w32,w57,w157,w0,w2,w13,w61],[w32,w57,w0,w155,w2,w13],[w32,w57,w0,w2,w13,w39,w61],[w32,w57,w0,w2,w39,w61],[w40,w32,w57,w0,w2,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 312 [7053581969322118188,6139440911005450170,16086769141328616443,2270756274494567041,3698575650977415251,2159623913683124703,9815738184172018552,9601058595483188355,13439268554177758085,13511326359925612232,16094685515264473270,76298375083646337,12963644485766461872,9358313028570302905,13285610233272590223,9572336539710270603,2159539512897737183,1809866547220995960,11204958698439699307,2025626095088695451,9358423923634002135,15547784142214003130,7740342802643252436,16117525090592321648,2159622225905186945,13011426371727733561,2283876076651725663,13381748675532843787,14227865411455504623,5917601780369060065,4425971328108707768,9286241404987071483,18424722877742825396,13068416502761998621,13299656426864246111,8138021842615884735,2160523331834918581,17724931404092798361,14218461657242052893,249279446]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w73,w32,w57,w0,w2,w61],[w77,w32,w57,w0,w2,w13],[w32,w0,w2,w239,w13,w61],[w32,w0,w38,w13,w39,w61],[w32,w0,w2,w13,w39,w263,w61],[w32,w0,w259,w2,w13,w39,w61],[w32,w0,w2,w13,w39,w82,w61],[w32,w80,w0,w2,w13,w39,w61],[w32,w80,w0,w2,w13,w61],[w73,w32,w0,w2,w13,w39,w61],[w73,w32,w0,w13,w39,w61],[w32,w0,w2,w13,w39,w90],[w77,w32,w0,w2,w13,w39],[w264,w0,w2,w13,w61],[w32,w0,w137,w2,w13,w61],[w40,w73,w32,w0,w13,w61],[w73,w32,w118,w0,w2,w13,w61],[w73,w118,w0,w2,w13,w61],[w118,w0,w2,w13,w61],[w73,w163,w0,w2,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 406 [4051050517312007163,4900035607296973819,11239748336732380155,2160762309226238431,4412802220172761049,9488229779517567088,4237662091432268255,15842268835356417523,18113072804817037416,18086526960846478131,10345296096648724527,752628263418592030,17825053845557893072,9358336348370468812,8499947218999277045,1016783516115514757,2890736006241231327,9835907894273498965,4927475636274307067,16523149617198255872,6163314146293811332,2051345480108065223,17875900591157215687,16084693182127769629,9837444357309759905,13164558676254025824,9117738350067365560,6345005007044444383,17431297292903025584,13963194819097967580,13297151807050672241,2163610462205229199,11664159207819972360,864737436787720116,2157500937865591803,12752804067841932122,7401221146716012479,30271732807282795,10017897554676068544,13312559928019693675,18087197032636137398,9952375461031837616,70000386525362956,13389202770226035519,12753047285433752764,7695]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w73,w32,w0,w99,w2,w13,w61],[w32,w0,w99,w2,w13,w61],[w73,w32,w0,w2,w13,w90],[w73,w77,w32,w0,w2,w13],[w4,w0,w2,w160,w5,w13,w61],[w77,w0,w2,w160,w5,w13],[w77,w0,w160,w5,w13],[w0,w2,w265,w160,w5,w13,w61],[w266,w0,w2,w160,w5,w13,w61],[w267,w0,w2,w13,w39,w61],[w77,w267,w0,w2,w13],[w57,w0,w2,w5,w39,w61],[w120,w2,w5,w13,w45,w61],[w120,w2,w5,w13,w61],[w40,w56,w2,w5,w45,w61],[w56,w152,w2,w5,w13,w45,w61],[w86,w56,w2,w5,w13,w45,w61],[w77,w56,w2,w5,w13,w45],[w0,w2,w268,w5,w13,w61],[w194,w0,w2,w5,w13,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 407 [55164266616234463,17323612779455224827,13382926092044296371,14376396599604132287,17364483379102970305,10355354009604225565,2263621472208776,13381900421979180699,16070710299587255417,3845962060221253793,6986788940372542879,13339097505086849776,17727592414824651256,1361014161712860240,4976314221931520787,16375391742277239631,13165445901345050866,7740369435934740726,17777131926483584271,17756291519516470096,3842661782322737232,6150824193677067573,2187629841693663324,5917169037800310528,12989284378126450705,2157820380801582003,14564071216817083050,3754666949449752050,18420250147539801379,4734481339722435357,4734041730278826802,12817003905969963444,3179299806304673347,7749406064592073183,13977240491417353247,1005768065758797609,16087802478113595240,9286234649239985313,12817202886689874758,17379728747086487363,3906463156369328976,7372656820634830095,13020667458870578678,4274185491606205108,18177965361]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w194,w0,w2,w5,w13,w61],[w77,w56,w0,w2,w5,w13,w39],[w0,w126,w2,w5,w13,w61],[w56,w0,w2,w269,w13,w61],[w0,w2,w55,w5,w13,w45,w61],[w57,w0,w2,w5,w45,w39,w61],[w86,w57,w0,w2,w5,w13,w61],[w77,w57,w0,w2,w5,w13,w45],[w57,w2,w5,w45,w39,w61],[w57,w152,w2,w5,w13,w45,w61],[w86,w57,w2,w5,w13,w45,w61],[w77,w57,w2,w5,w13,w45],[w0,w2,w15,w5,w13,w45,w61],[w2,w15,w5,w13,w45,w61],[w0,w2,w5,w45,w270,w61],[w271,w0,w2,w5,w45,w61],[w0,w2,w5,w13,w221,w61],[w272,w0,w2,w5,w13,w45,w61],[w272,w0,w2,w5,w13,w61],[w0,w212,w2,w5,w13,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 358 [3487476351690322385,13164548438266917649,3815590896148501170,16983409770192635073,1945892667018829600,2385996309432497766,14180933913554498227,11241491321887247564,11257763219984149948,2430007338092731214,8939958841675734843,12916234790091733837,17785859744294706675,15058261136394630177,14934866186628346335,2471101776451547962,2639484567281616025,15056449169547346143,2469339417408703993,3798490181569888479,1572198517244349907,15927843259152138452,5742616528958778589,1063092567711944993,14060200505274785245,12732328265305404350,3761768461098889216,17854451186647376421,50121284985875472,7582914282370367759,3269719282217448989,1382257857708470969,491158261146446989,5416444078032971405,17045313201229343563,846837482248768909,3154625748]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w0,w2,w273,w5,w13,w45,w61],[w4,w0,w2,w5,w45,w39,w61],[w4,w73,w0,w2,w5,w45,w61],[w4,w86,w0,w2,w5,w13,w61],[w4,w0,w2,w5,w13,w45,w90],[w73,w0,w2,w5,w45,w61],[w199,w0,w2,w5,w13,w45,w61],[w199,w0,w2,w5,w13,w61],[w80,w0,w2,w5,w13,w45,w61],[w80,w2,w5,w13,w45,w61],[w73,w0,w2,w5,w45,w39,w61],[w73,w0,w5,w45,w39,w61],[w86,w0,w2,w5,w13,w39,w61],[w86,w0,w5,w13,w39,w61],[w0,w2,w5,w13,w45,w39,w90],[w77,w0,w2,w5,w13,w45,w39],[w0,w2,w201,w5,w45,w39,w61],[w158,w2,w5,w45,w39,w61],[w80,w0,w2,w5,w45,w39,w61],[w80,w2,w5,w45,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 257 [13551386191004945344,846883439843344572,17854464487397335863,14465562767907920656,17424730706726228782,7914243460104656,11212603299652637489,15546739494894051908,17561033039749193204,13969993676667327548,12653228319693348338,17430456808740347800,5484814501549301553,13970045244145267217,1225147619151557929,831751628885413964,13970091406073650955,15058085570479398396,11068473467916111713,5911831712339301327,13903082769269244383,7633802312183148309,17339123761650867697,11066915851642661917,7713854721062033819,3547462512493803193,4275420306922783477,10579483105378521659,15122873272679276025,349588]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_18 : List (List Nat) := [[w0,w152,w5,w45,w39,w61],[w86,w0,w2,w5,w45,w39,w61],[w86,w0,w5,w45,w39,w61],[w0,w2,w5,w45,w39,w90],[w77,w0,w2,w5,w45,w39],[w0,w2,w204,w5,w45,w39,w61],[w0,w2,w202,w5,w45,w39,w61],[w0,w137,w2,w5,w13,w45,w61],[w137,w2,w5,w13,w45,w61],[w0,w2,w269,w13,w45,w61],[w0,w2,w5,w45,w39,w61],[w40,w86,w0,w5,w13,w61],[w0,w128,w2,w13,w45,w61],[w0,w130,w2,w5,w13,w45,w61],[w0,w130,w2,w5,w13,w61],[w73,w77,w0,w2,w5,w13,w45],[w73,w0,w99,w2,w5,w45,w61],[w73,w0,w2,w161,w45,w61],[w73,w0,w128,w2,w45,w61],[w73,w0,w130,w2,w5,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_18 : LevelN true s14_T 6 s14_d_6_18 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 369 [10428534892582007967,800445272486361355,17989644076191707563,795900398594547505,15122818774454489567,2158667927718272505,17985577139889626982,2184874005680995613,2869319701905002975,14218234650647613618,3441582841551583175,16082900385436596172,3745901922649094273,17370578590817898975,1373932166320983325,16068898428085537295,15922302617998328017,1374120927138986939,13750017278122709471,797331421557508411,2157483408571283729,1962192419942100166,846692170633120523,17121732425322113980,10453049980937714517,8970065522355909922,2165049574611345163,1288556220129521849,1964055979474951665,148887360614182596,17335463444226195468,874262317514245405,1410989807793998882,86435000631545107,5414085050919358566,16080861900071624462,17630215921491163585,17073444450859954793,16078148788210284209,308181972699719137,1090452683039510304,16275771291965919008,16160301896085647911,2158879946852917025,17769598]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_19 : List (List Nat) := [[w73,w0,w130,w2,w5,w61],[w0,w130,w2,w5,w45,w61],[w73,w0,w2,w5,w45,w82,w61],[w73,w86,w0,w2,w5,w45,w61],[w73,w0,w2,w5,w45,w90],[w73,w77,w0,w2,w5,w45],[w73,w0,w2,w204,w5,w45,w61],[w237,w73,w0,w2,w5,w45,w61],[w86,w0,w2,w5,w13,w45,w61],[w0,w152,w5,w13,w82,w61],[w0,w2,w5,w13,w45,w82,w90],[w77,w0,w2,w5,w13,w45,w82],[w0,w2,w204,w5,w13,w82,w61],[w0,w2,w274,w13,w45,w61],[w180,w86,w0,w5,w13,w61],[w86,w0,w2,w135,w13,w45,w61],[w86,w0,w108,w2,w13,w45,w61],[w0,w108,w2,w13,w45,w61],[w86,w0,w2,w5,w13,w45,w90],[w86,w77,w0,w2,w5,w13,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_19 : LevelN true s14_T 6 s14_d_6_19 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 241 [13970072778119111135,5022697724645929,14829565960412601842,2157479088404247330,16126772468858871726,814058565351112161,17158135205536332081,13242778468969948497,2170737266948028857,17370114837471285007,1085646656758320669,1463249723955671585,10089468469751902209,16120104835961926380,834213778412470145,11072956250946664718,13582587491440558303,1404954792807227163,14527746833640361148,16190734301685955481,16857230462190402560,17428683296400317596,12734224865215508656,16129112093561396720,15123013241766068369,2159690365408517625,12474395862551760878,17013451621871460831,860204412846477292,17008073708755743263,16221386338353992159,1112140575145942256,2158008021848478176,13888115526253761119,17929356864427859448,2918]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_20 : List (List Nat) := [[w86,w0,w2,w204,w5,w13,w61],[w237,w86,w0,w2,w5,w13,w61],[w86,w0,w99,w2,w5,w13,w61],[w84,w86,w0,w2,w5,w13,w61],[w275,w86,w0,w2,w5,w13,w61],[w86,w0,w2,w135,w13,w61],[w86,w0,w108,w2,w5,w13,w61],[w86,w0,w108,w2,w13,w61],[w86,w0,w2,w5,w13,w90],[w86,w77,w0,w2,w5,w13],[w86,w0,w2,w201,w5,w13,w61],[w276,w86,w0,w2,w5,w13,w61],[w276,w0,w2,w5,w13,w45,w90],[w0,w2,w204,w5,w13,w45,w90],[w237,w0,w2,w5,w13,w45,w90],[w0,w2,w5,w208,w13,w45,w61],[w0,w2,w5,w207,w13,w45,w61],[w0,w2,w209,w5,w13,w45,w61],[w4,w0,w2,w165,w5,w13,w61],[w0,w2,w165,w5,w13,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_20 : LevelN true s14_T 6 s14_d_6_20 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 246 [828413773235710144,1444406472955646431,17929034166044843933,17428804711589423389,12618510342773479417,11343169800864996854,636642920717219508,1799062214840912652,13970094704576778719,7127189341701283324,12618515448674703568,16221386560642799824,14684986041378807280,17987140645532327821,16077320695475856669,14407361700135042801,17428780461464685583,12877115914131410958,12402333625565687993,5416594070371634955,132415371850361675,1382887656298870669,11960733575431646479,845583762000416011,792684043334758576,12506502813885317599,3313189365278508805,3310183936249760528,572483847487030528,7776608446058160413,6944656784331048466,16094381492077017035,35392261888611074]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_21 : List (List Nat) := [[w0,w165,w5,w13,w39,w61],[w40,w0,w165,w5,w13,w61],[w77,w0,w2,w165,w5,w13],[w0,w277,w2,w165,w5,w13,w61],[w278,w0,w2,w165,w5,w13,w61],[w0,w2,w165,w5,w13,w82,w61],[w210,w0,w2,w165,w5,w13],[w0,w2,w165,w201,w5,w13,w61],[w276,w0,w2,w165,w5,w13,w61],[w0,w2,w51,w13,w39,w61],[w73,w0,w2,w51,w13,w61],[w77,w0,w2,w51,w13],[w42,w77,w57,w2,w5,w13],[w0,w279,w2,w5,w13,w61],[w42,w2,w15,w5,w13,w61],[w42,w0,w38,w5,w39,w61],[w42,w80,w2,w5,w13,w61],[w42,w77,w0,w2,w5,w13,w39],[w42,w0,w2,w201,w5,w39,w61],[w42,w137,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_21 : LevelN true s14_T 6 s14_d_6_21 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 334 [7003539061633004005,12363791509893281043,13453675592891970475,18257643448391416762,12876683362125919571,12899117740948796212,18254807891318961930,14666823672019071115,15856920967045316255,207058057059188689,13828856254029639156,12353424312725729759,8214671468275237599,6377650265764659392,9083673565513200949,70713688897312123,3421422329728053499,136020650859666308,8072489034988052603,3725003846533906915,3842775559227561011,10017750916741017907,17487808705784444518,12875933030158144525,1780117313885956786,15963853903478180017,12989577091990915979,12322680123537966072,3396295773333864927,10389526102652542752,3312682159230859691,11542151020848211232,3471703372303707637,206938197912650945,2307183448377129659,13477882506456644428,12336450292420894651,171]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_22 : List (List Nat) := [[w42,w0,w2,w269,w13,w61],[w42,w0,w128,w2,w13,w61],[w42,w73,w77,w0,w2,w5,w13],[w140,w0,w2,w5,w13],[w42,w0,w2,w5,w208,w13,w61],[w0,w2,w55,w5,w13,w213],[w0,w155,w2,w55,w5,w13],[w57,w0,w2,w55,w5,w39,w61],[w77,w57,w0,w2,w55,w5,w13],[w156,w57,w0,w2,w55,w5,w13],[w0,w2,w55,w5,w13,w82,w61],[w80,w0,w2,w55,w5,w13,w61],[w0,w22,w55,w5,w13,w61],[w4,w0,w2,w55,w5,w13,w61],[w4,w0,w55,w5,w13,w61],[w0,w2,w55,w5,w13,w90],[w77,w0,w2,w55,w5,w13],[w0,w2,w280,w55,w5,w13,w61],[w281,w0,w2,w55,w5,w13,w61],[w0,w2,w55,w5,w13,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_22 : LevelN true s14_T 6 s14_d_6_22 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 379 [13531557776445263004,12747932124272249294,16911494793019845068,4236058599294017,2360450185504395008,4734410185248870174,13763808757447344143,8866181142064213488,12919477908812006111,2196593574160618215,3313946596818649311,1174321311751502593,1095515956698022749,16092843726690590300,13093578964656410898,3390730400933199180,2116321534079579089,17447588299367477749,12767471071196787218,1100058029476554018,16074389578172135283,3405053332406092562,1359862461016299201,17962342437200620580,4878681654302968605,17807043507172486993,4270734004144787757,2262549686050374415,1088517555433319931,17803537723061973235,5413187311553437744,12822609349779874406,3528872533670456095,6030813518340755227,4261450964105110453,5427608038379910917,3115177380930465550,3407864903417247051,17559848392527385329,4913695149048061744,6247042693203167088,2261986774692720943,4674548607120248587,16096197061172904179,2390836431337695506,6619119146027388875,1428902191]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_23 : List (List Nat) := [[w156,w0,w2,w55,w5,w13],[w157,w0,w2,w5,w13,w213],[w157,w0,w155,w2,w5,w13],[w57,w282,w0,w2,w13,w61],[w57,w0,w2,w5,w39,w213],[w131,w57,w0,w2,w5,w13],[w57,w0,w155,w2,w5,w39],[w0,w2,w214,w5,w13,w61],[w57,w0,w2,w15,w5,w13,w61],[w57,w0,w2,w5,w270,w61],[w57,w0,w212,w2,w5,w13,w61],[w4,w57,w0,w2,w5,w39,w61],[w4,w57,w0,w2,w5,w13,w90],[w0,w126,w2,w5,w13,w39,w61],[w77,w57,w0,w2,w5,w13,w39],[w57,w0,w126,w2,w5,w39,w61],[w57,w0,w126,w2,w5,w61],[w0,w126,w2,w5,w39,w61],[w57,w0,w2,w5,w39,w82,w61],[w57,w80,w0,w2,w5,w39,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_23 : LevelN true s14_T 6 s14_d_6_23 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 395 [7561877007793213986,17514342773439947231,1100058029476571421,4674541627118778227,6598328841760652211,15841727578696654606,6598319794108060715,2252284832029522779,2495326188393866281,17780811848353813237,8607213620237642610,2870815288236667639,8727397421996700226,17589779153911214626,12757320106934026866,14671631492277081011,18091768625854618524,11249493908987288609,3310747101296743068,6706668352417190593,1359883432017924831,14322620258688808383,3311358553008254454,1359966090755759889,17640931742796369482,8282776960464380205,2159211117102133490,6707058778580342153,4278896499564278705,3112289735594949446,3110633778816623327,58905034436567005,1959679314695765195,17802478415459127563,7798892341677399920,13546969713435459692,3311328865623433163,13866847215935044930,3313724642659529227,2512799906876672338,3312754553623156694,5125905002075971521,1360030167524572082,16076500176221708835,17372955379382011938,16114492966602475293,15145038348617325346,2512952294392443392,12839191975305278746,462675]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_24 : List (List Nat) := [[w57,w0,w2,w5,w39,w90],[w77,w57,w0,w2,w5,w39],[w57,w0,w2,w202,w5,w39,w61],[w283,w57,w0,w2,w5,w39,w61],[w57,w0,w2,w269,w13,w61],[w73,w77,w57,w0,w2,w5],[w0,w217,w2,w5,w13],[w57,w70,w0,w2,w5,w13],[w70,w0,w2,w5,w13],[w0,w2,w196,w15,w5,w13,w61],[w0,w2,w15,w5,w13,w221,w61],[w197,w0,w2,w15,w5,w13,w61],[w197,w0,w2,w5,w13,w61],[w222,w0,w2,w15,w5,w13,w61],[w284,w0,w2,w5,w13,w270,w61],[w223,w0,w2,w5,w13,w270,w61],[w223,w0,w2,w5,w13,w61],[w0,w285,w2,w5,w13,w61],[w216,w0,w2,w5,w13,w61],[w286,w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_24 : LevelN true s14_T 6 s14_d_6_24 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 435 [3311594181322871122,14322947902412023266,1081758909324030198,13506138012655120631,18215128509051048256,4265939218214107975,12700488357520885519,13888182064378482865,15112335122809937097,13959401961383919326,16721295636433187257,4916597378367172972,4261603933661593823,6598300395066626228,2714081392939312834,14322904916474667557,5921664902882075174,3115713923201031970,1359891038846262772,14924913711372640068,6625346687583051590,3311537660358332895,2619787952337966322,16094618173702332235,18383678233484047666,10511171026132344663,2295461397638672893,7074579069609717247,6567143210080023263,16046852654021390622,5058351038213652690,59837840302619628,16087970354350080427,1373940052963549105,13103505236770488627,4552342262780939154,17344154821403533204,2250897118226108717,12755539065928032066,16811034921374684083,3536177142142014929,3161791803547639595,4916588947091361579,11313553475948047517,5425477537524411494,3459642064525527851,13549473579507433665,10682515412325444540,13600003986759623391,498607091830806193,2299979637086433283,17955828770408413586,146]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_25 : List (List Nat) := [[w0,w2,w287,w5,w13,w61],[w4,w80,w0,w2,w5,w13,w61],[w4,w0,w99,w2,w5,w13,w61],[w158,w0,w38,w5,w13,w39,w61],[w80,w0,w38,w5,w13,w39,w61],[w116,w0,w5,w13,w39,w61],[w116,w0,w5,w13,w61],[w230,w0,w2,w13,w39,w61],[w80,w0,w2,w5,w13,w39,w61],[w158,w2,w5,w13,w82,w61],[w73,w158,w0,w5,w13,w39,w61],[w77,w158,w0,w2,w5,w13,w39],[w158,w0,w2,w201,w5,w39,w61],[w276,w158,w0,w2,w5,w39,w61],[w158,w0,w2,w202,w5,w13,w61],[w283,w158,w0,w2,w5,w13,w61],[w0,w2,w5,w13,w39,w82,w90],[w77,w0,w2,w5,w13,w39,w82],[w0,w2,w201,w5,w39,w82,w61],[w0,w2,w202,w5,w13,w82,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_25 : LevelN true s14_T 6 s14_d_6_25 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 226 [1211825556462824260,229831331815811947,13548710189792447275,13546917699442311951,3312682236096046768,11758328891296596371,3445002193519959835,291101061854473721,15217096011378729236,295901613715763935,4734411178951852767,288760624844447216,4469965507659039748,17299502577457779541,13632742548435899437,13975306121710508413,16083530702116209145,4689423638963393602,10320907912231473049,16991011856480738809,1100054740397393088,342384349897583367,14848100918752456176,6537750973055864836,13529339996971156191,4818829739705950010,1282081991]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_26 : List (List Nat) := [[w0,w2,w288,w13,w39,w61],[w233,w80,w2,w5,w13,w61],[w233,w77,w0,w2,w5,w13,w39],[w233,w0,w2,w201,w5,w39,w61],[w233,w0,w2,w202,w5,w13,w61],[w80,w0,w2,w5,w13,w39,w159],[w80,w0,w144,w2,w5,w13,w39],[w73,w80,w0,w5,w13,w39,w61],[w73,w80,w0,w2,w5,w13,w61],[w80,w0,w2,w5,w13,w39,w90],[w77,w80,w0,w2,w5,w13,w39],[w80,w0,w2,w201,w5,w39,w61],[w276,w80,w0,w2,w5,w39,w61],[w80,w0,w2,w202,w5,w13,w61],[w283,w80,w0,w2,w5,w13,w61],[w84,w80,w0,w2,w5,w13,w61],[w289,w80,w0,w2,w5,w13,w61],[w80,w290,w0,w2,w5,w13,w61],[w80,w0,w2,w5,w13,w159],[w80,w0,w144,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_26 : LevelN true s14_T 6 s14_d_6_26 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 213 [10416826295988357151,2607012725413271520,3311647200867528181,3312353750083827092,13421535244565105712,13980522631339716090,15389351111874102740,15871493619041948919,5544724848417140987,10417071272071086815,3314103269019554580,4272823089120756964,17569069861185510593,17325120422089151770,13851845596304854301,12948136098604909771,5478149580064246787,5478265099312745648,3314103779769535691,17772314941816737573,1138018790340367661,12762636262836334702,16212029849829989391,13074501378197208591,16092817350660025330,18251775499182625618,16001139809148203311,16103735128440114675,4331882994636747345,65055101604725471]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_27 : List (List Nat) := [[w80,w0,w2,w5,w13,w90],[w77,w80,w0,w2,w5,w13],[w80,w0,w2,w201,w5,w13,w61],[w276,w80,w0,w2,w5,w13,w61],[w0,w99,w2,w5,w13,w39,w61],[w0,w128,w2,w13,w39,w61],[w73,w77,w0,w5,w13,w39],[w0,w2,w5,w172,w13,w39,w61],[w0,w2,w5,w172,w39,w61],[w0,w244,w2,w5,w39,w61],[w0,w2,w5,w231,w13,w39,w61],[w0,w291,w2,w5,w13,w39,w61],[w0,w137,w2,w205,w13,w61],[w154,w0,w137,w2,w13,w61],[w0,w137,w2,w5,w13,w82,w61],[w0,w2,w60,w13,w61],[w0,w99,w2,w161,w13,w61],[w0,w99,w128,w2,w13,w61],[w73,w163,w0,w99,w2,w13,w61],[w73,w77,w0,w99,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_27 : LevelN true s14_T 6 s14_d_6_27 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 451 [535950018159374767,5971507347634000236,6179465720888032597,13195313078678672699,13039925820355080690,12903147695073636637,7790648607968916403,17807239574243181279,8216262062403577133,15065953393332582834,5899434154808701233,70156542501723635,17437942174788240095,10439075801637881133,5971496305037598528,17600701284680936984,11597367247823609689,17879054481590997727,14059570587123630129,17672933276469100555,5971510326911436077,14056170054484490,1986817709486879,13190827580958240785,4818577887315886081,585350501132217846,11026555527666909277,9023890267454603769,2159484946502058173,9259518537670778845,8966604149108858219,13668684264137026523,3314317132011330317,17374805096487053536,12819657940840034081,923764837533480403,16112762366602304475,14671773970860723297,13668665720913578908,15842271205661596429,11285154164003028203,4951138010459520235,5971664929980022159,15406852004264147420,14123486302298807560,11357279819133290424,18036832893652808770,17609296438783927581,2307058929822073011,16133351757733563394,18424441584142496929,3312915751839744236,4479567077]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_28 : List (List Nat) := [[w0,w99,w2,w5,w13,w82,w61],[w0,w292,w99,w2,w5,w13,w61],[w0,w99,w2,w162,w13,w61],[w163,w0,w99,w2,w5,w13,w61],[w163,w0,w99,w2,w13,w61],[w0,w99,w2,w5,w13,w90],[w77,w0,w99,w2,w5,w13],[w164,w0,w128,w2,w13,w61],[w73,w293,w0,w2,w13,w61],[w73,w77,w164,w0,w2,w5,w13],[w73,w109,w0,w2,w13,w61],[w73,w77,w0,w128,w2,w13],[w0,w2,w132,w13,w61],[w0,w128,w2,w13,w90],[w77,w0,w128,w2,w13],[w73,w0,w2,w5,w172,w61],[w0,w2,w5,w172,w13,w90],[w0,w244,w2,w5,w13,w90],[w0,w2,w5,w172,w173,w13,w61],[w171,w0,w2,w5,w172,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_28 : LevelN true s14_T 6 s14_d_6_28 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 490 [9160131286396650207,2159686320268197736,4959921115784994693,15798553333182733725,16103141461284406281,1989919260585611362,16112753290715700494,2161537463924799825,14685003633564319785,12842900741142273949,846941841797001392,99887845835202305,4751943342885665808,4752058603172668447,12989541593341097259,17424783861991723184,10746590001955280,1082060966589305649,18342879807555808320,16288394098858983424,17589723205680759025,16303594649023053568,3594025402138766834,888629695878503323,2166144128155419695,7124472706563847199,13816960165562048756,18116579848234645686,7781089674230780639,8848104302999042955,7934769023021681676,12397474072507387643,14079060912604397764,12394469696478398208,1125919471038532,1088493704685089375,4653903677451354544,8515740304347431344,13357428316049479152,42208925388098369,535371875233522399,13892127943829620480,17294962402084924938,17306754746851296813,163255522242297348,2462907210155078146,9007272000753920,16145422264398906048,8214608603202915793,6557243579858123644,8600469013356269568,3313728857469992967,12889525657788959638,14257462934978452229,14623234105282658568,2376412656]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_29 : List (List Nat) := [[w171,w0,w2,w5,w13,w61],[w174,w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_29 : LevelN true s14_T 6 s14_d_6_29 := levelStep_fast (nl := 465) (nx := s14_x_5) (decHints s14_P 61 [28825690399772673,12622265166856401088,4504240348237067,14682579649906540609,11974496032587452212,220405085286124363,200510]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((((s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2)) ++ ((s14_d_6_3 ++ s14_d_6_4) ++ (s14_d_6_5 ++ s14_d_6_6))) ++ (((s14_d_6_7 ++ s14_d_6_8) ++ (s14_d_6_9 ++ s14_d_6_10)) ++ ((s14_d_6_11 ++ s14_d_6_12) ++ (s14_d_6_13 ++ s14_d_6_14)))) ++ (((s14_d_6_15 ++ (s14_d_6_16 ++ s14_d_6_17)) ++ ((s14_d_6_18 ++ s14_d_6_19) ++ (s14_d_6_20 ++ s14_d_6_21))) ++ (((s14_d_6_22 ++ s14_d_6_23) ++ (s14_d_6_24 ++ s14_d_6_25)) ++ ((s14_d_6_26 ++ s14_d_6_27) ++ (s14_d_6_28 ++ s14_d_6_29)))))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 (LevelN_append s14_l_6_1 s14_l_6_2)) (LevelN_append (LevelN_append s14_l_6_3 s14_l_6_4) (LevelN_append s14_l_6_5 s14_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_7 s14_l_6_8) (LevelN_append s14_l_6_9 s14_l_6_10)) (LevelN_append (LevelN_append s14_l_6_11 s14_l_6_12) (LevelN_append s14_l_6_13 s14_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_15 (LevelN_append s14_l_6_16 s14_l_6_17)) (LevelN_append (LevelN_append s14_l_6_18 s14_l_6_19) (LevelN_append s14_l_6_20 s14_l_6_21))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_22 s14_l_6_23) (LevelN_append s14_l_6_24 s14_l_6_25)) (LevelN_append (LevelN_append s14_l_6_26 s14_l_6_27) (LevelN_append s14_l_6_28 s14_l_6_29)))))
def s14_x_6 := toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6 : 582 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w294,w0,w2,w13,w61],[w0,w2,w5,w13,w295,w61],[w0,w2,w5,w295,w61],[w296,w0,w2,w5,w13,w61],[w296,w0,w2,w5,w61],[w0,w2,w9,w3,w13,w61],[w32,w0,w2,w9,w5,w13,w61],[w32,w0,w2,w9,w13,w61],[w0,w2,w9,w5,w13,w45,w61],[w57,w0,w2,w9,w5,w13,w61],[w4,w0,w2,w9,w5,w13,w61],[w0,w2,w9,w5,w13,w39,w61],[w73,w0,w2,w9,w5,w13,w61],[w0,w2,w9,w5,w13,w90],[w77,w0,w2,w9,w5,w13],[w0,w2,w240,w9,w5,w13,w61],[w241,w0,w2,w9,w5,w13,w61],[w0,w2,w85,w9,w5,w13,w61],[w0,w2,w85,w5,w13,w61],[w0,w2,w9,w5,w13,w82,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1201 [1058604305737975456,1528191670181559557,264025598284135806,4111684457054511930,12682294748603702179,31155824813412030,6908470228599244523,18251775051937283358,4195729790260601131,15010756006353179957,6577805374820540383,1229489597063749939,135436900441477812,3833200149823882148,162145752842305045,1380971371400676356,11537679452191240222,18231987330826346554,14572764021139913267,3729891138946202163,15797567619663150131,16413998023840742719,2014502955508392146,13136828581707706463,15258428389958906817,16411349879845274560,1261307000139091201,626000766426964182,614802930629066891,14114422532311597116,18387945490498176611,4324511662020697075,626142063906194368,10017847254922594488,16731861635232499888,17884693586117278258,8354757345582315523,17636051054350825295,5892241096568819493,12907586264839098140,4241761919105370928,6915263154824109882,9941783151298191124,18359144671528068447,1366553890764747365,17368995215312883839,58631992212529699,17874647223184470797,11957953151059058464,3437074534125531711,14992928402199286266,5978545694048452816,11795861949090691087,17526377383964238771,7884995848003297177,3402464223390396959,383886542433958134,15420326267384151728,12748284365216153696,1230625164420463630,6917562082045923388,8193331010930239036,4544436662759275580,18039436150174581757,1247983044672418722,6848269767031244273,17967095629206014990,11110291631029942631,15841361258830180639,2373696964358309851,18145248304777197583,14265779156107759451,4557959082685707073,15258431653536624418,9291505548919864304,3391520242673973263,6852703651528377597,17459205613828447772,2742483745971990403,4324266334012596466,9292385471258297290,5906437174683719695,10314174434969598976,3398458001718224125,5905547387220325045,13852037745637310507,5978545551878083315,17388946959131169267,3107752801634824529,2373433240783729951,3320030426367587615,17575002275136651472,4818469016244519,9166788415422781197,13257646964130943994,85850464898056400,949706123445863360,4327289669132681222,18419474002427519216,13014695714807739,436014291179450428,2373462981552942848,9515824797645541248,17356811338625334792,14788697354298980607,5750195206553914828,14785776248938263807,12652849201851695053,6264521431232539634,17442301684723282495,2159035894491727097,9292138948668338048,5534034917299910671,17416575675690852643,9292138947870139451,14069751707378972687,5702907706256503884,303698647197057268,13262866990701503588,4922186189581011780,5815630310745065487,2159071297703710219,18086983340641722272,17714306325535362901,17870810429778820877,2787486236776528202,936977548703436573,17874647223183802047,32]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w0,w2,w5,w13,w82,w61],[w79,w0,w2,w9,w5,w13,w61],[w79,w0,w2,w5,w13,w61],[w84,w0,w2,w9,w5,w13,w61],[w84,w0,w2,w5,w13,w61],[w0,w2,w9,w201,w5,w13,w61],[w276,w0,w2,w9,w5,w13,w61],[w0,w2,w9,w5,w13,w61],[w0,w2,w24,w13,w61],[w0,w2,w5,w13,w176,w61],[w0,w2,w248,w5,w13,w61],[w31,w4,w0,w2,w5,w13,w61],[w31,w0,w2,w5,w13,w39,w61],[w31,w73,w0,w2,w5,w13,w61],[w31,w77,w0,w2,w5,w13],[w31,w0,w2,w201,w5,w13,w61],[w276,w31,w0,w2,w5,w13,w61],[w0,w2,w5,w13,w178,w61],[w0,w250,w2,w5,w13,w61],[w8,w0,w2,w3,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1325 [17716650061954654965,8033009066150031346,801008497559670008,17888028961033641309,11888393734333767452,10796555333648112655,7336529119264497501,12630056111194246941,17487989571143659989,1239248374726609856,2157267579925772819,16071114919969033585,17568296930302949649,2376512880006999936,16424885933032846623,7492788784673977535,3291865239612027247,17703532140278288173,7060254300378279756,1923420717759657503,12951121220771427259,7121986658839103770,12655044799417688543,2440777218206405109,2160337262694675636,13455558042119252818,13485465306040365787,18090740858184529657,10316952536807251809,17469402458757241524,13812810672497893296,3292398342191062522,1108437599283515181,2440837704304434683,1295399979336020728,2440684074634976752,2375489747832397578,16105141851853169119,13381243105410350369,11239218516272148707,2618559231297322143,4602993248079509167,14191451207975039530,2472405982985462788,3044234631587177140,5310792560816106283,3044224595846607899,12987013649980433394,4548155685274366499,724798769205625418,13880148141821046558,3593729570452336643,5989207250528816898,1287818388913242592,2036555185266165,13835124034821668877,2162009377822859011,13272634896808358367,17294402027837521921,7412927117018529793,521358128353142332,4327117983200656384,1301317225570515459,17295526128421429553,17613556088519717494,5905544156861755939,2234014169474142027,1103932897728007941,4195725391149152898,16107460378270663989,806671926958590513,6185691335203795083,3722852513917582719,3871428343070171962,847554074603730229,2161219705230269945,4746530885196647411,4746696106237958640,3755431140083899889,8022501889055221936,12032051530630640442,4193619190203331883,11832561592115008315,2397380874957175459,2601748230535625807,2572210362287145439,12984775229023734591,3110617674300043858,655675148739044,1445392697214068459,3593662427207986864,16933671748880777468,16937668835919724779,1219087094758240336,1518252939225526544,6427163357091744848,3765536115028778901,5704360011847669045,2184550486468450268,17407571430804247379,4951038967800250,11183618634577282736,1235282869926623183,17337465123578249627,3593840745547866909,3895370002475891135,11212788922477986271,10046374211013406515,17370473781243535211,2205375800302064979,3797426395993446129,8589208996434588491,2158125490835042419,3689924960994931476,1233515640005525841,6778729992026132785,1089319219418039984,11597297013046238986,5336523794523620966,17339122450867188263,72350128605963549,2445674374261630,3683383401183578639,481885228868043248,6926254760240955141,514100859299168358,2168685393311957023,6075882585758498480,5899545216223092217,8035862040987800407,12686270716272778840,16934949580190953486,12037551525301448977,12620003944422487339,16069999332561142569,1360723314358765905,2287864226286665822,16225102439305622545,11691982366644912141,13116412698460962011,15781547541144473277,15851914935789427675,4192992691685568631,13668666602808386874,13672876401037990670,18277118840872549326,16602621]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w8,w32,w0,w2,w13,w61],[w8,w0,w2,w5,w13,w45,w61],[w8,w57,w0,w2,w5,w13,w61],[w0,w2,w19,w5,w13,w61],[w32,w0,w2,w13,w61],[w0,w2,w5,w13,w252,w61],[w255,w0,w2,w5,w13,w61],[w25,w0,w2,w5,w13,w39,w61],[w73,w25,w0,w2,w5,w13,w61],[w0,w2,w3,w13,w45,w61],[w57,w0,w2,w3,w13,w61],[w0,w38,w2,w3,w13,w61],[w0,w2,w3,w13,w39,w61],[w40,w0,w2,w3,w13,w61],[w73,w0,w2,w3,w13,w61],[w0,w2,w3,w13,w90],[w0,w2,w1,w5,w13,w61],[w0,w2,w5,w13,w258,w61],[w0,w262,w2,w5,w13,w61],[w32,w0,w2,w5,w13,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1412 [16086447235875235976,14449668914177147985,615304812474171841,4195727794147035272,4182715224710612277,2159769791865864371,12763664366978141013,12649750096562429840,5551668340054865113,17557910559130335503,12734680363981063453,18253616003327003408,3727867511002883357,16930070321197088085,3721013720944154735,5899499192059784507,4268607858636299766,14203778952496333420,12781742662052868363,12669523763889509299,3787773564977804709,13419691008860599099,6922138193773285859,4339845168761667600,14928876437703099331,12703252328610922505,576608525455482370,11791413007475060875,8198649875108168167,3720029130004340814,13430737886131139372,12710879954355959093,16073519663622266353,3232751448754092129,13836900839119162368,2188133694739890280,3160765340672843229,17442550600835330659,7410230083922994717,13021512590091989728,4180285402843316917,2513108878273229603,13092005555215229407,13173148786086039557,260927372152013797,820181935797165968,16124608440539347230,3841570859311238497,445295269035115829,2157253908447457286,1961803291146978534,13868086482744814592,16076443612388327440,776324487070091105,4585577022572174080,11761892815367088700,14207786746971011611,16138119238652577986,17469989736991813745,16132725585118705437,15524435024500602225,3183073029154232925,7548810083437390988,15939145915383426269,13438127646732833253,1965946440406221505,6586187270248454939,6603889330588169051,11760510904698107678,15480479076090262299,1964054811235796406,15399415517776862043,16552652456880092598,8205518556901520131,990141947917843899,12690829241506021504,13033967491433041341,13669843641684134605,5598004087439492989,17430298191705518299,2253174195155247073,11519323140448460622,13044427828397825475,16356073150193540593,6350048115607854901,15914679076227154421,12397877455285378011,14420349474546655003,14829725536200474861,5538444536610348132,6161470669006560332,3492575726203435039,15842260219574857691,18365043444975463856,11951352129573870508,9226676827221384016,2214394132143406000,12893155843860446640,15838840746294360833,15838838538916256718,2890732288266189758,14611045100075725236,13617409403770006208,3410450629695225268,5330799306573077364,17416716251256960172,13889324194772855874,3394548478252931914,12414951031841815236,868258231683302412,11908349385415864236,2193786993114204069,12026806720126902235,10018439177830760927,626006949669994624,7767420228879477504,9259410179865182347,16170321840353837184,5405639151515076786,1445077002165813936,30270660007676875,13238534199577677435,13149164793929054392,1948088842111943143,468901624594262800,18158649465894985595,7474439365762678907,2164367293840128,10050709985784708731,7739070282555149131,13098350109168527027,14317583924445547270,2790122764487739061,11538335178743808016,14174715569944047616,288810643509740213,26013347151086172,14043849474042496690,7720067782212106440,14267976131858434955,8970129644439388264,12944343903737398093,15924379474376897969,12358404658552275423,14271555568357141548,8970129644440174690,32019734899471181]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w32,w57,w0,w2,w5,w13,w61],[w32,w0,w2,w5,w13,w39,w61],[w73,w32,w0,w2,w5,w13,w61],[w32,w0,w2,w5,w13,w90],[w32,w0,w2,w1,w13,w61],[w32,w58,w0,w2,w13,w61],[w32,w0,w2,w13,w258,w61],[w32,w0,w262,w2,w13,w61],[w32,w0,w2,w13,w45,w61],[w32,w57,w0,w2,w13,w61],[w32,w0,w38,w2,w13,w61],[w32,w0,w2,w13,w39,w61],[w40,w32,w0,w2,w13,w61],[w73,w32,w0,w2,w13,w61],[w32,w0,w2,w13,w90],[w77,w32,w0,w2,w13],[w0,w2,w160,w5,w13,w61],[w267,w0,w2,w13,w61],[w57,w0,w2,w5,w13,w61],[w56,w2,w5,w13,w45,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1354 [7410112094017029552,12912860405151001965,14110418311627454133,9349138036970215110,7712367116484859,15398782783872345907,6566804823053514166,13094809481562431323,14111685026818143679,41341705945614022,16725790537840451616,422227585448792203,2158335775557418447,16148502778787399928,494375615911169474,2051538959039579648,9087120459171612,13970195944332975920,13963278703374550634,7650406202130545,12442331691894186048,9347229857524227568,1083890505303639008,31650000016013174,5408291126290947568,16647415319918037788,9236452316298238548,2051231813575012480,9849374454284666743,9358633055409406080,7737237350979733680,39243543189613451,39175633665818752,1006274966356166832,36170912651528980,10042473771224459483,1809871903488764040,2158229033916207583,8683441579610372169,10046276687748446343,6417057622216395627,18158768464563522507,13310019330432872448,7749296038112442550,3943104568685541040,13167601404635166331,13260446539896184583,18208186463092738230,12682304904663959837,14319046270704729271,6659548079341485233,1135059940554795868,483504723585624832,7400376701540850795,18116727356940269744,16108109626654550923,13216657565954783889,13339082059894141388,16094752988979728304,13898888883148803473,13747440992099682494,15459466390184839352,3720881738807232452,17641580778849238266,16076194739197573405,6493615213812249249,17904656242897985016,8982364420816472605,2196715600672317261,8417728813626510669,16552517545121853691,13312562098703376880,4426031545395651064,2160498427815460090,3690939716766530506,4403513403657078589,14961866408768479711,11664317800243241791,2161641723670502911,4259828926406999339,614982143207959613,5412755591745759240,18144432380984944696,17503488378574077471,8683441579610372169,1585187802446690439,17296074922662015327,2157236942649973021,362741744581774187,16071691160560859261,3822181692523631009,17992407408654725599,12817113136406309661,17627008611676256389,12817101112047785995,2042238933294483598,10354302217589608901,9836074751990153246,9349974785752247939,6773951341845252124,12817168854085775848,4504094266917776305,17492507622765214701,630421217627290653,7790650781694542303,13183051044440490463,14535192942915219647,36286939064814001,698333921424568328,17699036076260165135,6985841547562142237,9277334935923825563,6987451343121948152,8507189312775373279,2157374983192447095,2064237997691116745,14373073253325207582,576606880453784033,3981056253270528479,16105912264726535992,14714283876010659505,11791847905893227059,3689872190983088698,3227605247844487116,14579576209016672095,13969973611346219260,17748956958965898748,2458052758710840349,3121263601257723151,5833661135594410226,5773716074983876032,6644272050753635776,16094750507582365168,1481950521443336401,15451012155337655538,12856698578087730022,3653182031723414708,2538441626235386682,7885058841065497394,2793307382280561755,4426294534017334636,2539219215139564652,15122839214308344611,1964725382133128690,10795655268455621156,9015628464449723897,6063000967325190980,41034727043892]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w56,w0,w22,w2,w5,w13,w61],[w4,w56,w0,w2,w5,w13,w61],[w56,w0,w2,w5,w13,w39,w61],[w40,w56,w0,w2,w5,w13,w61],[w77,w56,w0,w2,w5,w13],[w57,w0,w2,w5,w13,w45,w61],[w57,w2,w5,w13,w45,w61],[w0,w22,w2,w5,w13,w45,w61],[w4,w0,w2,w5,w13,w45,w61],[w0,w38,w2,w5,w13,w45,w61],[w0,w2,w5,w13,w45,w39,w61],[w0,w2,w5,w45,w39,w61],[w40,w0,w2,w5,w13,w45,w61],[w73,w0,w2,w5,w13,w45,w61],[w73,w0,w2,w5,w45,w61],[w0,w152,w2,w5,w13,w45,w61],[w0,w2,w5,w13,w45,w82,w61],[w180,w0,w2,w5,w13,w45,w61],[w86,w0,w2,w5,w13,w45,w61],[w86,w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1289 [10168561472566950795,13843164484229414083,14251460198404941413,1984833291466355573,13957883178173303691,13164837296585595980,415951527053413574,13547970134862183427,14729984877583725363,12974622433065677916,7375771668322574103,6655323765552988406,1099144064730723783,1971522165237267652,15874150841824925020,17714049727443436876,15842493449029786909,14000782173906556247,12804211740912206924,14250890933981065654,14142372359424827180,2157713258126425292,14757387081232010461,13555866544133318085,12879658470357345005,14757242804893589739,16369236382968499396,3340663132456863171,14708188768153833955,231714873702158819,15122980027210191327,2158451737849765431,16079739384630660285,3688932742181629649,10445204869839569485,4734596871861450234,17429671844649955770,16275793218119073053,3950139359929425696,2604274020408710451,4766049820339217124,2603572221394033442,17501636992563405279,2604236453498347037,16275784625205584420,3173807055188127926,10095763163537181676,13322174985296153484,10426126818130993328,13699370284717105631,9002968062153777631,16192913190274682123,14271558402842888976,14463225277939892322,14835384075592430274,210703858715626558,16121776987828895980,14034579591794704097,12805336502403547390,17428928487627995328,3395135715239153424,7117382921529125932,3975601442466828155,15150946003432124543,2457712555132601420,5575207801575124559,833435115940018114,4629712651974021666,17438516032126832043,729019510524305173,10602067203226203429,828413813607756698,10493138584416940210,2503752876063322513,18370710504394781151,10154574843101706545,17680057961631026412,1203396862104640194,15548612669905557457,8205331974619889492,18433760053069467472,3862680134524977108,17343895497633432287,206902524196621105,4624619586037266706,5816946337647227359,16095915629371261663,206939017212528386,14048235970423763448,17680057985924665769,12953187905838002114,3508508631225085424,13887063618478977578,12768034767215013374,13031905154005278608,17946647751830861760,15122854119953340189,797712226444848052,795958655031382193,13685611041851706304,10097794060328889789,17447754394319883308,15548612636468834349,2612723968428863924,17375091810877632991,1221057338010300803,17429664072840512027,12835590935321453152,2503894868920753977,4696675734048862479,2815558325535838943,836339055896307650,2157522357167656859,17447243070727905192,796888578667776784,833497919343635953,18091767916983823858,1084543834537378093,1090452687304134897,8205289664474545969,18218698626750356979,13898306232759565853,5701754671164475592,13885954035697971390,10428383235732730103,2239097778094605023,15761403234614292747,10439288743382610156,17967487441607007734,17978121194634607026,14919283370349003053,157056307561680785,14256528496799064799,6194412757330086094,15121978970168429323,16109426378953705412,13887063618498902530,816591862909513214,13244822054559879673,8799459116382745808,797331443660077499,49737657773764785,8722892948527366332,18359367159437179835,14277219561853702701,12560303046794554878,8970129291894469531,17758220912122437453,2159958508816796189,206969998384684878,17345916191264399251,16087471366578436380,17931683209954588706,13383870291748172333,17991812538951258361,2246436185791713837,7418042082912251377,18158851105946990221,1203476638040266703,15056863640067161359,16072110488742202155,16108662412786908753,13696255276185680769,15058271050742504953,2157419873897778443,14974519272975490991,15055729485869207799,3665803941376111327,15059209829640894677,219126683]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w0,w2,w5,w13,w45,w90],[w77,w0,w2,w5,w13,w45],[w0,w2,w201,w5,w13,w45,w61],[w276,w0,w2,w5,w13,w45,w61],[w0,w2,w204,w5,w13,w45,w61],[w237,w0,w2,w5,w13,w45,w61],[w0,w2,w165,w5,w13,w61],[w0,w2,w51,w13,w61],[w0,w2,w5,w13,w45,w61],[w42,w57,w2,w5,w13,w61],[w42,w0,w22,w2,w5,w13,w61],[w42,w4,w0,w2,w5,w13,w61],[w42,w0,w38,w2,w5,w13,w61],[w42,w0,w2,w5,w13,w39,w61],[w42,w40,w0,w2,w5,w13,w61],[w42,w73,w0,w2,w5,w13,w61],[w42,w77,w0,w2,w5,w13],[w42,w0,w2,w201,w5,w13,w61],[w42,w276,w0,w2,w5,w13,w61],[w57,w0,w2,w55,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1296 [5932835388397761957,805030905034124837,5777552012747141599,157046594278912523,2534954993934449231,16079595453672384783,8268753149295855410,17365615715510451983,14920409013185946965,18248321742700790967,5616253619104176399,5589240981692960140,10446397489321933071,12963316381411912525,3722820970468903984,16275760692323668447,13886253375489449461,207129427567626440,1205578074526970038,10533340135518446303,200624350934807263,2534433914223773580,16079076943261264940,3382731000577571122,2504638207355854320,8956951072913263660,444836618194144636,2482092590613291244,1948830770880689207,10115138143278730220,15548612662666472454,5022641631942066884,17668429517904489708,1062894354775696173,8269383107252241926,13407194290018072354,13417031478464454897,1359928955339198144,3312998817093312268,1048268622829202547,14469716803477554390,11597546157918388930,13678209207537682959,17008948672008859873,14394866208116476716,12690891970336441559,652198272488620257,3237011174096315103,17302596863228907200,3737191836988222465,11752903203350033210,3698391709594659386,16117190293722806963,18389006157851000114,16070019947189086982,162938177370915138,152543078722171307,13022812256294335599,17488238502351817556,6906470426907202605,8863147906343886805,3316816822390710326,12728589005135233759,12704789826064625143,14466418772714805175,2716271128287521842,10532948161625667523,1295084777403101887,17853625307411378443,10100602172263464176,8956930408497856556,15335293038716210556,2500857578841948852,11791613746014707498,16439304831741667882,1964725171396031281,16475343855614575140,1240117940402279457,1924069736830708619,627801876559801105,8897929220281383088,4229940176790008695,12356605359027878827,13077234488486505339,8882215258588624103,4306544862472176507,14064162589876683791,17294965401510220815,8897929219031903296,12356605466145518455,12818387131712508539,12988235369209641649,13452534858924217415,14772032513191497754,17495664263762932258,3230433115956368379,8875101418305940148,16080867419219121579,15217088187872230722,14827192481654649567,1239263496100507732,13643603485159137173,3615926642118744111,16080874613907993909,16137573895638793538,12370116692997541970,5114606696043074939,12374516020976237235,13599464714089214687,13527418803536509933,12339541628398972861,16911925599219670971,12849578169903146929,13238254917668010842,12331113833115102139,500256208929856427,17337465123578249627,2172441346250081325,2676028453789503387,13453187630072129458,4799510889893287866,3581000717351695019,3106979422985204523,1383454105930949419,10677454395336504067,8897761803123625779,16697732097702750133,12993693804546357937,724890621312778727,724910660553288207,8609610523076632816,3030722504594530547,4897579568995367604,12857349396611748575,141409730110173415,552242046682112,8268643000745617019,17597665700002377759,13338442957995318017,139645948713138986,12860875298597192692,2468600755467002087,2473913407701585467,10341722637359984117,2011688133481340400,4733762880285680095,1992048928193336031,15344490905006206317,3312048345690879291,1432042933]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w0,w2,w55,w5,w13,w61],[w57,w157,w0,w2,w5,w13,w61],[w57,w0,w2,w5,w13,w213],[w57,w0,w155,w2,w5,w13],[w57,w0,w22,w2,w5,w13,w61],[w4,w57,w0,w2,w5,w13,w61],[w57,w0,w2,w5,w13,w39,w61],[w57,w0,w2,w5,w39,w61],[w40,w57,w0,w2,w5,w13,w61],[w73,w57,w0,w2,w5,w61],[w57,w0,w2,w5,w13,w90],[w77,w57,w0,w2,w5,w13],[w0,w2,w15,w5,w13,w61],[w0,w2,w5,w13,w270,w61],[w271,w0,w2,w5,w13,w61],[w0,w212,w2,w5,w13,w61],[w0,w2,w5,w13,w297,w61],[w0,w2,w34,w5,w13,w61],[w4,w0,w2,w5,w13,w39,w61],[w4,w73,w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1498 [1593697804657831739,3310516397987983675,17692142590919995349,5935412116182917100,12902783442964587038,11467203014926085619,17559925133415687090,3526378079199092498,3022513785709932790,7124504056478110641,7362806151250228405,6130228241403882283,805105548790145327,13979942911081689364,7124450688081273388,7870949937871671096,4267550832284364123,7798894405544039666,1962188406701405890,12978031810057183711,5696805192334459827,5143919062729023266,12746793696134030770,2687142347495070290,13092445069021750610,7791863586807234997,2716896854550718146,2716205780401833666,16078489166838206706,8135111036704540754,13093043572066072411,12853801089631245269,15203341060968149733,4421194921776326067,2611625153005305179,800266735586140895,2572916779985776916,4315906342585962811,10016035697878634811,3996300066467985244,13308734325529666271,4271017419500271793,12957493517187473179,7879992292099761859,2187372123203189613,5458392498298404928,13174949902640406322,15476272485260543411,3314458968953373107,7329045559843166982,6614480651221733126,1088535143592458075,1670262434580115892,2370496172821503771,2688732866860457753,18145704168553411295,11664071942374342018,3400870550201032543,2612723556135382843,7861914644622111455,7799431164786863387,12880044244854586732,8138041064638570259,16097885925276582322,7124454531189254002,2159211398550909884,17532708924315006359,4259940647445038893,6030920333953054479,18118789927083340511,17802684444437366573,7806644093065319792,13352956093243045647,4282179345402512435,12960602317579804443,1203124369009419971,15144692963940055867,12816993769823787771,4268079510964646433,4765724587799430178,2604279347924837154,4765175982517044332,2468575146492039739,12978047787462205243,12804934071803911665,2604258654943425059,12835649123457429746,2690059057034363411,17447590834878490306,6603883695130216493,13072942919221138858,3310773715531576755,6567851406317992871,15140657892084706338,9430282730412028595,6572359010374300626,6574531140423889725,16275828025769810749,11902434686302821873,15013615478784549599,12909552814236593526,3691577260673559859,4818626605632053727,17614386583112701370,7880163749757957933,59603219787115867,16275848653346685180,16415166405020612791,936749813784974865,4048156605299910204,6354010497310273010,14029771085612221151,4327117788095431859,16411345797397929920,2016492014970871314,16138136830952218105,9430319564727072898,16234574830788685305,13836395086677610856,13856457077006057476,3119953080033743124,17452622062656637899,27832355286988845,13912177809545781772,2166988729603531440,16275768243103908032,4469566877738025,864904436965712064,8702763395719362,4683674326250994624,4679366316031599071,485381336590130891,2139328323006480641,13603173246617502443,13597700650627415730,15780853899092866238,13740741720464747264,12739292170502863886,16999693724508993020,13371679603164036096,3314283999781469873,14992114744935837144,13551590673555042318,17144375560045838598,16938299590262455296,12739292286388562881,3102677909830959116,13568021778483890987,16730294496150859819,2472406162213970994,2513118613600214564,4687718485009252587,12991515706569852486,2612158427564092196,12682436739070960194,453843219518590654,13470685450136831488,4679647794181304540,3319187572323840591,13970408263365275931,13598356763039891469,6973261101691568252,16999681291733110448,3311288535044072448,7379922121667844873,16071877898330509312,135419223895814385,44062]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w4,w0,w2,w5,w13,w90],[w0,w2,w239,w5,w13,w61],[w73,w0,w2,w5,w13,w61],[w0,w38,w5,w13,w39,w61],[w158,w0,w2,w5,w13,w39,w61],[w0,w2,w5,w13,w39,w82,w61],[w233,w0,w2,w5,w13,w39,w61],[w80,w0,w2,w5,w13,w39,w61],[w80,w0,w2,w5,w13,w61],[w73,w0,w2,w5,w13,w39,w61],[w73,w0,w5,w13,w39,w61],[w0,w2,w5,w13,w39,w90],[w77,w0,w2,w5,w13,w39],[w0,w2,w201,w5,w13,w39,w61],[w0,w2,w201,w5,w39,w61],[w276,w0,w2,w5,w13,w39,w61],[w276,w0,w2,w5,w39,w61],[w0,w2,w202,w5,w13,w39,w61],[w283,w0,w2,w5,w13,w39,w61],[w0,w137,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1182 [8469628264034304,5437172047367114416,2158366626559169207,1233646717081227055,12819218055619338609,16980573899742646764,2644139710634226143,16270699293206972402,17446952564677410927,13722713402740641543,12694494021799791394,12620003023683453454,14295001361670152777,2501203209272434784,865220179858338891,2607108251571981484,495717984400188943,1108149442675998912,17312316362758091814,16090590569782598429,4472604571448480146,4473361817320419602,4688599331769434176,5770788914411217954,1537296334381177932,9725121933393995025,17950879239523646845,3834695096710070045,13299938717267262661,10583346072015941113,3312041914982280698,14347889957158022105,3312776251308552671,10849979699107132793,11164950796222642443,18416028018863239647,421470407157680685,6163450489891766348,15841360957386322387,16370018615498725339,5954566871194553424,13643603529730039289,5989323645742995503,13378957214356575571,16110962321893750169,10512997657899087522,3310229615437586201,15228166860052951703,3313479650415095287,2160794855358299530,3312679198370422743,934913592878037264,4262989046996983701,17988185783679951583,16130255578468432429,805579252944469666,17807045399554539023,15361199140036988794,12889042314238753871,266520991766548226,3824595693859094191,6103702075337783071,4263549142849494859,17670880419315840655,2161589142523338720,16093597735375992235,4314716388413079106,16085566140167717599,8211107424993786530,3314103466237342431,8212066897378545563,13980627565981146965,15065028034507886020,12796692876572220375,13276500826670479089,2476436298108907001,864902238096454161,4774455585781379345,4733919027776341028,3022442170854519835,16328413949015023396,4774295109148885569,13843523067566952770,16095216214727925245,6517516962110504177,13415648633243119093,1332526444417823455,9022317709431073,13888400795293976540,3160357260460393213,5457601599293814831,1882361303865145887,18023261706347616799,2246026973813898657,6850339667141186746,12816968346335449374,6930474616875720190,18118789747672302303,3312749340358056237,3321319924448490314,12889040222904705500,32862223932375052,15854319053575362380,11597337685541379872,1159873577595769311,16046409232840541408,14280366595444358414,5486030859517558893,14042482220738834983,16071708774454198285,1174351316310160802,7197011199696699648,13989532579391340764,76563049113197316,1585273993950153728,1988650456461655302,4891079816928792607,15879797839843311643,2482822802293702662,1360106745450328071,15888143226975031776,14889709169370066944,16148604263397794548,17451250773047771238,17355752613847518242,16125470503059030061,1161826309327679906,13911642201705788384,16202834152478100484,14649084633594842561,1945643120984083659,15041185254221983744,11354383725836701127,16148502756641680889,14649084636516191683,846588678936546507,207042635052925407,1291329467480669114,7977672379053310046,14042007857914457584,17706270576174109172,13343967488723594130,16936825347267157522,631288609071]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w0,w2,w269,w13,w61],[w0,w2,w5,w13,w39,w61],[w40,w73,w0,w5,w13,w61],[w73,w0,w99,w2,w5,w13,w61],[w0,w99,w2,w5,w13,w61],[w73,w164,w0,w2,w5,w13,w61],[w73,w0,w2,w161,w13,w61],[w73,w0,w128,w2,w13,w61],[w0,w128,w2,w13,w61],[w73,w0,w2,w5,w13,w90],[w73,w77,w0,w2,w5,w13],[w73,w0,w2,w201,w5,w61],[w276,w73,w0,w2,w5,w61],[w0,w2,w201,w5,w13,w90],[w276,w0,w2,w5,w13,w90],[w0,w2,w5,w172,w13,w61],[w0,w2,w5,w208,w13,w61],[w0,w244,w2,w5,w13,w61],[w0,w2,w298,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 582) (nx := s14_x_6) (decHints s14_P 1192 [18162654195816792545,17461264653047681503,1000342051808470829,13600550576584577259,11458509596857867996,2275264831259670867,15841368187316597585,13836150012372719579,453738095175843844,9060606370194640972,3133744192111324029,4891236717873197585,2604225253603541570,2603715835499649856,2604246342901448734,12334781284061225538,3310623080641961250,16088056277118165628,5098601563507522512,14953060316737573599,10100994292869869591,16497284866218139120,802310276762243362,17343962615017299746,11172256525831475035,16071409704064114589,2602837161123391425,1295562106136174366,13559759083065320159,3312007640815368656,17928569515373944796,2644223493438413712,3310350032119799627,17456499762595230217,11322281319535410221,2468522485331653147,2637758398327366687,16076485869610083618,1459383230057329106,12739206468446302319,2514401239829241609,6122097902356926225,12835895122535758479,2601712598330288938,5603085631982677490,13997793524889668290,12460303611395566448,17457309913700936716,14609890637143748909,2453387238550716608,868258222313226434,4666891126124055724,4743098695900389154,2594086248241064642,13969889084213175330,3310780093289709317,4629705081319735873,16077888061700177984,13173837167107130834,17438027777410399233,12403665591446003757,3310368935601947360,16117265768720113851,2463401784852228306,17302955624354550293,5414648550314310957,17342461642434024114,2657491197737509481,16285614524369740513,1102050079330230517,4671041625415434934,2067960452640275327,15194871417900108800,6122097309562101509,436580887871944207,6121624400217568783,11249411381458108897,4984916421039435252,1282169048703380980,144750983895891969,434069602855969024,707873548844409024,72271039953939502,12686270723136553216,4734494874475240961,27134486684741659,864702964848935436,5813353204429098018,72058718816233216,8567525413498480,537900772684924080,53249279415689703,535492544172112,2318916068435079243,8985293349606273759,8088025256899386992,1086244897641587230,631287624746999290,3030689598785175804,18158562079779204562,15194881728055533328,12889261648919735805,779931016657498638,18158622302449708253,3173014361770559116,1121663240016281740,15326395094481144890,16202893788453917373,16110270809442905331,16153251106091968082,6922050661305548902,2471397594657129136,34510564614220,12805136785104264045,12804877431804199409,7375608661801774577,13140209395283199597,12805339807978009061,25615305257890996,16094459566207721243,7856197155371551698,13033450699630235739,1953225235027067649,16148692207325196484,6944568219202359241,16153009643713638416,216376360700610]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ s14_d_7_3)) ++ ((s14_d_7_4 ++ s14_d_7_5) ++ (s14_d_7_6 ++ (s14_d_7_7 ++ s14_d_7_8))))
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) (LevelN_append s14_l_7_2 s14_l_7_3)) (LevelN_append (LevelN_append s14_l_7_4 s14_l_7_5) (LevelN_append s14_l_7_6 (LevelN_append s14_l_7_7 s14_l_7_8))))
def s14_x_7 := toC16 s14_d_7
set_option maxHeartbeats 0 in
theorem s14_n_7 : 179 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := [[w7,w0,w2,w5,w13,w61],[w0,w2,w9,w5,w13,w61],[w31,w0,w2,w5,w13,w61],[w8,w0,w2,w5,w13,w61],[w25,w0,w2,w5,w13,w61],[w0,w2,w3,w13,w61],[w32,w0,w2,w5,w13,w61],[w32,w0,w2,w13,w61],[w56,w0,w2,w5,w13,w61],[w0,w2,w5,w13,w45,w61],[w42,w0,w2,w5,w13,w61],[w57,w0,w2,w5,w13,w61],[w0,w22,w2,w5,w13,w61],[w4,w0,w2,w5,w13,w61],[w0,w38,w2,w5,w13,w61],[w0,w2,w5,w13,w39,w61],[w40,w0,w2,w5,w13,w61],[w73,w0,w2,w5,w13,w61],[w0,w2,w5,w13,w90],[w77,w0,w2,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelN true s14_T 8 s14_d_8_0 := levelStep_fast (nl := 179) (nx := s14_x_7) (decHints s14_P 1265 [4610579228546439697,17650136710949838364,1491055737419010143,11545716714584060593,12748296232595858339,11646868657132078350,18320428754616856090,5977719208847669859,17577896905828070703,1675148781528613873,4351550104607716639,17464761431843727350,2253488110399733524,5905544226121380533,14204138420322148139,17667431075943674819,7397905129445331281,3845979766976719459,13063593096837492650,11793303046415098130,6851768442749670307,18406022499408568087,4563646124998494983,16250378429018756085,1230114991005327715,1491055737419010191,3674567972469519025,2209912412833472266,16135001148198947809,73858907851367568,12250230148481812815,8410238634802416031,4195734585860077387,8254819386509368954,12551428701598218151,7132074508412740399,17622344495420826087,2195476744131016536,11966341319317587558,6884873582217526278,4540392909051472764,5186710784090726574,396052622005264871,7420920049096423039,2195055557908787142,14686484662407120486,12041530812114164735,8664831742099564095,9186207165268302876,2049541839967427703,1919598842587264796,2810187507728800931,6650467227461177250,10312860129072227115,14252291228215945789,11915444616778909685,6045451061212739013,9163876911415272901,12310865191882846915,18050204051679212399,3212184806108368784,16120631153911566124,1004790898453247728,17415150317689982895,16109656310349238160,3094762114933915632,10445585850534604028,17946750683188363023,13767270487548698352,1417000803168415988,3921082366036231930,3115171160279468710,3110764362173467557,17503867376296502179,8897846354998678374,5402914237936695151,8860462261229565359,3960833769270177659,17446083828689205887,13140208212052647749,5416970719855259585,3110669156747620939,6585095787384599290,12297064968351904895,6584577071285384815,2159495671455014747,14926542225421881233,4493215131570756388,11664637431081837218,16110495513474655201,6998138517375023105,12754790015882293521,3110598981797064978,16606583554562724838,18158832418149113457,2161375704168426219,8266130745471254562,1612275408763664203,16102337410125251302,2440690302480971537,8170125621052170004,2157524519011941479,2249827423034122610,17483006716237868814,1602753423578738683,1237109056398818326,4472833853558442827,17303078191381422559,17375924455045066810,15863082799303450371,18122425495762761087,16109690293369942045,2440692591895751201,9437890719640575916,1450685873885673519,5740678091564522993,2159527812984348156,16099509063961932051,14281441441447003185,9447979022281809405,1882466009432382716,2279375769370763025,11670155047693644474,16258295453344403755,1270892504141928036,12775387305076273631,5259870242396614932,12641338045362860269,16279909011127352564,1067613712615153143,17139290263964683695,5040340650922467234,3593779028310307295,13125284000059685931,1230118078488255985,356113282149065394,9199825972840306783,17463551567103948790,1927915514476081437,17373391772928254431,17676368236089819933,3147765093122589725,12051370791652173135,9199604482263545761,2440694888677035948,16335472699724914454,16336777651345107440,8212022889598334131,7710145930199133998,16073964854273579183,1995841]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := [[w0,w2,w201,w5,w13,w61],[w276,w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelN true s14_T 8 s14_d_8_1 := levelStep_fast (nl := 179) (nx := s14_x_7) (decHints s14_P 130 [4746790296405113328,17938677542143700937,74712918945900463,4836292944048875260,18187636642288451360,7113237101116355046,11537784530012666910,16069136060743405339,13195106854721293377,2279648430835321714,13290082856744445441,5989207092987567729,14625294306911859167,33496030275447]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := (s14_d_8_0 ++ s14_d_8_1)
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := (LevelN_append s14_l_8_0 s14_l_8_1)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 22 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w0,w2,w5,w13,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 22) (nx := s14_x_8) (decHints s14_P 44 [6944538518694919231,17507267892335308335,5704736139211177791,18338442141051909728,2734446612163800022,3126824338733359439,2837323]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 1082410352187408122
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,10,[4,2,1,0,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,10,[4,2,1,0,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,4,6,10,15,16,18,20,25,29,33,36,37,45,46,57],[0,2,8,17,21,32,39,47,49,52,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,64,1024,32768,65536,262144,1048576,33554432,536870912,8589934592,68719476736,137438953472,35184372088832,70368744177664,144115188075855872]
def stop_QM : List Nat := [1,4,256,131072,2097152,4294967296,549755813888,140737488355328,562949953421312,4503599627370496,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 2047 16 11 2048 (ofL [36046397799139329,1126449931223104,35201560350722]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w2,w5,w13,w61,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [192480]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1082410352187408122
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 25) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127119__k13

theorem PEqualNP.Outside.V_meta_127119__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082410352187408122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082410352187408122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127119__k13.upper, PEqualNP.Outside.V_meta_127119__k13.lower⟩
